#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
#
# libshrincs - formally verified SHRINCS implementations.
#
# Generate stateless and full SHRINCS vectors from local committed sources.
# Builds consume the committed KAT and need neither Python nor the reference.
#
#     python3 test/spec/gen_shrincs_vectors.py --shrincs-bip ../shrincs-bip \
#         -o test/spec/vectors/shrincs.kat --timings /tmp/shrincs-timings.tsv
#
# To measure all candidates, add --include-slow and write to a separate file
# such as /tmp/shrincs-all.kat. Full tree signing, key generation and additional
# full-length stateless rejection cases exceed the default kernel suite's time
# budget. Timings stay separate from the KAT.
# Official CSVs are regenerated and checked against their committed SHA256s.

import argparse
import csv
import hashlib
import importlib
import importlib.util
import os
import sys
import tempfile
import time
from pathlib import Path

from gen_fxmss_vectors import PINNED_COMMIT, committed
from gen_vectors import Writer, stretch


def load_official(repository, root):
    for name in ("impl/shrincs.py", "gen_test_vectors.py"):
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(committed(repository, name))
    sys.path.insert(0, str(root))
    try:
        s = importlib.import_module("impl.shrincs")
        spec = importlib.util.spec_from_file_location("official_vectors", root / "gen_test_vectors.py")
        official = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(official)
    finally:
        sys.path.pop(0)

    # Time the actual reference calls made by the unmodified official generator.
    elapsed = {"shrincs_keygen": [], "shrincs_sign": []}
    originals = {name: getattr(s, name) for name in elapsed}

    def timed(name):
        def call(*args):
            start = time.perf_counter()
            result = originals[name](*args)
            elapsed[name].append(time.perf_counter() - start)
            return result
        return call

    previous = Path.cwd()
    try:
        for name in originals:
            setattr(s, name, timed(name))
        os.chdir(root)
        official.generate_test_vectors()
    finally:
        os.chdir(previous)
        for name, function in originals.items():
            setattr(s, name, function)

    rows, fingerprints = {}, []
    for name in ("keygen", "signatures_valid"):
        path = root / "test_vectors" / f"{name}.csv"
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        expected = committed(repository, f"test_vectors/{name}.csv.fp").decode().strip()
        if digest != expected:
            raise ValueError(f"{name}.csv: fingerprint {digest} differs from {expected}")
        fingerprints.append(f"# {name}.csv SHA256 {digest}")
        with path.open(newline="") as source:
            rows[name] = list(csv.DictReader(source))
    return s, rows, fingerprints, elapsed


def flipped(value, offset):
    result = bytearray(value)
    result[offset] ^= 1
    return bytes(result)


def generate(s, rows, official_times, include_slow=False):
    checks, timings = [], []

    def record(label, function, fields, output, seconds):
        values = dict(fields)
        costly = function in {"shrincs_keygen", "shrincs_sign", "fors_sign", "xmss_sign", "xmss_node"}
        if function == "slh_dsa_verify":
            costly = (not output and len(values["signature"]) == s.SPHX_SIGNATURE_SIZE
                      and label != "SLH-DSA: wrong message")
        if function == "shrincs_verify":
            costly = (not output and len(values["signature"]) == s.SHRINCS_SL_SIGNATURE_SIZE
                      and values["signature"][0] == 255 and label != "stateless: wrong message")
        # The stateful cases below already have dedicated FXMSS kernel checks;
        # the additional randomized signature needs another full stateless verification.
        costly |= label in {
            "official signatures_valid.csv row 3", "official signatures_valid.csv row 4",
            "stateful: flipped WOTS", "stateful: flipped authentication path",
            "stateless signature with context and explicit randomness",
            "SLH-DSA with context and explicit randomness",
        }
        if costly and not include_slow:
            return output
        checks.append((label, function, fields, output))
        timings.append((len(checks), function, seconds, label))
        return output

    def case(label, function, fields, expected=None):
        # Names and order are the Python signature's; optional inputs use 'none'.
        args = [None if value == "none" else value for _, value in fields]
        start = time.perf_counter()
        output = getattr(s, function)(*args)
        seconds = time.perf_counter() - start
        if expected is not None and output != expected:
            raise ValueError(f"{label}: unexpected reference result")
        return record(label, function, fields, output, seconds)

    for i, row in enumerate(rows["keygen"]):
        record(f"official keygen.csv row {i + 2}", "shrincs_keygen",
               [("seed", bytes.fromhex(row["seed"])),
                ("sf_structure", bytes.fromhex(row["structure"]))],
               row["seckey"] + " : " + row["pubkey"],
               official_times["shrincs_keygen"][i])

    decoded = [{key: bytes.fromhex(row[key]) for key in
                ("message", "signature", "ctx", "pubkey", "seckey")}
               for row in rows["signatures_valid"]]
    for i, row in enumerate(decoded):
        case(f"official signatures_valid.csv row {i + 2}", "shrincs_verify",
             [(key, row[key]) for key in ("message", "signature", "ctx", "pubkey")], True)
    row = decoded[3]
    record("official signatures_valid.csv row 5, explicit stateless signing", "shrincs_sign",
           [("message", row["message"]), ("ctx", row["ctx"]), ("seckey", row["seckey"]),
            ("state", "none"), ("opt_rand", "none")], row["signature"],
           official_times["shrincs_sign"][3])

    for path, row in (("stateful", decoded[0]), ("stateless", decoded[3])):
        sig, pk = row["signature"], row["pubkey"]
        mutations = [
            ("wrong message", {"message": row["message"] + b"!"}),
            ("wrong context", {"ctx": b"\x01"}),
            ("flipped R", {"signature": flipped(sig, 1)}),
            ("short signature", {"signature": sig[:-1]}),
            ("long signature", {"signature": sig + b"\x00"}),
            ("opposite path indicator", {"signature": bytes([255 if path == "stateful" else 254]) + sig[1:]}),
            ("wrong partner root", {"pubkey": flipped(pk, 16 if path == "stateful" else 32)}),
        ]
        if path == "stateless":
            mutations += [("flipped FORS", {"signature": flipped(sig, 17)}),
                          ("flipped hypertree", {"signature": flipped(sig, 17 + s.FORS_SIGNATURE_SIZE)})]
        else:
            mutations += [("flipped WOTS", {"signature": flipped(sig, 20)}),
                          ("flipped authentication path", {"signature": flipped(sig, 532)})]
        for label, changes in mutations:
            changed = dict(row, **changes)
            case(f"{path}: {label}", "shrincs_verify",
                 [(key, changed[key]) for key in ("message", "signature", "ctx", "pubkey")], False)
    case("empty signature", "shrincs_verify",
         [("message", b"hello"), ("signature", b""), ("ctx", b""),
          ("pubkey", decoded[3]["pubkey"])], False)

    row = decoded[3]
    sk, pk = row["seckey"], row["pubkey"]
    message, sig = pk[32:] + row["message"], row["signature"][1:]
    sl_fields = [("message", message), ("signature", sig), ("ctx", row["ctx"]),
                 ("pk_seed", pk[:16]), ("sl_root", pk[16:32])]
    case("official stateless signature without indicator, bound message", "slh_dsa_verify", sl_fields, True)
    for label, field, value in (
        ("wrong message", "message", message + b"!"),
        ("wrong context", "ctx", b"\x01"),
        ("flipped R", "signature", flipped(sig, 0)),
        ("flipped FORS", "signature", flipped(sig, 16)),
        ("flipped hypertree", "signature", flipped(sig, 16 + s.FORS_SIGNATURE_SIZE)),
        ("short signature", "signature", sig[:-1]),
        ("long signature", "signature", sig + b"\x00"),
        ("empty signature", "signature", b""),
    ):
        case(f"SLH-DSA: {label}", "slh_dsa_verify",
             [(key, value if key == field else original) for key, original in sl_fields], False)

    # A second signature covers nonempty context and explicit optional randomness.
    fields = [("message", b""), ("ctx", b"SHRINCS KAT"), ("seckey", sk),
              ("state", "none"), ("opt_rand", stretch("shrincs-opt-rand", 16))]
    randomized = case("stateless signing with context and explicit randomness", "shrincs_sign", fields)
    case("stateless signature with context and explicit randomness", "shrincs_verify",
         [("message", b""), ("signature", randomized), ("ctx", b"SHRINCS KAT"), ("pubkey", pk)], True)
    case("SLH-DSA with context and explicit randomness", "slh_dsa_verify",
         [("message", pk[32:]), ("signature", randomized[1:]), ("ctx", b"SHRINCS KAT"),
          ("pk_seed", pk[:16]), ("sl_root", pk[16:32])], True)
    case("exhausted state falls back to deterministic stateless signing", "shrincs_sign",
         [("message", row["message"]), ("ctx", row["ctx"]), ("seckey", sk),
          ("state", 7), ("opt_rand", "none")], row["signature"])

    sk_seed, pk_seed = stretch("shrincs-sk", 16), stretch("shrincs-pk", 16)
    msg = stretch("shrincs-message", 16)
    anchor = [("layer", 3), ("tree_address", 0x102030405), ("keypair_index", 511)]
    for label, value in (("zero", bytes(16)), ("ones", bytes([255]) * 16), ("mixed", msg)):
        case(f"WOTS-TW indexes: {label}", "wots_tw_message_to_indexes", [("message", value)])
    for start, stop in ((0, 15), (3, 9), (5, 5)):
        case(f"WOTS-TW chain {start}..{stop}", "wots_tw_chain_iter",
             [("node", msg), ("start", start), ("stop", stop), ("pk_seed", pk_seed)]
             + anchor + [("chain_index", 34)])
    wpk = case("WOTS-TW public key", "wots_tw_pubkey_gen",
               [("sk_seed", sk_seed), ("pk_seed", pk_seed)] + anchor)
    wsig = case("WOTS-TW signing", "wots_tw_sign",
                [("message", msg), ("sk_seed", sk_seed), ("pk_seed", pk_seed)] + anchor)
    case("WOTS-TW recovery", "wots_tw_pubkey_from_sig",
         [("signature", wsig), ("message", msg), ("pk_seed", pk_seed)] + anchor, wpk)
    case("FORS secret leaf at last forest index", "fors_sk_gen",
         [("sk_seed", sk_seed), ("pk_seed", pk_seed)] + anchor
         + [("node_index", s.SPHX_FORS_COUNT * 2**s.SPHX_FORS_HEIGHT - 1)])
    for height in (0, 2):
        case(f"FORS node height {height}", "fors_node",
             [("sk_seed", sk_seed), ("node_index", 100), ("node_height", height),
              ("pk_seed", pk_seed)] + anchor)
        case(f"XMSS node height {height}", "xmss_node",
             [("sk_seed", sk_seed), ("node_index", 100), ("node_height", height),
              ("pk_seed", pk_seed)] + anchor[:2])
    digest = stretch("shrincs-fors-digest", s.FORS_DIGEST_SIZE)
    fsig = case("FORS signing", "fors_sign",
                [("message_digest", digest), ("sk_seed", sk_seed), ("pk_seed", pk_seed)] + anchor)
    case("FORS recovery", "fors_pubkey_from_sig",
         [("signature", fsig), ("message_digest", digest), ("pk_seed", pk_seed)] + anchor)
    xsig = case("XMSS signing", "xmss_sign",
                [("message", msg), ("sk_seed", sk_seed), ("keypair_index", 511),
                 ("pk_seed", pk_seed)] + anchor[:2])
    root = s.xmss_node(sk_seed, 0, s.SPHX_XMSS_HEIGHT, pk_seed, 3, 0x102030405)
    case("XMSS recovery", "xmss_pubkey_from_sig",
         [("keypair_index", 511), ("signature", xsig), ("message", msg),
          ("pk_seed", pk_seed)] + anchor[:2], root)
    # The full stateless verifier reduces to exactly the corresponding SLH-DSA
    # check. Name that case so the kernel reuses its proved result; the conversion
    # check still validates the indicator, root binding, context and arguments.
    raw_checks = {}
    for number, (_, function, fields, output) in enumerate(checks, 1):
        if function == "slh_dsa_verify":
            raw_checks[tuple(value for _, value in fields)] = (number, output)
    w = Writer()
    for label, function, fields, output in checks:
        if function == "shrincs_verify":
            values = dict(fields)
            signature, pk = values["signature"], values["pubkey"]
            if signature[:1] == b"\xff":
                raw = (pk[32:] + values["message"], signature[1:], values["ctx"], pk[:16], pk[16:32])
                if raw in raw_checks:
                    number, raw_output = raw_checks[raw]
                    if raw_output != output:
                        raise ValueError(f"{label}: composed and raw reference results differ")
                    fields = fields + [("slh_dsa_case", number)]
        w.lines.append(f"# {w.count + 1:03d}: {label}")
        w.case(function, fields, output)
    return w, timings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shrincs-bip", default="../shrincs-bip")
    parser.add_argument("-o", "--out", required=True)
    parser.add_argument("--include-slow", action="store_true",
                        help="include expensive candidates omitted from the default kernel suite")
    parser.add_argument("--timings", help="write per-case Python wall times as TSV")
    args = parser.parse_args()
    repository = Path(args.shrincs_bip).resolve()
    with tempfile.TemporaryDirectory(prefix="shrincs-vectors-") as directory:
        s, rows, fingerprints, official_times = load_official(repository, Path(directory))
        writer, timings = generate(s, rows, official_times, args.include_slow)
    header = ["# Stateless and full SHRINCS reference vectors for libshrincs.",
              f"# shrincs-bip {PINNED_COMMIT}; generated from local committed sources.",
              *fingerprints,
              "# Keygen output is seckey : pubkey; optional arguments use none.",
              "# slh_dsa_case names the identical raw-verifier check for kernel proof reuse.", ""]
    Path(args.out).write_text("\n".join(header + writer.lines))
    timing_text = "case\tfunction\tpython_seconds\tlabel\n" + "".join(
        f"{number:03d}\t{function}\t{seconds:.6f}\t{label}\n"
        for number, function, seconds, label in timings)
    if args.timings:
        Path(args.timings).write_text(timing_text)
    else:
        sys.stderr.write(timing_text)
    print(f"wrote {args.out}: {writer.count} cases", file=sys.stderr)


if __name__ == "__main__":
    main()
