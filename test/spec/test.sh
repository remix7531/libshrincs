#!/usr/bin/env bash
set -euo pipefail
temporary=$(mktemp -d)
trap 'rm -rf "$temporary"' EXIT

cat > "$temporary/one.kat" <<'EOF'
function = base_2b
x = 00
b = 4
outlen = 2
output = 0 0
EOF
mkdir "$temporary/generated"
bash generate.sh "$temporary/one.kat" "$temporary/generated" case_001.v
test -f "$temporary/generated/case_001.v"

cat "$temporary/one.kat" > "$temporary/two.kat"
printf '\n' >> "$temporary/two.kat"
cat "$temporary/one.kat" >> "$temporary/two.kat"
if bash generate.sh "$temporary/two.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification count test failed: extra case was accepted\n' >&2
  exit 1
fi
grep -q '2 cases for 1 declared targets' "$temporary/rejected.out"

if bash generate.sh "$temporary/one.kat" "$temporary/generated" case_001.v case_002.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification count test failed: missing case was accepted\n' >&2
  exit 1
fi
grep -q '1 cases for 2 declared targets' "$temporary/rejected.out"
printf 'Specification case count tests passed.\n'

cat > "$temporary/bad-fixed.kat" <<'KAT'
function = shrincs_extract_pubkey
seckey = 00
output = 00
KAT
if bash generate.sh "$temporary/bad-fixed.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: short fixed field was accepted\n' >&2
  exit 1
fi
grep -q 'seckey must contain 82 bytes' "$temporary/rejected.out"

cat > "$temporary/unknown.kat" <<'KAT'
function = unknown_stateful_function
output = none
KAT
if bash generate.sh "$temporary/unknown.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: unknown function was accepted\n' >&2
  exit 1
fi
grep -q 'unknown function' "$temporary/rejected.out"
printf 'Specification fixed-width and dispatch tests passed.\n'

# Variable-length verifier input must reach the spec's length gate unchanged.
cat > "$temporary/stateless.kat" <<'KAT'
function = slh_dsa_verify
message = empty
signature = 00
ctx = empty
pk_seed = 00000000000000000000000000000000
sl_root = 00000000000000000000000000000000
output = 0
KAT
bash generate.sh "$temporary/stateless.kat" "$temporary/generated" case_001.v
grep -Fq 'slh_dsa_verify (free [::]) (free input_1) (free [::])' "$temporary/generated/case_001.v"
grep -Fq 'Definition input_1 : seq nat := [:: 0].' "$temporary/generated/case_001.v"
sed 's/pk_seed = .*/pk_seed = 00/' "$temporary/stateless.kat" > "$temporary/bad-seed.kat"
if bash generate.sh "$temporary/bad-seed.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: short stateless seed was accepted\n' >&2
  exit 1
fi
grep -q 'pk_seed must contain 16 bytes' "$temporary/rejected.out"

cat > "$temporary/bad-randomness.kat" <<'KAT'
function = shrincs_sign
message = empty
ctx = empty
seckey = SECKEY
state = none
opt_rand = 00
output = none
KAT
seckey=$(printf '%0164d' 0)
sed "s/SECKEY/$seckey/" "$temporary/bad-randomness.kat" > "$temporary/sign.kat"
if bash generate.sh "$temporary/sign.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: short optional randomness was accepted\n' >&2
  exit 1
fi
grep -q 'opt_rand must contain 16 bytes' "$temporary/rejected.out"
sed 's/opt_rand = 00/opt_rand = none/' "$temporary/sign.kat" > "$temporary/deterministic.kat"
bash generate.sh "$temporary/deterministic.kat" "$temporary/generated" case_001.v
grep -Fq 'None None) == None' "$temporary/generated/case_001.v"
sed '/opt_rand = /d' "$temporary/sign.kat" > "$temporary/missing-randomness.kat"
if bash generate.sh "$temporary/missing-randomness.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: missing optional randomness was accepted\n' >&2
  exit 1
fi
grep -q 'has no field opt_rand' "$temporary/rejected.out"

cat > "$temporary/bad-keypair.kat" <<'KAT'
function = shrincs_keygen
seed = 000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
sf_structure = 0001
output = 00 : 00
KAT
if bash generate.sh "$temporary/bad-keypair.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: short key pair was accepted\n' >&2
  exit 1
fi
grep -q 'not an 82-byte secret and 48-byte public key pair' "$temporary/rejected.out"
printf 'Specification stateless parsing tests passed.\n'

cat > "$temporary/composed.kat" <<'KAT'
function = shrincs_verify
message = empty
signature = ff00
ctx = empty
pubkey = 000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
slh_dsa_case = 2
output = 0
KAT
bash generate.sh "$temporary/composed.kat" "$temporary/generated" case_001.v
grep -Fq 'From ShrincsSpecTest Require Import case_002.' "$temporary/generated/case_001.v"
grep -Fq 'Proof. run_stateless ShrincsSpecTest.case_002.case_002. Qed.' "$temporary/generated/case_001.v"
for reference in 0 1 bad; do
  sed "s/slh_dsa_case = 2/slh_dsa_case = $reference/" "$temporary/composed.kat" > "$temporary/bad-reference.kat"
  if bash generate.sh "$temporary/bad-reference.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
    printf 'Specification parser test failed: invalid raw-verifier reference was accepted\n' >&2
    exit 1
  fi
  grep -Eq 'invalid raw-verifier case reference|not an integer' "$temporary/rejected.out"
done
sed 's/signature = ff00/signature = fe00/' "$temporary/composed.kat" > "$temporary/bad-envelope.kat"
if bash generate.sh "$temporary/bad-envelope.kat" "$temporary/generated" case_001.v > "$temporary/rejected.out" 2>&1; then
  printf 'Specification parser test failed: a stateful envelope referenced a raw stateless check\n' >&2
  exit 1
fi
grep -q 'requires a stateless SHRINCS envelope' "$temporary/rejected.out"
printf 'Specification composed-verifier parsing tests passed.\n'
