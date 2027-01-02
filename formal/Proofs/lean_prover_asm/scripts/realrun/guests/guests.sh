#!/usr/bin/env bash
# guests.sh OUT: the flat inputs of the three standard traces, OUT/{keccak,recursion,tables}.flat, and of the traces plain and plain160 (`ONLY=tables,plain`: these alone). It compiles the prover of this commit in a temporary copy,
# where the aggregation also keeps the input of its last call of the prover; the repository itself is not changed.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$(git -C "$H" rev-parse --show-toplevel); mkdir -p "$1"; OUT=$(cd "$1" && pwd); T=${GUESTS_TMP:-$(mktemp -d)}
git -C "$R" archive HEAD crates bench scripts .cargo Cargo.toml Cargo.lock formal/Bridge/rustc_prover guests | tar x -C "$T"
cd "$T/crates/aggregation/src"
sed -i 's|^        TieredProver::prove(unified_guest(), &hints.witness(), public_input, log_inv_rate)|        TieredProver::prove(unified_guest(), \&crate::capture(hints.witness(), public_input, log_inv_rate), public_input, log_inv_rate)|' node.rs
grep -q 'crate::capture' node.rs
cat >> lib.rs <<'EOF'
type Witness = Vec<(String, Vec<Vec<verifier::E>>)>;
pub static CAPTURED: std::sync::Mutex<Option<(Witness, [verifier::E; 2], usize)>> = std::sync::Mutex::new(None);
fn capture(w: Witness, p: [verifier::E; 2], rate: usize) -> Witness {
    *CAPTURED.lock().unwrap() = Some((w.clone(), p, rate));
    w
}
EOF
cd "$T/formal/Bridge/rustc_prover/roundtrip"
sed -i '/^\[dev-dependencies\]/a aggregation = { path = "../../../../crates/aggregation" }\ndispatch = { path = "../../../../crates/dispatch" }\nlean_sphincs = { path = "../../../../crates/lean_sphincs" }\nlean_xmss = { path = "../../../../crates/lean_xmss" }' Cargo.toml
{ sed '/^#\[test\]/,$d' tests/roundtrip.rs; cat "$H/guests.rs"; } > tests/guests.rs
GUESTS=$H OUT=$OUT cargo test --release --test guests guests
ls -l "$OUT"
