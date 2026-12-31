#!/usr/bin/env bash
# Whether the extra page of a segmented run changes a proof (README.md).
# run.sh [native|tiers]; THREADS is the parallel run's thread count (at least 2; 0, the default, is the pool's own).
# It builds a copy of the working tree's crates, instrumented, and leaves the tree as it is.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
kind=${1:-native}
feat=()
case "$kind" in
native) ;;
tiers) feat=(--features cpu_tiers) ;;
*) echo "usage: run.sh [native|tiers]" >&2; exit 2 ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/src"
cd "$tmp/src"
cp -a "$root"/{crates,bench,scripts,.cargo,Cargo.toml,Cargo.lock} .
patch -s -p1 < "$here/instrument.patch"
mkdir -p crates/dispatch/examples
cp "$here/extra_page.rs" crates/dispatch/examples/
if [ "$kind" = tiers ]; then
    export RUSTFLAGS="-C target-cpu=x86-64" RUSTC_WRAPPER="$PWD/scripts/tier-rustc"
fi
export CARGO_TARGET_DIR="$tmp/target"
cargo build -q --release -p dispatch --example extra_page ${feat[@]+"${feat[@]}"}
bin=$CARGO_TARGET_DIR/release/examples/extra_page

bad=0
fail() { echo "FAIL: $*"; bad=1; }
# The thread count is fixed before the pool starts: one process each.
"$bin" prove 1 "$tmp/serial" > "$tmp/serial.verify" 2> "$tmp/serial.log" || { cat "$tmp/serial.log"; exit 1; }
"$bin" prove "${THREADS:-0}" "$tmp/parallel" > "$tmp/parallel.verify" 2> "$tmp/parallel.log" || { cat "$tmp/parallel.log"; exit 1; }

# Each run's page counts, and that only the parallel one ran segments.
count() { awk -v p="$2" '/^RUN/ { on = $2 == p } on' "$tmp/$1.log" | grep -c -- "$3" || true; }
while read -r name used serial parallel; do
    runs=$(count serial "$name" '^RUN')
    [ "$runs" -gt 0 ] || fail "$name: no run"
    [ "$(count serial "$name" DISPATCH)" = 0 ] || fail "$name: the serial run dispatched segments"
    [ "$(count parallel "$name" "DISPATCH .* merged true reach $used ")" = "$runs" ] || fail "$name: not every parallel run merged segments"
    [ "$(count serial "$name" "EXEC pages $serial used $used ")" = "$runs" ] || fail "$name: the serial run has not $serial pages"
    [ "$(count parallel "$name" "EXEC pages $parallel used $used ")" = "$runs" ] || fail "$name: the parallel run has not $parallel pages"
    [ "$bad" = 1 ] || echo "$name: used $used, pages $serial serial, $parallel parallel"
done <<'PROGRAMS'
control 131008 2 2
pages-cex 131072 2 3
three 196608 3 4
four 262144 4 5
PROGRAMS

proofs=0
for f in "$tmp"/serial/*.bin; do
    proofs=$((proofs + 1))
    cmp "$f" "$tmp/parallel/${f##*/}" || fail "${f##*/}: the proofs differ"
done
for run in serial parallel; do
    [ "$(grep -c 'verified true flipped-byte-refused true$' "$tmp/$run.verify" || true)" = "$proofs" ] || fail "$run: a proof is refused, or a flipped one accepted"
done
[ "$bad" = 0 ] || { echo "extra page: FAILED"; exit 1; }
echo "extra page: OK, $proofs proofs equal and verified ($kind)"
