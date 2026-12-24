#!/bin/sh
# Generators of `ProverAsm/Prove/Exec/G4` and `G5` (B2.7, `cpu::prove_execution`'s glue): the cuts, the literal jump
# tables (rule 19) and the edge checks. G2's and G3's cuts were written by hand with `jt.py` and `cfg.py`.
#
# The scripts run in the scratch directory /tmp/pg25 (their paths are literal). This script lays it out:
#   sh prep.sh ASM
# with ASM the pinned assembly `formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`. It cuts the function's
# lines (100214 to 109842, `prove_execution`), numbers its directives (`dmap.py`: labels and `.p2align`s counted,
# `.cfi`/`.Ltmp` and the three zero-pad `.p2align`s at .s 104237, 104349, 104522 dropped) into `dmap.tsv` and
# `d.txt`, and copies the scripts and their inputs (`gen/`: the cut maps `g4map.txt`, `g4mapS.txt`, `g5map.txt`, the
# module heads `g4head.lean`, `g5head.lean`, G5's jump table `g5jt.txt`, the hand-written pieces `g4split_B.lean`,
# `g5edges_pre.lean`; kept here as `*.lean.in`, so that Lake's globs skip them).
#
# Then, in /tmp/pg25/gen:
#   G4: python3 g4edges.py (writes g4edges_{A,B,C}.lean), python3 g4walks.py (writes /tmp/pg25/G4/Walks{A,B,C}.lean),
#       python3 g4.py (cuts and the jump table, from g4head.lean);
#   G5: python3 g5.py (g5cuts.lean, g5walks.lean, g5cuts.json), python3 g5edges.py (g5edges_it.lean), then
#       g5edges.lean = g5edges_pre.lean followed by g5edges_it.lean, and python3 mk5.py (writes /tmp/pg25/G5/Cuts.lean).
# The generated files kept here (`g4edges_*.lean`, `g5cuts.*`, `g5walks.lean`, `g5edges*.lean`) are those of the
# committed modules, to compare a regeneration against.
# `jt.py START STOPS [EXTRA]`: a literal jump table of the directives reached from START up to the cuts STOPS.
set -eu
ASM=$1
HERE=$(cd "$(dirname "$0")" && pwd)
W=/tmp/pg25
mkdir -p $W/gen $W/G4 $W/G5 $W/scratch
sed -n '100214,109842p' "$ASM" > $W/pe.s
cp "$HERE"/cfg.py "$HERE"/live.py "$HERE"/dmap.py "$HERE"/jt.py $W/
for f in "$HERE"/gen/*; do b=$(basename "$f" .in); cp "$f" "$W/gen/$b"; done
python3 $W/dmap.py > $W/dmap.tsv
awk -F'\t' 'BEGIN{OFS="\t"}{d=$1; $1=""; $2=""; t=substr($0,3); gsub(/\t/," ",t); print d, t}' $W/dmap.tsv > $W/d.txt
head -1 $W/d.txt
