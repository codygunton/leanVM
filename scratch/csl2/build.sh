#!/bin/sh
# local check, one file at a time, in dependency order
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH LEAN_PATH=/home/cody/scratch/csl2/build
cd /home/cody/scratch/csl2
for f in "$@"; do
  m=$(echo $f | sed 's/\.lean$//'); mkdir -p build/$(dirname $m)
  timeout 600 lean $f -o build/$m.olean 2>&1 | grep -v "deprecated\|Hint\|̵\|^$\|linter\|unused\|\[apply\]\|Omit it\|^  \(List\.\|hkk\)" | head -80
done
