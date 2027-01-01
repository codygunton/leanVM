#!/bin/sh
# Every reference to `abort` in the executable bytes of the linked test file is one instruction of std's `abort_internal`.
#
# `scripts/abort-scan.sh` reads the pinned assembly; this reads the linked file that the certificate is of (`ELF`, by default
# $HOME/prover-fv/inputs/p02/wave0.elf, as `p02cert/build.sh`). `abort` is a GLOB_DAT slot of the GOT (no PLT stub). The scan
# fails unless
# - the file has one relocation for `abort` (its slot),
# - exactly one instruction has the slot as its rip-relative operand, and it is `call *slot(%rip)` in the function
#   `abort_internal`, at its third instruction, and the bytes after it up to the next function are `nopw` padding,
# - no instruction calls or jumps to an `abort@plt` stub,
# - the names of libgcc's unwinder that the code calls are exactly `UNWIND` below (the unwinder runs only after a stop, it
#   is the C library's and none of them returns into the program's own steps).
# A text check of a disassembly, not a proof; the certificate's layout has the function and its return address.
set -eu
elf=${1:-${ABORT_SCAN_ELF:-$HOME/prover-fv/inputs/p02/wave0.elf}}
[ -f "$elf" ] || { echo "abort-elf-scan: no $elf" >&2; exit 2; }
fail() { echo "abort-elf-scan: $*" >&2; exit 1; }
slots=$(readelf -rW "$elf" | awk '$3 ~ /GLOB_DAT|JUMP_SLOT/ && $5 ~ /^abort(@|$)/ { print $1 }')
[ "$(echo "$slots" | grep -c .)" = 1 ] || fail "not one relocation for abort: $slots"
slot=$(printf '%x' "0x$slots")
dis=$(objdump -d --no-show-raw-insn "$elf")
hits=$(echo "$dis" | grep -E "# +0*$slot( |$)" || true)
[ "$(echo "$hits" | grep -c .)" = 1 ] || fail "not one instruction with the slot $slot as operand:
$hits"
case "$hits" in *"call   *0x"*"(%rip)"*) ;; *) fail "the reference is not call *slot(%rip): $hits" ;; esac
addr=$(echo "$hits" | sed -E 's/^ *([0-9a-f]+):.*/\1/')
fn=$(echo "$dis" | awk -v a="$addr" '/^[0-9a-f]+ <.*>:$/ { name=$0 } $1 == a":" { print name; exit }')
case "$fn" in *14abort_internal\>:) ;; *) fail "the reference at $addr is not in abort_internal: $fn" ;; esac
idx=$(echo "$dis" | awk -v a="$addr" '/^[0-9a-f]+ <.*>:$/ { f = ($0 == h); n = 0; next } f && /^ +[0-9a-f]+:/ { n++; if ($1 == a":") { print n; exit } }' h="$fn")
[ "$idx" = 3 ] || fail "the call is instruction $idx of abort_internal, not the third"
next=$(echo "$dis" | awk -v a="$addr" 'f { print; exit } $1 == a":" { f=1 }')
case "$next" in *nopw*) ;; *) fail "the bytes after the call are not nopw padding: $next" ;; esac
echo "$dis" | grep -E '(call|jmp).*<abort@plt>' && fail "a call or jump to an abort@plt stub"
UNWIND="_Unwind_Backtrace _Unwind_DeleteException _Unwind_GetDataRelBase _Unwind_GetIP _Unwind_GetIPInfo _Unwind_GetLanguageSpecificData _Unwind_GetRegionStart _Unwind_GetTextRelBase _Unwind_RaiseException _Unwind_Resume _Unwind_SetIP"
got=$(echo "$dis" | grep -E '^ *[0-9a-f]+:.*(call|jmp).*<_Unwind_[A-Za-z_]+@' | sed -E 's/.*<(_Unwind_[A-Za-z_]+)@.*/\1/' | sort -u | tr '\n' ' ' | sed 's/ $//')
[ "$got" = "$UNWIND" ] || fail "the unwinder names called differ: $got"
echo "abort-elf-scan: one reference to abort (slot $slot), call at $addr, instruction 3 of abort_internal, nopw after it; unwinder names: $got, in $(basename "$elf")"
