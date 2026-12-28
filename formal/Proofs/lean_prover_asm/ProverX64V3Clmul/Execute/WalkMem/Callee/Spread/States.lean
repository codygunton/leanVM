module

public import Bridge.Elf.X64.Spec.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
public import Elf.X64.Sym.Walk

/-!
# `Mem::spread` (x86-64): the cuts

`Mem::spread(out, self, c, &v)` (`execute.rs:622`, `ProverX64V3Clmul.Execute.MemSpread.code`) is run
by walks of the symbolic executor from cut to cut. The cuts (directive indices of `code`):

- `0`: the entry: six pushes, `sub $296, %rsp`, `malloc(4)` for the stack `todo` (`vec![cell]`);
  `14` its return: `handle_alloc_error` on null, else `todo = [cell]` (cap `1`, ptr, len `1` at
  `24`, `32`, `40` of the frame), `v`'s words copied to `88`, `80`, `72`, then `34`;
- `29` (`.LMemSpread_2`): the stack's length tested; `34` (`.LMemSpread_3`): the pop, `c`'s hash;
- `49` (`.LMemSpread_4`): a group of the links' probe for `c`; `56` (`.LMemSpread_5`) a matching
  byte; `64` its bucket's key compared with `c`;
- `83` (`.LMemSpread_9`): `c` found at bucket `I` (R8): the two groups' `EMPTY` runs (`lzcntw`,
  `tzcntl`) and `growth_left`; `100` (`.LMemSpread_11`) the control byte written; `102` its mirror,
  `items`, the bucket's `Vec<u32>` moved out, to `144` (the store loop) or `215` (empty);
- `113` (`.LMemSpread_15`): `c` absent (R10 `-1`), to `215`;
- `144` (`.LMemSpread_21`): a linked cell `p` of the moved `Vec` (`16(%rsp)`, R13 the byte offset):
  `Mem::grow` when `used ≤ p`, back at `213`; `149` (`.LMemSpread_22`) the page's bound;
  `157` the page's pointer; `159` the cell: a conflict to `Mem::conflict` (back at `196`), else the
  store and to `180` (`.LMemSpread_28`), the cell's old state linked or not;
- `180`: a linked cell pushed: `grow_one` of the stack when full (back at `188`), `137` the push;
  `140` (`.LMemSpread_20`) the next cell, to `144` or `215`;
- `215` (`.LMemSpread_34`): the moved `Vec` freed (back at `221`), to `29`;
- `222` (`.LMemSpread_36`): `Ok` (`-1` at `out`), the stack freed (a tail call of `free`) or `ret`;
- `196`: after `Mem::conflict`, the error copied to the frame, to `238` (`.LMemSpread_39`): the
  error copied to `out`, the moved `Vec` freed (back at `253`), the stack freed or `ret`.

Region 0 is the frame: the 360 bytes from 352 below the entry's RSP (a callee's return address at
0, the 296 bytes of locals at 8, the six pushes at 304, the return address at 352), so that frame
offset `o` of the code is region offset `o + 8`. In the body, region 1 is the `Mem` (R12, 768
bytes) and region 2 `v` (R15, 24 bytes, read-only).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## The probe's and the erase's terms -/

/-- A vector of all ones (`vpcmpeqd x, x, x`). -/
def onesL : List Sym := mkLanes 2 fun _ ↦ .lit 18446744073709551615

/-- The group of 16 control bytes in region `r`. -/
def grpL (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

/-- A mask of 16 tested on 32 bits. -/
def zeroOf (M : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 M M) (.lit 0)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
