module

public import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
public import ProverX64V3Clmul.Execute.WalkMem.Contract

/-!
# `Segment::link` and `Mem::link` (x86-64): the shared cuts

`link(self, a, b)` (`segments.rs:617`, `execute.rs:633`) covers `x`, marks its cell linked and pushes
`y` onto `x`'s links, for `(x, y)` in `(a, b)`, `(b, a)`. The push,
`self.links.entry(x).or_default().push(y)`, is inlined twice in each function: hashbrown's `find`,
on a miss `reserve_rehash` when no room is left, the insert of an empty `Vec<u32>`, then
`Vec::push`. The four copies differ in their registers and directives only: a copy is a layout
`Lay`, its cuts' states functions of it.

The frame is region 0: the 72 bytes from 64 below the entry's RSP (a callee's return address at 0,
the seven pushes at 8, the return address at 64), RSP at 8 in the body. Region 1 is `self` (R14).
The links' `RawTable<(u32, Vec<u32>)>` header is at `self`'s offset `o`: the control pointer, the
mask at `+ 8`, `growth_left` at `+ 16`, the items at `+ 24`.

The cuts of a copy, by its field:

- `grp`: a group of the probe for `x` (RAX the control bytes, RCX the mask, RSI the position before
  the mask, RDX the stride, XMM0 `x`'s `h2`, XMM1 all ones); `cmp`: a matching byte's bucket's key;
- `hit`: `x`'s bucket; `miss`: `x` absent, `growth_left` tested;
- `slot`: the insert slot's search, its first group; `slotG` a further one; `byte` the slot's
  control byte; `fix`, `fixB` the table's first group and its slot's byte; `put` the control byte's
  write; `mir` its mirror's, the entry's and the header's;
- `grow`: the full `Vec`, `grow_one` called; `push`: the element written, the length one up; `fin`
  the copy's end.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The frame's bytes. -/
abbrev frameBytes : Nat := 72

/-- **A copy of `entry(x).or_default().push(y)`**: `self`'s bytes `sz`, the links' header's offset
`o`; the registers of `x` (`kR`), `y` (`yR`), the hash (`hR`), its `h2` (`tR`), the bucket's end
(`bR`) and the `Vec`'s length (`iR`); whether it is the function's last copy (it then reuses R14);
whether R9 (the hash's multiplier) is kept for the next copy (`k9`); the constant pool; the cuts'
directives; the returns of `reserve_rehash` and `grow_one`. -/
structure Lay where
  sz : Nat
  o : Nat
  kR : Reg64
  yR : Reg64
  hR : Reg64
  tR : Reg64
  bR : Reg64
  iR : Reg64
  last : Bool
  k9 : Bool
  pool : Label
  grp : Nat
  cmp : Nat
  hit : Nat
  miss : Nat
  slot : Nat
  slotG : Nat
  byte : Nat
  fix : Nat
  fixB : Nat
  put : Nat
  mir : Nat
  grow : Nat
  growRet : Nat
  push : Nat
  rehRet : Nat
  fin : Nat

/-- `Mem::link`'s first copy, `(x, y) = (a, b)`. -/
def memA : Lay where
  sz := 768; o := 696; kR := .rbx; yR := .rbp; hR := .r13; tR := .r12; bR := .r15; iR := .r12
  last := false; k9 := true; pool := ".LCPI505_0"
  grp := 40; cmp := 54; hit := 70; miss := 75; slot := 78; slotG := 256; byte := 88; fix := 285
  fixB := 289; put := 91; mir := 95; grow := 112; growRet := 116; push := 117; rehRet := 281
  fin := 122

/-! ## States -/

namespace Lay

variable (L : Lay)

end Lay

end

end ProverX64V3Clmul.Execute.Links
