module

public import Elf.X64.Sym.Walk
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
public import Bridge.ProverX64V3Clmul.Code.Execute.MemLink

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

/-- `Segment::link`'s first copy, `(x, y) = (a, b)`. -/
def segA : Lay where
  sz := 272; o := 152; kR := .rbx; yR := .rbp; hR := .r13; tR := .r15; bR := .r12; iR := .r15
  last := false; k9 := false; pool := ".LCPI531_0"
  grp := 52; cmp := 66; hit := 82; miss := 87; slot := 90; slotG := 283; byte := 100; fix := 310
  fixB := 314; put := 103; mir := 107; grow := 124; growRet := 127; push := 127; rehRet := 307
  fin := 132

/-- `Segment::link`'s second copy, `(x, y) = (b, a)`. -/
def segB : Lay where
  sz := 272; o := 152; kR := .rbp; yR := .rbx; hR := .r12; tR := .r15; bR := .r13; iR := .r14
  last := true; k9 := false; pool := ".LCPI531_0"
  grp := 172; cmp := 186; hit := 202; miss := 207; slot := 210; slotG := 294; byte := 220; fix := 323
  fixB := 327; put := 223; mir := 227; grow := 244; growRet := 247; push := 247; rehRet := 320
  fin := 252

/-- `Mem::link`'s first copy, `(x, y) = (a, b)`. -/
def memA : Lay where
  sz := 768; o := 696; kR := .rbx; yR := .rbp; hR := .r13; tR := .r12; bR := .r15; iR := .r12
  last := false; k9 := true; pool := ".LCPI505_0"
  grp := 40; cmp := 54; hit := 70; miss := 75; slot := 78; slotG := 256; byte := 88; fix := 285
  fixB := 289; put := 91; mir := 95; grow := 112; growRet := 116; push := 117; rehRet := 281
  fin := 122

/-- `Mem::link`'s second copy, `(x, y) = (b, a)`. -/
def memB : Lay where
  sz := 768; o := 696; kR := .rbp; yR := .rbx; hR := .r12; tR := .r15; bR := .r13; iR := .r14
  last := true; k9 := false; pool := ".LCPI505_0"
  grp := 150; cmp := 164; hit := 180; miss := 185; slot := 188; slotG := 267; byte := 198; fix := 298
  fixB := 302; put := 201; mir := 205; grow := 222; growRet := 225; push := 225; rehRet := 295
  fin := 230

/-- The cuts of a copy. -/
def Lay.cuts (L : Lay) : List Nat :=
  [L.grp, L.cmp, L.hit, L.miss, L.slot, L.slotG, L.byte, L.fix, L.fixB, L.put, L.mir, L.grow,
    L.push, L.fin]

/-- `Segment::link`'s cuts: its copies', the page's pointer, the cell, the hash and the second
cover. -/
def segCuts : List Nat := segA.cuts ++ segB.cuts ++ [34, 35, 39, 155, 156, 160]

/-- `Mem::link`'s cuts. -/
def memCuts : List Nat := memA.cuts ++ memB.cuts ++ [14, 22, 24, 28, 125, 133, 135, 139]

/-! ## States -/

/-- XMM0 to XMM3 as their atoms. -/
def xL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- `S` with XMM0 to XMM3 their atoms. -/
def withX (S : SState) : SState :=
  (((S.setVReg .mm0 (xL .mm0)).setVReg .mm1 (xL .mm1)).setVReg .mm2 (xL .mm2)).setVReg .mm3
    (xL .mm3)

/-- **A state of the body**: the frame (RSP at its offset 8), `self` (R14 unless `noSelf`), the
regions `ex` from region 2 (`ro` read-only), the registers `k`, labels, bounds and aliases given. -/
def bodyS (sz : Nat) (ro ex : List Nat) (k : List (Reg64 × Sym) := [])
    (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := [])
    (lab : List (Label × Nat) := []) (noSelf : Bool := false) : SState :=
  withX (initRo ro ([frameBytes, sz] ++ ex)
    (k ++ (.rsp, .ptr 0 8) :: if noSelf then [] else [(.r14, .ptr 1 0)]) lab bd al)

namespace Lay

variable (L : Lay)

/-- The registers of `L`'s cuts past `hit`'s: the last copy reuses R14. -/
abbrev tailS (ro ex : List Nat) (k : List (Reg64 × Sym) := []) (al : List (Sym × Nat × Int) := []) :
    SState :=
  bodyS L.sz ro ex k al [] [] L.last

/-- A group of the probe, at `RAX + (RSI & RCX)`. -/
def grpS : SState :=
  bodyS L.sz [2] [16] [] [(mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .rsi) (.reg .rcx)), 2, 0)]

/-- The bucket, its end in `bR`. -/
def bktS : SState := bodyS L.sz [2] [32] [(L.bR, .ptr 2 32)]

/-- The frame and `self`. -/
def plainS : SState := bodyS L.sz [] []

/-- The insert's first group, at `RAX + (hR & RCX)`. -/
def slotS : SState :=
  bodyS L.sz [2] [16] [] [(mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg L.hR) (.reg .rcx)), 2, 0)]

/-- A further group, at `RAX + ((RSI + hR) & RCX)`. -/
def slotGS : SState :=
  bodyS L.sz [2] [16] []
    [(mkAdd64 (.reg .rax) (mkBin .and .W64 (mkAdd64 (.reg .rsi) (.reg L.hR)) (.reg .rcx)), 2, 0)]

/-- A control byte at `RAX + RDX`, read. -/
def byteS : SState := bodyS L.sz [2] [1] [] [(mkAdd64 (.reg .rax) (.reg .rdx), 2, 0)]

/-- The table's first group, 16-aligned. -/
def fixS : SState := bodyS L.sz [2] [16] [] [(.reg .rax, 2, 0)] [alignFact 2 16]

/-- The slot's control byte at `RAX + RDX`, written. -/
def putS : SState := bodyS L.sz [] [1] [] [(mkAdd64 (.reg .rax) (.reg .rdx), 2, 0)]

/-- `32 · slot`. -/
def off5 : Sym := .bin .shl .W64 (.reg .rdx) (.lit 5)

/-- The mirror's byte (region 2, at `RAX + RDI + 16`), the slot's bucket (region 3, its end
`RAX - 32 RDX`), the pool (region 4). -/
def mirS : SState :=
  bodyS L.sz [4] [1, 32, 16] []
    [(mkAdd64 (.reg .rax) (.reg .rdi), 2, -16), (mkBin .sub .W64 (.reg .rax) off5, 3, 32),
      (mkAdd64 (.reg .rax) (mkUn .neg .W64 off5), 3, 32)] [alignFact 4 16] [(L.pool, 4)]

/-- The full `Vec`. -/
def growS : SState := L.tailS [] []

/-- The push: the bucket (region 2), the element (region 3) at the `Vec`'s pointer plus `4 iR`. -/
def pushS : SState :=
  L.tailS [] [32, 4] [(L.bR, .ptr 2 32)]
    [(mkAdd64 (.load 2 16 8) (mkBin .mul .W64 (.reg L.iR) (.lit 4)), 3, 0)]

end Lay

/-! ## The rest of the functions -/

/-- The entry: the frame (RSP at its offset 64), `self` (RDI). -/
def entS (sz : Nat) : SState :=
  withX (initRo [] [frameBytes, sz] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)])

/-- The page's pointer, at `b + 8 i`. -/
def pageS (sz : Nat) (b i : Reg64) : SState :=
  bodyS sz [2] [8] [] [(mkAdd64 (.reg b) (mkBin .mul .W64 (.reg i) (.lit 8)), 2, 0)]

/-- A cell at `a`. -/
def cellS (sz : Nat) (a : Sym) : SState := bodyS sz [] [32] [] [(a, 2, 0)]

/-- The exit: the frame. -/
def exitS (sz : Nat) : SState := bodyS sz [] [] [] [] [] [] true

end

end ProverX64V3Clmul.Execute.Links
