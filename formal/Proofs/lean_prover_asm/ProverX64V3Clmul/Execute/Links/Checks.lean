module

public import ProverX64V3Clmul.Execute.Links.Env
public import ProverX64V3Clmul.Execute.WalkMem.Callees

/-!
# `link` (x86-64): what a copy of the push does, cut by cut

The leaves expected of the walk from each cut of a copy `L` (`Lay`), as functions of `L`: their
conditions, stops and the values of their registers and writes. `Walks code jt cuts L` says that
`code`'s walks from `L`'s cuts have those leaves; it is decided for each of the four copies
(`Links.Walks`). What follows holds of any copy with its `Walks`.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.HashTable (linksRehashLabel)
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)

@[expose] public section

/-! ## Terms -/

/-- The group of 16 control bytes, region 2. -/
def grpL : List Sym := [.load 2 0 8, .load 2 8 8]

/-- The group's bytes equal to XMM0's (`h2`). -/
def grpMask : Sym := movmskB 16 (cmpeqBLanes 2 grpL (xL .mm0))

/-- The group's bytes equal to XMM1's (`EMPTY`). -/
def emptyMask : Sym := movmskB 16 (cmpeqBLanes 2 grpL (xL .mm1))

/-- XMM2's bytes equal to XMM1's. -/
def emptyMask2 : Sym := movmskB 16 (cmpeqBLanes 2 (xL .mm2) (xL .mm1))

/-- The group's special bytes (`EMPTY` or `DELETED`): their top bits. -/
def topMask : Sym := movmskB 16 grpL

/-- A mask of 16 bits tested on 32. -/
def zeroOf (M : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 M M) (.lit 0)

/-- The group's position, `RSI & RCX`. -/
def posS : Sym := .bin .and .W64 (.reg .rsi) (.reg .rcx)

/-- The bucket of the lowest bit of `M`, the group at `P`: `(P + tzcnt M) & RCX`. -/
def ctzIdx (P M : Sym) : Sym := .bin .and .W64 (.bin .add .W64 P (.un .ctz .W32 M)) (.reg .rcx)

/-- Its end, `RAX - 32 · bucket`. -/
def ctzEnd (P M : Sym) : Sym := .bin .sub .W64 (.reg .rax) (.bin .shl .W64 (ctzIdx P M) (.lit 5))

/-- `RDI - 1` on 32 bits. -/
def rdim1 : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .rdi) (.lit 18446744073709551615))

/-- Its 16 bits `and` RDI's. -/
def andLow : Sym := .bin .and .W16 rdim1 (.reg .rdi)

/-- The matching bytes left after the lowest, nonzero. -/
def zB : SBool := (SBool.cmp .eq .W16 andLow (.lit 0)).not

/-- RDI with its lowest set bit cleared. -/
def clrLow : Sym := .un .trunc .W32 (.bin .merge .W16 rdim1 andLow)

/-- A control byte, zero-extended. -/
def ctrlByte : Sym := .un (.zext .W8) .W32 (.load 2 0 1)

/-- The control byte is full: its top bit clear. -/
def zFull : SBool := (SBool.msb .W8 (.bin .and .W8 ctrlByte ctrlByte)).not

/-- The low bit of the slot's old byte: one for `EMPTY`, zero for `DELETED`. -/
def lowBit : Sym :=
  .un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rsi) (.bin .and .W8 (.reg .rsi) (.lit 1)))

namespace Lay

variable (L : Lay)

/-- R9, if kept. -/
def k9s : List Reg64 := if L.k9 then [.r9] else []

/-- The registers the probe keeps. -/
def pk : List Reg64 := [.rax, .rcx, L.kR, L.yR, L.hR, L.tR] ++ L.k9s

/-- The registers the slot's search keeps. -/
def sk : List Reg64 := [.rax, .rcx, L.kR, L.yR, L.tR] ++ L.k9s

/-- The registers kept from the hit on. -/
def yk : List Reg64 := [L.kR, L.yR] ++ L.k9s

/-- The bucket's key is `x`. -/
def zK : SBool := .cmp .eq .W32 (.load 2 0 4) (.reg L.kR)

/-- The first slot group's position. -/
def pos0 : Sym := .bin .and .W64 (.reg L.hR) (.reg .rcx)

/-- A further one's. -/
def pos1 : Sym := .bin .and .W64 (.bin .add .W64 (.reg .rsi) (.reg L.hR)) (.reg .rcx)

/-- No room is left to grow into. -/
def zRoom : SBool := .cmp .eq .W64 (.load 1 (L.o + 16) 8) (.lit 0)

/-- The `Vec` has room. -/
def zCap : SBool := (SBool.cmp .eq .W64 (.load 2 24 8) (.load 2 8 8)).not

/-- XMM0 and XMM1 kept. -/
def x01 : List (RegMm × List Sym) := [(.mm0, xL .mm0), (.mm1, xL .mm1)]

/-! ## The leaves -/

def grpE : List Exp :=
  [⟨[((zeroOf emptyMask).not, true), (zeroOf grpMask, true)], .at L.miss, ok true 8 L.pk [] [] []⟩,
   ⟨[((zeroOf emptyMask).not, false), (zeroOf grpMask, true)], .at L.grp,
    ok true 8 L.pk x01 [(.rdx, .bin .add .W64 (.lit 16) (.reg .rdx)),
      (.rsi, .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx) posS))] []⟩,
   ⟨[(zeroOf grpMask, false)], .at L.cmp,
    ok true 8 (.rdx :: L.pk) ((.mm2, grpL) :: x01) [(.rsi, posS), (.rdi, grpMask),
      (L.bR, ctzEnd posS grpMask)] []⟩]

def cmpE : List Exp :=
  [⟨[(L.zK, true)], .at L.hit, ok true 8 L.pk [] [(L.bR, .ptr 2 32)] []⟩,
   ⟨[(zB, true), (L.zK, false)], .at L.cmp,
    ok true 8 (.rsi :: .rdx :: L.pk) ((.mm2, xL .mm2) :: x01) [(.rdi, clrLow),
      (L.bR, ctzEnd (.reg .rsi) clrLow)] []⟩,
   ⟨[((zeroOf emptyMask2).not, true), (zB, false), (L.zK, false)], .at L.miss,
    ok true 8 L.pk [] [] []⟩,
   ⟨[((zeroOf emptyMask2).not, false), (zB, false), (L.zK, false)], .at L.grp,
    ok true 8 L.pk x01 [(.rdx, .bin .add .W64 (.lit 16) (.reg .rdx)),
      (.rsi, .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx) (.reg .rsi)))] []⟩]

def hitE : List Exp :=
  [⟨[(zCap, true)], .at L.push,
    ok (!L.last) 8 L.yk [] [(L.iR, .load 2 24 8), (L.bR, .ptr 2 32)] []⟩,
   ⟨[(zCap, false)], .at L.grow,
    ok (!L.last) 8 L.yk [] [(L.iR, .load 2 24 8), (L.bR, .ptr 2 32)] []⟩]

def missE : List Exp :=
  [⟨[(L.zRoom, true)], .call linksRehashLabel L.rehRet,
    ok true 0 [L.kR, L.yR, L.hR, L.tR] [] ((.rdi, .ptr 1 L.o) ::
      if L.k9 then [(.r15, .reg .r9)] else []) [⟨0, 0, 8, .retAddr⟩]⟩,
   ⟨[(L.zRoom, false)], .at L.slot, ok true 8 L.pk [] [] []⟩]

def rehE : List Exp :=
  [⟨[], .at L.slot, ok true 8 [L.kR, L.yR, L.hR, L.tR] [] ((.rax, .load 1 L.o 8) ::
    (.rcx, .load 1 (L.o + 8) 8) :: if L.k9 then [(.r9, .reg .r15)] else []) []⟩]

def slotE : List Exp :=
  [⟨[(zeroOf topMask, true)], .at L.slotG, ok true 8 L.sk [] [(.rsi, .lit 16), (L.hR, L.pos0)] []⟩,
   ⟨[(zeroOf topMask, false)], .at L.byte, ok true 8 L.sk [] [(.rdx, ctzIdx L.pos0 topMask)] []⟩]

def slotGE : List Exp :=
  [⟨[((zeroOf topMask).not, true)], .at L.byte,
    ok true 8 L.sk [] [(.rdx, ctzIdx L.pos1 topMask)] []⟩,
   ⟨[((zeroOf topMask).not, false)], .at L.slotG,
    ok true 8 L.sk [] [(.rsi, .bin .add .W64 (.lit 16) (.reg .rsi)), (L.hR, L.pos1)] []⟩]

def byteE : List Exp :=
  [⟨[(zFull, true)], .at L.fix, ok true 8 (.rdx :: L.sk) [] [(.rsi, ctrlByte)] []⟩,
   ⟨[(zFull, false)], .at L.put, ok true 8 (.rdx :: L.sk) [] [(.rsi, ctrlByte)] []⟩]

def fixE : List Exp :=
  [⟨[], .at L.fixB, ok true 8 L.sk [] [(.rdx, .un .ctz .W32 topMask)] []⟩]

def fixBE : List Exp :=
  [⟨[], .at L.put, ok true 8 (.rdx :: L.sk) [] [(.rsi, ctrlByte)] []⟩]

def putE : List Exp :=
  [⟨[], .at L.mir, ok true 8 (.rsi :: .rdx :: L.sk) []
    [(.rdi, .bin .and .W64 (.bin .add .W64 (.reg .rdx) (.lit 18446744073709551600)) (.reg .rcx))]
    [⟨2, 0, 1, .un .trunc .W8 (.reg L.tR)⟩]⟩]

def mirE : List Exp :=
  [⟨[], .at L.grow, ok (!L.last) 8 L.yk []
    [(L.bR, .bin .sub .W64 (.reg .rax) off5), (L.iR, .lit 0)]
    [⟨1, L.o + 24, 8, .bin .sub .W64 (.load 1 (L.o + 24) 8) (.load 4 8 8)⟩,
     ⟨1, L.o + 16, 8, .bin .sub .W64 (.load 1 (L.o + 16) 8) lowBit⟩,
     ⟨3, 24, 8, .lit 0⟩, ⟨3, 16, 8, .lit 4⟩, ⟨3, 8, 8, .lit 0⟩,
     ⟨3, 0, 4, .un .trunc .W32 (.reg L.kR)⟩, ⟨2, 0, 1, .un .trunc .W8 (.reg L.tR)⟩]⟩]

def growE : List Exp :=
  [⟨[], .call u32GrowOneLabel L.growRet, ok (!L.last) 0 [L.kR, L.yR, L.bR, L.iR] []
    ((.rdi, .bin .add .W64 (.reg L.bR) (.lit 18446744073709551592)) ::
      if L.k9 then [(.r13, .reg .r9)] else []) [⟨0, 0, 8, .retAddr⟩]⟩]

def growRetE : List Exp :=
  [⟨[], .at L.push, ok (!L.last) 8 [L.kR, L.yR, L.bR, L.iR] []
    (if L.k9 then [(.r9, .reg .r13)] else []) []⟩]

def pushE : List Exp :=
  [⟨[], .at L.fin, ok (!L.last) 8 L.yk [] []
    [⟨2, 24, 8, .bin .add .W64 (.reg L.iR) (.lit 1)⟩, ⟨3, 0, 4, .un .trunc .W32 (.reg L.yR)⟩]⟩]

/-- The registers that hold a copy's values across its calls are callee-saved, and the header lies
in `self`. -/
def wfB : Bool :=
  [L.kR, L.yR, L.hR, L.tR, L.bR, L.iR, .r14, .r15, .r13].all calleeSaved && L.o + 32 ≤ L.sz &&
    (L.growRet == L.push || L.growRet + 1 == L.push) && (L.growRet != L.push || !L.k9)

end Lay

/-- **`code`'s walks from the cuts of the copy `L` have the leaves expected.** -/
structure Walks (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (L : Lay) :
    Prop where
  wf : L.wfB = true
  grp : chk (run code jt cuts L.grp L.grpS) L.grpE = true
  cmp : chk (run code jt cuts L.cmp L.bktS) L.cmpE = true
  hit : chk (run code jt cuts L.hit L.bktS) L.hitE = true
  miss : chk (run code jt cuts L.miss L.plainS) L.missE = true
  reh : chk (run code jt cuts L.rehRet L.plainS) L.rehE = true
  slot : chk (run code jt cuts L.slot L.slotS) L.slotE = true
  slotG : chk (run code jt cuts L.slotG L.slotGS) L.slotGE = true
  byte : chk (run code jt cuts L.byte L.byteS) L.byteE = true
  fix : chk (run code jt cuts L.fix L.fixS) L.fixE = true
  fixB : chk (run code jt cuts L.fixB L.byteS) L.fixBE = true
  put : chk (run code jt cuts L.put L.putS) L.putE = true
  mir : chk (run code jt cuts L.mir L.mirS) L.mirE = true
  grow : chk (run code jt cuts L.grow L.growS) L.growE = true
  growRet : L.growRet = L.push ∨ chk (run code jt cuts L.growRet L.growS) L.growRetE = true
  push : chk (run code jt cuts L.push L.pushS) L.pushE = true

end

end ProverX64V3Clmul.Execute.Links
