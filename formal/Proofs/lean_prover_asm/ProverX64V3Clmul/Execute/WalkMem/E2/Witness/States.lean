module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.E2.PopCall
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the loop's states

Both handlers pop their stream's next entry into a frame slot `oo` (`2416`, `2488`) and then put
its values one by one, with the same loop: at the head, value `k` (RBX the values, R13 `24 k`, R14
`24 len`) is copied to `1024(%rsp)` and `1680(%rsp)` and the cell `b + k` (R15) tested against
`used`; after the inlined put, R13 and R15 count on.

- `sHead`: the head's state, region `5` the value's 24 bytes.
- `headC`, `nextC`: the head's test (`Mem::grow`) and the next value's.
- `HeadLeaf`, `NextLeaf`, `PoppedLeaf`: what the head's, the next value's and the pop's return's
  walks leave, checked by `decide +kernel` in each handler's walks module.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone)
open ProverX64V3Clmul.Execute.SegWalk (popLabel execErrorNewLabel)

@[expose] public section

/-- At the loop's head: region `5` the value's 24 bytes (RBX + R13, read-only), RBP the `Mem`; the
slots `1680` and `1024` 16-aligned. -/
def sHead : SState :=
  handlerS [24] [5] [(.rbp, .ptr 2 0)] [] [(.bin .add .W64 (.reg .rbx) (.reg .r13), 5, 0)] []
    [alignFactAt 0 1688 16, alignFactAt 0 1032 16]

/-- `used ≤ cell`, the cell R15's low half: the head's test (`Mem::grow`). -/
def headC : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r15)))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r15)))

/-- `24 (k + 1)` is not `24 len`: another value. -/
def nextC : SBool := .not (.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.lit 24) (.reg .r13)))

/-- The pop's result is not `Ok` (its first 4 bytes at slot `oo` not `u32::MAX`). -/
def popErrC (oo : Nat) : SBool := .not (.cmp .eq .W32 (.load 0 (oo + 8) 4) (.lit 18446744073709551615))

/-- The popped entry is empty (its length at slot `oo + 16` zero). -/
def emptyC (oo : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.load 0 (oo + 24) 8) (.load 0 (oo + 24) 8)) (.lit 0)

/-- A leaf's newest writes of slot `o`'s 8 bytes are `e`'s. -/
def SlotW (S : SState) (o : Nat) (e : Sym) : Prop := ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (e, i)

/-- The head's writes: slots `1024` and `1680`, 24 bytes each. -/
def headLim : List (Nat × Nat × Nat) := [(0, 1032, 1056), (0, 1688, 1712)]

/-- **The head's leaf**: the value's lanes at slots `1024` and `1680`, R15 its low half, RBX, R13,
R14 kept, RBP the `Mem`, RSP back. -/
def HeadLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .rbx) ∧ S.reg .r13 = some (.reg .r13) ∧
    S.reg .r14 = some (.reg .r14) ∧ S.reg .r15 = some (.un .trunc .W32 (.reg .r15)) ∧
    S.reg .rbp = some (.ptr 2 0) ∧
    SlotW S 1024 (.load 5 0 8) ∧ SlotW S 1032 (.load 5 8 8) ∧ SlotW S 1040 (.load 5 16 8) ∧
    SlotW S 1680 (.load 5 0 8) ∧ SlotW S 1688 (.load 5 8 8) ∧ SlotW S 1696 (.load 5 16 8) ∧
    writesWithin S headLim = true ∧ frameFree true [5] headLim = true

/-- **The next value's leaf**: nothing written; R13 `24` more, R15 one more (32 bits); RBX, R14,
RBP kept. -/
def NextLeaf (S : SState) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .rbx) ∧
    S.reg .r13 = some (.bin .add .W64 (.lit 24) (.reg .r13)) ∧ S.reg .r14 = some (.reg .r14) ∧
    S.reg .r15 = some (.bin .add .W32 (.reg .r15) (.lit 1)) ∧ S.reg .rbp = some (.reg .rbp)

/-- **The pop's return's leaves** (the hint loop, the loop's head), slot `oo` the result: nothing
written; at the head RBX the values (`oo + 8`), R14 `24 len` (`oo + 16`), R13 `0`, RBP the `Mem`;
R15 kept. -/
def PoppedLeaf (oo : Nat) (S0 S1 : SState) : Prop :=
  S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧
    S1.mem = [] ∧ S1.reg .rsp = some (.ptr 0 8) ∧ S1.reg .rbx = some (.load 0 (oo + 16) 8) ∧
    S1.reg .r14 = some (.bin .add .W64 (.bin .shl .W64 (.load 0 (oo + 24) 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 0 (oo + 24) 8) (.lit 3)) (.lit 2))) ∧
    S1.reg .r13 = some (.lit 0) ∧ S1.reg .rbp = some (.ptr 2 0) ∧ S1.reg .r15 = some (.reg .r15)

/-- **The loop's walks**: the inlined put `P` (its walks, its slots `1024` and `1680`, the cell in
R15, the `Mem` in RBP, its continuation `iX`), the head's walk from `iH` to the put's lookup or
`Mem::grow`, and the next value's from `iX` back to `iH` or to the hint loop (`242`). -/
structure LoopWalks (iH iX : Nat) (P : PutCode) : Prop where
  put : PutWalks P true
  head : ∃ S cuts, run ExecuteMem.code jt cuts iH sHead =
    some [⟨[(headC, true)], S, .at P.iG⟩, ⟨[(headC, false)], S, .at P.iL⟩] ∧ HeadLeaf S
  next : ∃ S cuts, run ExecuteMem.code jt cuts iX sNone =
    some [⟨[(nextC, true)], S, .at iH⟩, ⟨[(nextC, false)], S, .at 242⟩] ∧ NextLeaf S
  code : P.q = 1024 ∧ P.qS = 1680 ∧ P.r = .reg .r15 ∧ P.rr = .reg .r15 ∧ P.mr = .rbp ∧
    P.mrPre = true ∧ P.e0 = .load 0 1032 8 ∧ P.e8 = .load 0 1040 8 ∧ P.e16 = .load 0 1048 8 ∧
    P.rs = [.rbx, .r13, .r14, .r15, .rbp] ∧ P.iN = iX ∧ P.iN2 = iX

/-- **The pop's return's walk** from `iR`, the result at slot `oo`: its error (`iE`), the hint loop
(`242`, no values) or the loop's head (`iH`). -/
def PoppedWalk (iR iE iH oo : Nat) : Prop :=
  ∃ S0 S1 S2 cuts, run ExecuteMem.code jt cuts iR sNone =
    some [⟨[(popErrC oo, true)], S0, .at iE⟩,
      ⟨[(emptyC oo, true), (popErrC oo, false)], S1, .at 242⟩,
      ⟨[(emptyC oo, false), (popErrC oo, false)], S2, .at iH⟩] ∧
    (S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8)) ∧ PoppedLeaf oo S1 S2

/-- The stream (RBX) not below the taken streams' count (`712`): `panic_bounds_check`. -/
def boundsC : SBool :=
  .or (.cmp .ult .W64 (.load 0 720 8) (.reg .rbx)) (.cmp .eq .W64 (.load 0 720 8) (.reg .rbx))

/-- The stream's address: the taken streams' pointer (`1272`) plus `40` times RBX. -/
def streamA : Sym :=
  .bin .add .W64 (.load 0 1280 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 8))

/-- **The leaf before the pop's call**: nothing written; RDI the result's slot `oo`, RSI the stream, RDX `len`, the hint's `u32` at
`off`; R15 kept. -/
def PopLeaf (oo off : Nat) (S : SState) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
    S.reg .rsi = some streamA ∧ S.reg .rdx = some (.load 5 off 4) ∧ S.reg .r15 = some (.reg .r15)

/-- **The call's leaf**: the return address pushed, the arguments and R15 kept. -/
def PopCallLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.reg .rdi) ∧ S.reg .rsi = some (.reg .rsi) ∧ S.reg .rdx = some (.reg .rdx) ∧
    S.reg .r15 = some (.reg .r15) ∧ writesWithin S [(0, 0, 8)] = true ∧ frameFree true [] [(0, 0, 8)] = true

/-- **The pop's walks**: from `i0` (the hint in region `5`) the bounds check's panic (a cut), or the call `iC` (`PopLeaf`); from `iC`
into `Stream::pop`, back at `iR`. -/
def PopWalk (i0 iC iR oo off : Nat) : Prop :=
  (∃ jB cuts S0 S1, run ExecuteMem.code jt cuts i0 hintS = some [⟨[(boundsC, true)], S0, .at jB⟩, ⟨[(boundsC, false)], S1, .at iC⟩] ∧
    PopLeaf oo off S1) ∧
  ∃ S, run ExecuteMem.code jt [] iC sNone = some [⟨[], S, .call popLabel iR⟩] ∧ PopCallLeaf S

/-- **The pop's error**, from `iE`: `ExecError::new` into slot `144` on the fault at slot `oo`, the program from slot `40`, then the error
copied to the result and the error exit. -/
def FaultWalk (iE oo : Nat) : Prop :=
  ∃ S1 i1, run ExecuteMem.code jt [] iE sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩] ∧
    (S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧ S1.reg .rsi = some (.load 0 48 8) ∧
      S1.reg .rsp = some (.ptr 0 0) ∧ writesWithin S1 [(0, 0, 8)] = true ∧ frameFree true [] [(0, 0, 8)] = true ∧ dxOk S1 = true) ∧
    ∃ lv, run ExecuteMem.code jt [7658] i1 sNone = some lv ∧ lv.all (exitLeafOk 144 []) = true

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
