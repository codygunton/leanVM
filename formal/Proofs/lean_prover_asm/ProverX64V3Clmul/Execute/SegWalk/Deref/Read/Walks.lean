module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the walks and their checks

One `sym_walk` per cut (`Read.Cuts`), and each edge's check (`decide +kernel`). The `WildPointer`'s
path (9938) is `ErrCall`'s: `wW` to `ExecError::new`, `wWX` to the error exit 10190.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk σPageOf σCellOf highBorn σPend σPendS
  limCellAt limOverAt climOverGrow limPendS usedS cntS countsS nbumpW)
open ProverX64V3Clmul.Execute.SegWalk.ErrCall (afterErr exitErr limE)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (resErr climErr)

set_option Elab.async false

sym_walk wE := run code jt [P.i, 9665] E.i E.S
sym_walk wP := run code jt [Co.i] P.i P.S
sym_walk wCo := run code jt [R0.i] Co.i Co.S
sym_walk wO := run code jt [R0.i] O.i O.S
sym_walk wR0 := run code jt [S2.i, 9665] R0.i R0.S
sym_walk wS2 := run code jt [C2.i] S2.i S2.S
sym_walk wC2 := run code jt [X.i, W.i] C2.i C2.S
sym_walk wO2 := run code jt [G.i] O2.i O2.S
sym_walk wG := run code jt [H.i] G.i G.S
sym_walk wH := run code jt [X.i, W.i] H.i H.S
sym_walk wW := run code jt [] 9938 (ErrCall.entry 32 9938 9951).S
sym_walk wWX := run code jt [10190] 9951 (afterErr 32 9951).S

@[expose] public section

/-- The over call's leaves' checks: `Segment::over(self, c)` from `A` (ESI `x`), the overlay cell
in RAX at `B`, after the writes `lim`. -/
def overLeafOk (lim : List (Nat × Nat × Nat)) (A B : Cut2) (x : Sym) (S : SState) : Bool :=
  callOk2 [] [(.rax, 23)] [] A B 3 S lim [(1, 0, 272)] [] && writesWithin S lim &&
    (RowKit.low (A.dirty ++ lim ++ [(1, 0, 272)])).all (covered [] (exOf [(.rax, 23)] []) A B) &&
    highBorn A (A.dirty ++ lim ++ [(1, 0, 272)]) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0) && S.reg .rsi == some x

/-- The writes of `used`'s word, `usedS`. -/
def UsedW (S : SState) : Prop := ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)

/-- The copy of a cell (region 3) to `p`'s lanes (RBX, `112(%rsp)`, `24(%rsp)`). -/
def σlanes : List (Nat × Sym) := [(25, .load 3 0 8), (26, .load 3 8 8), (28, .load 3 16 8)]

/-- The overlay cell's copy: its lanes, the own range's ends the code reloads. -/
def σlanesO : List (Nat × Sym) := σlanes ++ [(41, .load 1 224 4), (42, .load 1 228 4)]

/-- The copy's writes: `used`, the abandoned flag, `p`'s lanes 1, 2 at `112(%rsp)`, `24(%rsp)`. -/
def limCopy : List (Nat × Nat × Nat) := [(1, 248, 256), (1, 264, 265), (0, 120, 128), (0, 32, 40)]

/-- The abandoned flag or'ed with `state ≠ written` of the cell at region 3 (`orb`). -/
def abS : Sym :=
  .bin .or .W8 (.load 1 264 1) (.bin .merge .W8 (.ptr 3 0)
    (.ite (.not (.cmp .eq .W8 (.load 3 28 1) (.lit 2))) (.lit 1) (.lit 0)))

/-- The overlay cell's count's leaf: the kit's, `nbump` spilled to `32(%rsp)`. -/
def limOv : List (Nat × Nat × Nat) := limOverAt 168 [(0, 40, 41)]

/-- The copy's leaf writes `used` with `u` and the abandoned flag. -/
def CopyW (u : Sym) (S : SState) : Prop :=
  (∀ i < 8, findWrite 1 (248 + i) S.mem = some (u, i)) ∧
    ∀ i < 1, findWrite 1 (264 + i) S.mem = some (abS, i)

/-- The writes of `used`'s word, `usedT`. -/
def UsedT (S : SState) : Prop := ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedT, i)

/-- `nbump`'s byte as the push stores it, from its spill at `32(%rsp)`. -/
def nbH : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 nbB))

end

public section

/-! ## The entry: `ensure`, the own test -/

theorem ok_E_P : EdgeChk (σPageOf hiS ++ σown) E P 3 wE.S0 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_E_O : overLeafOk [(0, 0, 8), (1, 248, 256)] E O T wE.S1 = true ∧
    overLeafOk [(0, 0, 8), (1, 248, 256)] E O T wE.S2 = true := by
  decide +kernel

theorem used_E : UsedT wE.S0 ∧ UsedT wE.S1 ∧ UsedT wE.S2 := by unfold UsedT; decide +kernel

/-- RSP and R15 at the cuts. -/
theorem rsp_read : E.S.reg .rsp = some (.ptr 0 8) ∧ P.S.reg .rsp = some (.ptr 0 8) ∧
    Co.S.reg .rsp = some (.ptr 0 8) ∧ O.S.reg .rsp = some (.ptr 0 8) ∧
    R0.S.reg .rsp = some (.ptr 0 8) ∧ S2.S.reg .rsp = some (.ptr 0 8) ∧
    C2.S.reg .rsp = some (.ptr 0 8) ∧ O2.S.reg .rsp = some (.ptr 0 8) ∧
    G.S.reg .rsp = some (.ptr 0 8) ∧ H.S.reg .rsp = some (.ptr 0 8) ∧
    X.S.reg .rsp = some (.ptr 0 8) ∧ W.S.reg .rsp = some (.ptr 0 8) ∧
    wE.S0.reg .rsp = some (.ptr 0 8) ∧ wR0.S2.reg .rsp = some (.ptr 0 8) ∧
    R0.S.reg .r15 = some (.var 15) ∧ X.S.reg .r15 = some (.var 15) ∧
    W.S.reg .r15 = some (.var 15) := by
  decide +kernel

/-! ## The cell and its copy -/

theorem ok_P_Co : EdgeChk (σCellOf offS) P Co 3 wP.S0 [] = true := by decide +kernel

theorem ok_Co_R0 : EdgeChk σlanes Co R0 3 wCo.S0 limCopy = true ∧ CopyW (.var 43) wCo.S0 := by
  unfold CopyW; decide +kernel

theorem ok_O_R0 : EdgeChk σlanesO O R0 3 wO.S0 limCopy = true ∧ CopyW usedT wO.S0 := by
  unfold CopyW; decide +kernel

/-! ## `bump(a1)` from the copy -/

theorem ok_R0_S2 : EdgeChk (σPageOf hiS ++ []) R0 S2 3 wR0.S2 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_R0_O2 : overLeafOk [(0, 0, 8), (1, 248, 256)] R0 O2 T wR0.S0 = true ∧
    overLeafOk [(0, 0, 8), (1, 248, 256)] R0 O2 T wR0.S1 = true := by
  decide +kernel

/-- The leaves from the copy do not write `used`. -/
theorem keep_R0 : writesWithin wR0.S0 [(0, 0, 8)] = true ∧
    writesWithin wR0.S1 [(0, 0, 8)] = true ∧ writesWithin wR0.S2 [] = true := by
  decide +kernel

theorem ok_S2_C2 : EdgeChk (σCellOf offS) S2 C2 3 wS2.S0 [] = true := by decide +kernel

theorem ok_C2 : EdgeChk [(40, .load 1 64 8)] C2 X 3 wC2.S0 (limCellAt 168) = true ∧
    EdgeChk [(40, .load 1 64 8)] C2 W 3 wC2.S0 (limCellAt 168) = true := by
  decide +kernel

theorem mem_C2 : (∀ i < 4, findWrite 3 (24 + i) wC2.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 1 (260 + i) wC2.S0.mem = some (.un .trunc .W32 countsS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wC2.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

theorem ok_O2_G : EdgeChk σPend O2 G 3 wO2.S0 limOv = true := by decide +kernel

theorem ok_O2_grow : callOk2 σPend [] [] O2 G 3 wO2.S1 ((0, 0, 8) :: limOv) climOverGrow [] = true ∧
    writesWithin wO2.S1 ((0, 0, 8) :: limOv) = true ∧
    (RowKit.low (O2.dirty ++ (0, 0, 8) :: limOv ++ climOverGrow)).all
      (covered σPend [] O2 G) = true ∧
    highBorn O2 (O2.dirty ++ (0, 0, 8) :: limOv ++ climOverGrow) = true ∧
    wO2.S1.reg .rdi = some (.ptr 1 48) ∧ wO2.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem mem_O2 : (∀ i < 4, findWrite 3 (24 + i) wO2.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 3 (24 + i) wO2.S1.mem = some (cntS, i)) := by
  decide +kernel

theorem ok_G_H : EdgeChk σPendS G H 3 wG.S0 [] = true := by decide +kernel

theorem ok_H : EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] H X 3 wH.S0 limPendS = true ∧
    EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] H W 3 wH.S0 limPendS = true := by
  decide +kernel

theorem mem_H :
    (∀ i < 8, findWrite 1 (64 + i) wH.S0.mem = some (.bin .add .W64 (.var 36) (.lit 1), i)) ∧
    (∀ i < 1, findWrite 3 (0 + i) wH.S0.mem = some (nbH, i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wH.S0.mem = some (.un .trunc .W32 (.var 30), i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wH.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

/-! ## `p.as_base()`'s `WildPointer` -/

/-- **To `ExecError::new`**: the edge's check, the error at `192(%rsp)`, the fault at `528(%rsp)`
(the tag and `p`'s three coordinates). -/
theorem ok_W :
    callOk2 [] [] resErr (ErrCall.entry 32 9938 9951) (afterErr 32 9951) 1 wW.S0 (limE 32) climErr
      [] = true ∧
    writesWithin wW.S0 (limE 32) = true ∧
    ((ErrCall.entry 32 9938 9951).dirty ++ (limE 32) ++ climErr).all
      (covered [] (exOf [] resErr) (ErrCall.entry 32 9938 9951) (afterErr 32 9951)) = true ∧
    wW.S0.reg .rsp = some (.ptr 0 0) ∧ wW.S0.reg .rdi = some (.ptr 0 200) ∧
    wW.S0.reg .rcx = some (.ptr 0 (528 + 8)) ∧ wW.S0.reg .rsi = some (.var 31) := by
  decide +kernel

/-- `WildPointer`'s tag `1`, stored at `528(%rsp)`. -/
theorem ok_W_tag : ∀ i < 4, findWrite 0 (536 + i) wW.S0.mem = some (.lit 1, i) := by
  decide +kernel

/-- **After `ExecError::new`, to the error exit.** -/
theorem ok_WX : edgeOk2 [] (afterErr 32 9951) (exitErr 32 10190) 1 wWX.S0 [] = true ∧
    (afterErr 32 9951).dirty.all (covered [] [] (afterErr 32 9951) (exitErr 32 10190)) = true ∧
    wWX.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

public section

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
