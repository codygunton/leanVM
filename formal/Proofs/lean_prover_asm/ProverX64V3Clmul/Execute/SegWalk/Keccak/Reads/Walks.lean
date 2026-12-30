module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: one iteration's walks

One `sym_walk` per cut of an iteration (`Reads.Cuts`), the same for every iteration, and each
edge's check (`decide +kernel`). The code raises a cell's count with `leal 1(%r13)` (5054, 5073),
where the bump kit's leaves expect `incl` (`RowKit.cntS`); `fixS` restates such a leaf's stores
with the kit's values, equal in every environment (`Reads.Leaves`), and the checks are of the
restated leaves.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk σPageOf σCellOf highBorn σPend σPendS
  limCellAt limOverAt climOverGrow limPendS usedS cntS countsS nbumpW)

set_option Elab.async false

/-- A cut's state with `96(%rsp)` (region 0's `104`) 16-aligned, a fact the proof adds
(`Match.withBound`): the copy's `vmovdqa` stores there. -/
@[expose] public def al96 (S : SState) : SState := S.withBound (alignFactAt 0 104 16).1 1

sym_walk wE := run code jt [P.i, 9665] E.i E.S
sym_walk wP := run code jt [Co.i] P.i P.S
sym_walk wCo := run code jt [R0.i] Co.i (al96 Co.S)
sym_walk wO := run code jt [R0.i] O.i (al96 O.S)
sym_walk wR0 := run code jt [S2.i, 9665, R1.i] R0.i R0.S
sym_walk wR1 := run code jt [] R1.i R1.S
sym_walk wS2 := run code jt [C2.i] S2.i S2.S
sym_walk wC2 := run code jt [X.i, W.i] C2.i C2.S
sym_walk wO2 := run code jt [G.i] O2.i O2.S
sym_walk wG := run code jt [H.i] G.i G.S
sym_walk wGr := run code jt [H.i] 5082 Gr.S
sym_walk wH := run code jt [X.i, W.i] H.i H.S
sym_walk wEn := run code jt [E.i] En.i En.S

@[expose] public section

/-- The count raised as the code forms it, `leal 1(%r13)` of the count loaded. -/
def cntL : Sym := .un .trunc .W32 (.bin .add .W64 (.load 3 24 4) (.lit 1))

/-- `counts = max(counts, count + 1)` from `cntL`. -/
def countsL : Sym :=
  .ite (.and (.not (.cmp .ult .W32 cntL (.load 1 260 4))) (.not (.cmp .eq .W32 cntL (.load 1 260 4))))
    cntL (.load 1 260 4)

/-- A stored value restated with the kit's: `cntL` as `cntS`, `countsL`'s `u32` as `countsS`'s. -/
def fixV (v : Sym) : Sym :=
  if v = cntL then cntS
  else if v = .un .trunc .W32 countsL then .un .trunc .W32 countsS else v

/-- A leaf's stores restated with the kit's values (`fixV`). -/
def fixS (S : SState) : SState := { S with mem := S.mem.map fun w ↦ { w with v := fixV w.v } }

/-- `X`'s state at iteration `i`: R12 `4 i`, RAX `272 - 16 i` (ghosts 55 and 56 there), `96(%rsp)`
16-aligned. -/
def Xs (i : Nat) : SState :=
  al96 ((X.S.setReg .r12 (some (.lit (4 * i)))).setReg .rax (some (.lit (272 - 16 * i))))

/-- The edge from the entry to the first read: cell `0`, R12 `0`, the counter `272`, EBP's `u32`. -/
def σEn : List (Nat × Sym) :=
  [(30, cellS 0), (55, .lit 0), (56, .lit 272), (52, .un .trunc .W32 (.var 51))]

/-- The entry's writes: the flags' spills, the counter. -/
def limEn : List (Nat × Nat × Nat) := [(0, 1320, 1328), (0, 1084, 1088), (0, 56, 64)]

/-- The edge from read `i` to read `i + 1`: its cell, R12, the counter, read `i`'s limbs and
count. -/
def σX (i : Nat) : List (Nat × Sym) :=
  [(30, cellS (i + 1)), (55, .lit (4 * (i + 1))), (56, .lit (272 - 16 * (i + 1))),
    (limbG i, .var 25), (limbG i + 1, .var 26), (cntG i, .un .trunc .W32 (.var 90))]

/-- The edge after the last read: its limbs and count. -/
def σD : List (Nat × Sym) :=
  [(limbG 16, .var 25), (limbG 16 + 1, .var 26), (cntG 16, .un .trunc .W32 (.var 90))]

/-- An iteration's end's writes: the limbs, the count, the counter. -/
def limX : List (Nat × Nat × Nat) := [(0, 200, 472), (0, 2120, 2188), (0, 56, 64)]

/-- **Read `i`'s end walk's leaf**: on to read `i + 1` (`E`), after the last to `D`. -/
def xChk (i : Nat) : Option (List Leaf) → Bool
  | some [l] =>
    if i < 16 then decide (l.conds = []) && decide (l.stop = .at E.i) &&
      EdgeChk (σX i) X E 3 l.S limX
    else decide (l.conds = []) && decide (l.stop = .at D.i) && EdgeChk σD X D 3 l.S limX
  | _ => false

/-- The over call's leaves' checks: `Segment::over(self, c)` from `A` (ESI `x`), the overlay cell
in RAX at `B`, after the writes `lim`. -/
def overLeafOk (lim : List (Nat × Nat × Nat)) (A B : Cut2) (x : Sym) (S : SState) : Bool :=
  callOk2 [] [(.rax, 23)] [] A B 3 S lim [(1, 0, 272)] [] && writesWithin S lim &&
    (RowKit.low (A.dirty ++ lim ++ [(1, 0, 272)])).all (covered [] (exOf [(.rax, 23)] []) A B) &&
    highBorn A (A.dirty ++ lim ++ [(1, 0, 272)]) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0) && S.reg .rsi == some x

/-- The writes of `used`'s word, `usedS`. -/
def UsedW (S : SState) : Prop := ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)

/-- The own range's ends and `used` from the entry's leaf: ghosts 41, 42, 43. -/
def σown : List (Nat × Sym) := [(41, .load 1 224 4), (42, .load 1 228 4), (43, usedS)]

/-- The copy of a cell (region 3): its low limbs at `96(%rsp)`, its top limb in RDI. -/
def σlanes : List (Nat × Sym) := [(25, .load 3 0 8), (26, .load 3 8 8), (28, .load 3 16 8)]

/-- The overlay cell's copy: its limbs, the own range's ends the code reloads. -/
def σlanesO : List (Nat × Sym) := σlanes ++ [(41, .load 1 224 4), (42, .load 1 228 4)]

/-- The copy's writes: `used`, the abandoned flag, the low limbs at `96(%rsp)`. -/
def limCopy : List (Nat × Nat × Nat) := [(1, 248, 256), (1, 264, 265), (0, 104, 120)]

/-- The abandoned flag or'ed with `state ≠ written` of the cell at region 3 (`orb`). -/
def abS : Sym :=
  .bin .or .W8 (.load 1 264 1) (.bin .merge .W8 (.ptr 3 0)
    (.ite (.not (.cmp .eq .W8 (.load 3 28 1) (.lit 2))) (.lit 1) (.lit 0)))

/-- The copy's leaf writes `used` with `u` and the abandoned flag. -/
def CopyW (u : Sym) (S : SState) : Prop :=
  (∀ i < 8, findWrite 1 (248 + i) S.mem = some (u, i)) ∧
    ∀ i < 1, findWrite 1 (264 + i) S.mem = some (abS, i)

/-- The overlay cell's count's leaf: the kit's, the top limb's spill and `nbump`'s (`24(%rsp)`,
`32`), the count's spill none (the counter's word, in place). -/
def limOv : List (Nat × Nat × Nat) := limOverAt 56 [(0, 32, 48)]

/-- The own cell's leaf: the kit's, the count's spill none (the counter's word, in place). -/
def limCl : List (Nat × Nat × Nat) := limCellAt 56

/-- `nbump`'s byte as the push stores it, from its spill at `24(%rsp)`. -/
def nbH : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 nbB))

/-- The push's leaf's writes: the kit's, the top limb reloaded from its spill. -/
def σpushX : List (Nat × Sym) := [(40, .bin .add .W64 (.var 36) (.lit 1))]

end

public section

/-! ## The loop -/

theorem ok_En : EdgeChk σEn En E 3 wEn.S0 limEn = true := by decide +kernel

/-- **Each read's end** passes `xChk`. -/
theorem ok_X : (List.range 17).all (fun i ↦ xChk i (run code jt [E.i, D.i] X.i (Xs i))) = true := by
  decide +kernel

/-! ## The entry: `ensure`, the own test -/

theorem ok_E_P : EdgeChk (σPageOf hiS ++ σown) E P 3 wE.S0 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_E_O : overLeafOk [(0, 0, 8), (1, 248, 256)] E O T wE.S1 = true ∧
    overLeafOk [(0, 0, 8), (1, 248, 256)] E O T wE.S2 = true := by
  decide +kernel

theorem used_E : UsedW wE.S0 ∧ UsedW wE.S1 ∧ UsedW wE.S2 := by unfold UsedW; decide +kernel

/-- RSP and R15 at the cuts. -/
theorem rsp_read : E.S.reg .rsp = some (.ptr 0 8) ∧ P.S.reg .rsp = some (.ptr 0 8) ∧
    Co.S.reg .rsp = some (.ptr 0 8) ∧ O.S.reg .rsp = some (.ptr 0 8) ∧
    R0.S.reg .rsp = some (.ptr 0 8) ∧ S2.S.reg .rsp = some (.ptr 0 8) ∧
    C2.S.reg .rsp = some (.ptr 0 8) ∧ O2.S.reg .rsp = some (.ptr 0 8) ∧
    G.S.reg .rsp = some (.ptr 0 8) ∧ H.S.reg .rsp = some (.ptr 0 8) ∧
    X.S.reg .rsp = some (.ptr 0 8) ∧ W.S.reg .rsp = some (.ptr 0 8) ∧
    wE.S0.reg .rsp = some (.ptr 0 8) ∧ wR0.S2.reg .rsp = some (.ptr 0 8) ∧
    Gr.S.reg .rsp = some (.ptr 0 8) ∧ D.S.reg .rsp = some (.ptr 0 8) ∧
    E.S.reg .r15 = some (.var 15) ∧ R0.S.reg .r15 = some (.var 15) ∧
    X.S.reg .r15 = some (.var 15) ∧ W.S.reg .r15 = some (.var 15) ∧
    D.S.reg .r15 = some (.var 15) ∧ R1.S.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## The cell and its copy -/

theorem ok_P_Co : EdgeChk (σCellOf offS) P Co 3 wP.S0 [] = true := by decide +kernel

theorem ok_Co_R0 : EdgeChk σlanes Co R0 3 wCo.S0 limCopy = true ∧ CopyW (.var 43) wCo.S0 := by
  unfold CopyW; decide +kernel

theorem ok_O_R0 : EdgeChk σlanesO O R0 3 wO.S0 limCopy = true ∧ CopyW usedS wO.S0 := by
  unfold CopyW; decide +kernel

/-! ## `bump(cell)` from the copy -/

theorem ok_R0_S2 : EdgeChk (σPageOf hiS ++ []) R0 S2 3 wR0.S2 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_R0_R1 : EdgeChk [] R0 R1 3 wR0.S0 [(0, 40, 48)] = true ∧
    EdgeChk [] R0 R1 3 wR0.S1 [(0, 40, 48)] = true := by
  decide +kernel

theorem ok_R1_O2 : overLeafOk [(0, 0, 8), (1, 248, 256)] R1 O2 T wR1.S0 = true ∧
    writesWithin wR1.S0 [(0, 0, 8)] = true := by
  decide +kernel

/-- The leaf to the own cell's page writes nothing. -/
theorem keep_R0 : writesWithin wR0.S2 [] = true := by
  decide +kernel

theorem ok_S2_C2 : EdgeChk (σCellOf offS) S2 C2 3 wS2.S0 [] = true := by decide +kernel

theorem ok_C2 : EdgeChk RowKit.σCnt C2 X 3 (fixS wC2.S0) limCl = true ∧
    EdgeChk RowKit.σCnt C2 W 3 (fixS wC2.S0) limCl = true := by
  decide +kernel

theorem mem_C2 : (∀ i < 4, findWrite 3 (24 + i) (fixS wC2.S0).mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 1 (260 + i) (fixS wC2.S0).mem = some (.un .trunc .W32 countsS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) (fixS wC2.S0).mem = some (nbumpW.v, i)) := by
  decide +kernel

theorem ok_O2_G : EdgeChk σPend O2 G 3 (fixS wO2.S0) limOv = true := by decide +kernel

theorem ok_O2_grow :
    callOk2 σPend [] [] O2 Gr 3 (fixS wO2.S1) ((0, 0, 8) :: limOv) climOverGrow [] = true ∧
    writesWithin (fixS wO2.S1) ((0, 0, 8) :: limOv) = true ∧
    (RowKit.low (O2.dirty ++ (0, 0, 8) :: limOv ++ climOverGrow)).all
      (covered σPend [] O2 Gr) = true ∧
    highBorn O2 (O2.dirty ++ (0, 0, 8) :: limOv ++ climOverGrow) = true ∧
    wO2.S1.reg .rdi = some (.ptr 1 48) ∧ wO2.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem mem_O2 : (∀ i < 4, findWrite 3 (24 + i) (fixS wO2.S0).mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 3 (24 + i) (fixS wO2.S1).mem = some (cntS, i)) := by
  decide +kernel

theorem ok_G_H : EdgeChk σPendS G H 3 wG.S0 [] = true := by decide +kernel

theorem ok_Gr_H : EdgeChk σPendS Gr H 3 wGr.S0 [] = true := by decide +kernel

theorem ok_H : EdgeChk σpushX H X 3 wH.S0 limPendS = true ∧
    EdgeChk σpushX H W 3 wH.S0 limPendS = true := by
  decide +kernel

theorem mem_H :
    (∀ i < 8, findWrite 1 (64 + i) wH.S0.mem = some (.bin .add .W64 (.var 36) (.lit 1), i)) ∧
    (∀ i < 1, findWrite 3 (0 + i) wH.S0.mem = some (nbH, i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wH.S0.mem = some (.un .trunc .W32 (.var 30), i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wH.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
