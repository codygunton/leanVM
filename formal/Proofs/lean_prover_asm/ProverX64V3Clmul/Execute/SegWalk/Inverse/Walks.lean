module

public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Inverse.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves
public meta import ProverX64V3Clmul.Execute.SegWalk.PutKit.Steps

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the walks from the cuts (`Inverse.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Cuts Walks WalkOf flagT offT idxT σPg)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv (σ1 σB σR σ2 σ3 nRed limR clv invLabel)
open ProverX64V3Clmul.Field.Powers (tableLanes)

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i] entry.i entry.S
sym_walk wAfterErr1 := run code jt [9593, own1.i] afterErr1.i afterErr1.S
sym_walk wOwn1 := run code jt [pgO.i, pg2.i, 9665] own1.i own1.S
sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S
sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S
sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S
sym_walk wOverR := run code jt [cell.i] overR.i overR.S
sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S
sym_walk wEv := run code jt [evR.i] ev.i ev.S
sym_walk wEvR := run code jt [evS.i] evR.i evR.S
sym_walk wEvS := run code jt [obs.i] evS.i evS.S
sym_walk wObs := run code jt [pD.i] obs.i obs.S
sym_walk wPD := run code jt [vIn.i] pD.i pD.S
sym_walk wAfterErr2 := run code jt [9593, vIn.i] afterErr2.i afterErr2.S

sym_walk wV0 := run code jtV [VP.i, A1.i] V0.i V0.S
sym_walk wA1 := run code jtV [B1.i] A1.i A1.S
sym_walk wB1 := run code jtV [VN.i] B1.i B1.S
sym_walk wVN := run code jtV [A2.i] VN.i VN.S
sym_walk wA2 := run code jtV [] A2.i A2.S
sym_walk wVF := run code jtV [A3.i] VF.i VF.S
sym_walk wA3 := run code jtV [B3.i] A3.i A3.S
sym_walk wB3 := run code jtV [VP.i] B3.i B3.S

sym_walk wS := run code jtP [ens.i] start.i start.S
sym_walk wN := run code jtP [pgSlot.i, 9665] ens.i ens.S
sym_walk wP := run code jtP [cellP.i] pgSlot.i pgSlot.S
sym_walk wC := run code jtP [stored.i, exit.i] cellP.i cellP.S
sym_walk wT := run code jtP [grow.i, linked.i] stored.i stored.S
sym_walk wG := run code jtP [evSlot.i] grow.i grow.S
sym_walk wVv := run code jtP [linked.i] evSlot.i evSlot.S
sym_walk wL := run code jtP [exit.i] linked.i linked.S
sym_walk wSp := run code jtP [exit.i] afterSpread.i afterSpread.S


@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The put's frame words stated 16-aligned: `48(%rsp)`. -/
def alOs : List Nat := [56]

/-- The put as a `PutKit` copy: the not-own flag in RBP, the events' length in R13 (`grow_one`
returns at `grow`), the word at `192(%rsp)`, its second lane at `32(%rsp)` (stored in the own test,
`nlim`) and its third in R14, a written cell holding the same word left as it is. -/
def cuts : Cuts where
  ens := ens
  pgSlot := pgSlot
  cell := cellP
  stored := stored
  ret := grow
  grow := grow
  evSlot := evSlot
  linked := linked
  afterSpread := afterSpread
  exit := exit
  D := dirtyP
  vo := 192
  w1 := .var 31
  w2 := .var 32
  sameRw := false
  nlim := nlim

end

public section

theorem cuts_ok : cuts.Ok alOs where
  ens := ⟨rfl, rfl, rfl⟩
  ensB := rfl
  ensR := rfl
  pg := ⟨rfl, rfl, rfl⟩
  pgA := rfl
  pgB := rfl
  cell := ⟨rfl, rfl, rfl⟩
  cellA := rfl
  cellB := rfl
  cellD := rfl
  covConf := by decide +kernel
  covSame := by decide +kernel
  stored := ⟨rfl, rfl, rfl⟩
  storedA := rfl
  storedB := rfl
  storedR := rfl
  ret := ⟨rfl, rfl, rfl⟩
  retA := rfl
  grow := ⟨rfl, rfl, rfl⟩
  growA := rfl
  ev := ⟨rfl, rfl, rfl⟩
  evA := rfl
  evB := rfl
  linked := ⟨rfl, rfl, rfl⟩
  linkedA := rfl
  linkedB := rfl
  linkedR := rfl
  vo := by decide
  val := fun _ hw ↦ by
    simp only [cuts, PutKit.valAt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  after := ⟨rfl, rfl, rfl⟩
  afterA := rfl
  exit := ⟨rfl, rfl, rfl⟩
  exitA := rfl

/-! ## The put's leaves -/

/-- `ensure(p)`: `used` (ghost 47), nothing in the frame. -/
theorem ok_SE : edgeOk2 [(47, PutKit.usedT (.var 33))] start ens 2 wS.S0 [(1, 248, 256)] = true ∧
    (start.dirty ++ [(1, 248, 256)]).all (covered [(47, PutKit.usedT (.var 33))] [] start ens) =
      true := by heavy_decide

/-- To the page's slot: its address, the not-own flag, the cell's offset, the page's index. -/
def σN (S : SState) : List (Nat × Sym) := σPg (rg S .rbp) (rg S .rax) (rg S .rcx)

theorem ok_N_regs : rg wN.S0 .rbp = flagT (.reg .rbp) ∧ rg wN.S2 .rbp = flagT (.reg .rbp) ∧
    rg wN.S2 .rax = offT ∧ rg wN.S2 .rcx = idxT ∧
    rg wN.S4 .rbp = .lit 0 ∧ rg wN.S4 .rax = offT ∧ rg wN.S4 .rcx = idxT := by heavy_decide

theorem ok_NO (S : SState) (hS : S = wN.S0) :
    callOk2 [(34, flagT (.reg .rbp))] [(.rax, 22)] [] ens cellP 2 S (limCall ++ nlim) climSeg [] =
      true ∧
    writesWithin S (limCall ++ nlim) = true ∧
    (ens.dirty ++ (limCall ++ nlim) ++ climSeg).all
      (covered [(34, flagT (.reg .rbp))] (exOf [(.rax, 22)] []) ens cellP) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 1 0) ∧
    S.reg .rsi = some (.un .trunc .W32 (.var 33)) := by
  subst hS; decide +kernel

theorem ok_NP (S : SState) (hS : S = wN.S2 ∨ S = wN.S4) :
    edgeOk2 (σN S) ens pgSlot 2 S nlim = true ∧
      (ens.dirty ++ nlim).all (covered (σN S) [] ens pgSlot) = true := by
  rcases hS with rfl | rfl <;> decide +kernel

theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem ok_PC : edgeOk2 [(22, rg wP.S0 .rax)] pgSlot cellP 2 wP.S0 [] = true ∧
    pgSlot.dirty.all (covered [(22, rg wP.S0 .rax)] [] pgSlot cellP) = true ∧
    rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by heavy_decide

/-- The store: its edge, the old state, the word's lanes, the state `written`, the count kept. -/
theorem ok_CT : edgeOk2 [(48, .un (.zext .W8) .W32 (.load 2 28 1))] cellP stored 2 wC.S0
      [(2, 0, 32)] = true ∧
    dirtyP.all (covered [(48, .un (.zext .W8) .W32 (.load 2 28 1))] [] cellP stored) = true ∧
    (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none) := by heavy_decide

theorem ok_CX (S : SState) (hS : S = wC.S1 ∨ S = wC.S2 ∨ S = wC.S4) :
    edgeOk2 [] cellP exit 2 S limAb = true ∧
      (∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)) := by
  rcases hS with rfl | rfl | rfl <;> decide +kernel

theorem ok_CS : edgeOk2 [] cellP exit 2 wC.S3 [] = true := by heavy_decide

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by heavy_decide

theorem ok_TG : edgeOk2 [(38, .load 1 16 8)] stored grow 2 wT.S1 [] = true ∧
    stored.dirty.all (covered [(38, .load 1 16 8)] [] stored grow) = true := by heavy_decide

theorem ok_TGc : callOk2 [(38, .load 1 16 8)] [] [] stored grow 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (stored.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] stored grow) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by heavy_decide

theorem ok_GV :
    edgeOk2 [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]
      grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))),
      (39, .load 1 8 8)] [] grow evSlot) = true := by heavy_decide

theorem ok_VL : edgeOk2 [] evSlot linked 2 wVv.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wVv.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wVv.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wVv.S0.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wVv.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wVv.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wVv.S0.mem = some (.var 32, i)) := by heavy_decide

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S1 limCall climSeg [] = true ∧
    writesWithin wL.S1 limCall = true ∧
    (linked.dirty ++ limCall ++ climSeg).all (covered [] [] linked afterSpread) = true ∧
    wL.S1.reg .rsp = some (.ptr 0 0) ∧ wL.S1.reg .rdi = some (.ptr 1 0) ∧
    wL.S1.reg .rsi = some (.un .trunc .W32 (.var 33)) ∧ wL.S1.reg .rdx = some (.ptr 0 200) := by
  heavy_decide

theorem ok_LX : edgeOk2 [] linked exit 2 wL.S0 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by heavy_decide

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wSp.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by heavy_decide

/-- **The put's walks**, each leaf of its kind. -/
theorem walks : Walks cuts jtP where
  n := .of wN
    ⟨.inl ⟨rfl, by decide +kernel, _, _, rfl, (ok_NO _ rfl).1, (ok_NO _ rfl).2.1,
        (ok_NO _ rfl).2.2.1, (ok_NO _ rfl).2.2.2.1, (ok_NO _ rfl).2.2.2.2.1, (ok_NO _ rfl).2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, (ok_NP _ (.inl rfl)).1, (ok_NP _ (.inl rfl)).2⟩),
      .inl ⟨rfl, by decide +kernel, _, _, rfl, (ok_NO _ rfl).1, (ok_NO _ rfl).2.1,
        (ok_NO _ rfl).2.2.1, (ok_NO _ rfl).2.2.2.1, (ok_NO _ rfl).2.2.2.2.1, (ok_NO _ rfl).2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, (ok_NP _ (.inl rfl)).1, (ok_NP _ (.inl rfl)).2⟩),
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inr ⟨by decide +kernel, ok_N_regs.2.2.2.2.1⟩,
        ok_N_regs.2.2.2.2.2.1, ok_N_regs.2.2.2.2.2.2, (ok_NP _ (.inr rfl)).1,
        (ok_NP _ (.inr rfl)).2⟩), trivial⟩
  p := .of wP ⟨⟨rfl, _, ok_PC.2.2, ok_PC.1, ok_PC.2.1⟩, trivial⟩
  c := .of wC
    ⟨.inl ⟨rfl, by decide +kernel, _, rfl, ok_CT.1, ok_CT.2.1, ok_CT.2.2.1, ok_CT.2.2.2.1,
        ok_CT.2.2.2.2.1, ok_CT.2.2.2.2.2.1, ok_CT.2.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inl rfl)).1, (ok_CX _ (.inl rfl)).2⟩),
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inr (.inl rfl))).1,
        (ok_CX _ (.inr (.inl rfl))).2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, ok_CS⟩),
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inr (.inr rfl))).1,
        (ok_CX _ (.inr (.inr rfl))).2⟩), trivial⟩
  t := .of wT
    ⟨.inl ⟨rfl, by decide +kernel, ok_TL.1, ok_TL.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, _, rfl, ok_TG.1, ok_TG.2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, _, rfl, ok_TGc.1, ok_TGc.2.1, ok_TGc.2.2.1,
        ok_TGc.2.2.2.1, ok_TGc.2.2.2.2⟩), trivial⟩
  r := .inl rfl
  g := .of wG ⟨⟨rfl, _, _, rfl, rfl, ok_GV.1, ok_GV.2⟩, trivial⟩
  v := .of wVv ⟨⟨rfl, ok_VL.1, ok_VL.2.1, ok_VL.2.2⟩, trivial⟩
  l := .of wL
    ⟨.inr ⟨rfl, by decide +kernel, ok_LX.1, ok_LX.2⟩,
      .inl ⟨rfl, by decide +kernel, ok_LS.1, ok_LS.2.1, ok_LS.2.2.1, ok_LS.2.2.2.1,
        ok_LS.2.2.2.2.1, ok_LS.2.2.2.2.2.1, ok_LS.2.2.2.2.2.2⟩, trivial⟩
  a := .of wSp ⟨⟨rfl, ok_SX.1, ok_SX.2⟩, trivial⟩

end


/-! ## The inverse's leaves -/

@[expose] public section

/-- To `A1`: `m`'s unreduced product (`Arith.Back.Inv.σ1` without its cell). -/
def σM : List (Nat × Sym) := σ1.tail

/-- To `A3`: `t`'s unreduced `y^0`, `y^1` coefficients (`σ3`'s first four). -/
def σTa : List (Nat × Sym) := σ3.take 4

/-- To `B3`: those reduced, and `t`'s `y^2` coefficient (`σ3`'s last two). -/
def σTb : List (Nat × Sym) := σB ++ σ3.drop 4

/-- To `VP` with a zero word: zero. -/
def σV0 : List (Nat × Sym) := [(51, .lit 0), (52, .lit 0), (53, .lit 0)]

/-- The writes of the walks to `VP`: `48(%rsp)`, `192(%rsp)`. -/
def limP : List (Nat × Nat × Nat) := [(0, 56, 72), (0, 200, 224)]

/-- `m`'s writes: `32(%rsp)` to `64`. -/
def limM : List (Nat × Nat × Nat) := [(0, 40, 72)]

/-- `k`'s word zero: its lanes `or`ed. -/
def zeroC : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.var 23) (.var 13)) (.var 14)) (.lit 0)

end

public section

theorem ok_V0 : run code jtV [VP.i, A1.i] V0.i V0.S =
    some [⟨[(zeroC, true)], wV0.S0, .at VP.i⟩, ⟨[(zeroC, false)], wV0.S1, .at A1.i⟩] := wV0

theorem ok_V0P : edgeOk2 σV0 V0 VP 2 wV0.S0 limP = true ∧
    (V0.dirty ++ limP).all (covered σV0 [] V0 VP) = true := by heavy_decide

theorem ok_V0A : edgeOk2 σM V0 A1 2 wV0.S1 [] = true ∧
    (V0.dirty ++ []).all (covered σM [] V0 A1) = true := by heavy_decide

theorem ok_A1 : edgeOk2 σB A1 B1 2 wA1.S0 [] = true ∧
    (A1.dirty ++ []).all (covered σB [] A1 B1) = true := by heavy_decide

theorem ok_B1 : edgeOk2 (σR 44) B1 VN 2 wB1.S0 [] = true ∧
    (B1.dirty ++ []).all (covered (σR 44) [] B1 VN) = true := by heavy_decide

theorem ok_VN : edgeOk2 σ2 VN A2 2 wVN.S0 limM = true ∧
    (VN.dirty ++ limM).all (covered σ2 [] VN A2) = true := by heavy_decide

/-- The call of `F64::inv`: RAX its result (ghost 47), the return slot its one write; RDI the
norm's `c0`, RSP the frame's `0`. -/
theorem ok_call : callOk2 [] [(.rax, 47)] [] A2 VF 2 wA2.S0 limR [] [] = true ∧
    (A2.dirty ++ limR ++ []).all (covered [] (exOf [(.rax, 47)] []) A2 VF) = true ∧
    wA2.S0.reg .rdi = some nRed ∧ wA2.S0.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_VF : edgeOk2 σTa VF A3 2 wVF.S0 [] = true ∧
    (VF.dirty ++ []).all (covered σTa [] VF A3) = true := by heavy_decide

theorem ok_A3 : edgeOk2 σTb A3 B3 2 wA3.S0 [] = true ∧
    (A3.dirty ++ []).all (covered σTb [] A3 B3) = true := by heavy_decide

theorem ok_B3 : edgeOk2 (σR 51) B3 VP 2 wB3.S0 limP = true ∧
    (B3.dirty ++ limP).all (covered (σR 51) [] B3 VP) = true := by heavy_decide

end

/-! ## The observe's and `p`'s leaves -/

@[expose] public section

/-- The cell `a = fp + value`, as the entry's leaf forms it in RBX. -/
abbrev aS : Sym := .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 60))

/-- The cell `p = fp + dst`, as `pD`'s leaf forms it in RBX. -/
abbrev pS : Sym := .bin .add .W64 (.var 55) (.load 2 8 4)

/-- `ExecError::new`'s result at `192(%rsp)` (`ErrStep.errRes`), its 104 bytes (`errClim`); the
calls' writes: the return slot, the fault's tag at `528(%rsp)`. -/
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]

/-- The word read from the cell (`GetKit.σW`). -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- To the events' `Vec` with room: the length. -/
def σG : List (Nat × Sym) := [(38, .load 1 16 8)]

/-- To the event's slot: its address, the events' pointer. -/
def σV : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

/-- The new event's writes: the events' length, the event. -/
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

/-- The second own range's not-own flag, as rustc's `setae`/`setb`/`orb` leave it in BPL. -/
abbrev flagE : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .rbp)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .rbp)
        (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
          (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
        (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
        (.lit 1) (.lit 0))))

/-- The first range's own cell's address: the page's pointer and the cell's offset. -/
def a22O : Sym := .bin .add .W64 (.load 2 0 8) (.var 36)

end

public section

theorem ok_entryOwn : edgeOk2 [(33, aS)] entry own1 2 wEntry.S0 [] = true ∧
    (entry.dirty ++ []).all (covered [(33, aS)] [] entry own1) = true := by heavy_decide

theorem ok_entryErr : callOk2 [] [] resErr entry afterErr1 2 wEntry.S1 limErr climErr [] = true ∧
    writesWithin wEntry.S1 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) entry afterErr1) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S1.reg .rcx = some (.ptr 0 536) ∧ wEntry.S1.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wEntry.S1.mem = some (.lit 6, i)) := by heavy_decide

theorem ok_err1Exit : edgeOk2 [] afterErr1 exitErr 2 wAfterErr1.S0 [] = true ∧
    afterErr1.dirty.all (covered [] [] afterErr1 exitErr) = true := by heavy_decide

theorem ok_ownPgO : edgeOk2 (σPg (.lit 0) offT (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] = true ∧
    own1.dirty.all (covered (σPg (.lit 0) offT (rg wOwn1.S4 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S4 .rax = idxT := by heavy_decide

theorem ok_ownPg2 :
    edgeOk2 (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx)) own1 pg2 2 wOwn1.S1 [] =
      true ∧
    own1.dirty.all (covered (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx)) []
      own1 pg2) = true ∧
    rg wOwn1.S1 .rax = offT ∧ rg wOwn1.S1 .rcx = idxT := by heavy_decide

theorem ok_ownOver : callOk2 [(34, rg wOwn1.S2 .rbp)] [(.rax, 22)] [] own1 overR 2 wOwn1.S2 limCall
      climSeg [] = true ∧ writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wOwn1.S2 .rbp)] (exOf [(.rax, 22)] []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by heavy_decide

/-- The second own range's not-own flag in RBP (`ObsKit.flag2_low`'s form). -/
theorem ok_ownFlag : rg wOwn1.S1 .rbp = flagE ∧ rg wOwn1.S2 .rbp = flagE := by heavy_decide

theorem ok_ownPanic : wOwn1.S0.reg .rsp = some (.ptr 0 8) ∧ wOwn1.S3.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem ok_pgOCell : edgeOk2 [(22, a22O), (48, rg wPgO.S0 .rax)] pgO cellO 2 wPgO.S0 [] = true ∧
    pgO.dirty.all (covered [(22, a22O), (48, rg wPgO.S0 .rax)] [] pgO cellO) = true ∧
    rg wPgO.S0 .rax = .load 2 0 8 := by heavy_decide

theorem ok_pg2Cell : edgeOk2 [(22, rg wPg2.S0 .rax)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, rg wPg2.S0 .rax)] [] pg2 cell) = true ∧
    rg wPg2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by heavy_decide

theorem ok_overRCell : edgeOk2 [] overR cell 3 wOverR.S0 [] = true ∧
    overR.dirty.all (covered [] [] overR cell) = true := by heavy_decide

theorem ok_cellOKeep : edgeOk2 σW cellO obs 2 wCellO.S1 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cellO obs) = true := by heavy_decide

theorem ok_cellOAb : edgeOk2 σW cellO obs 2 wCellO.S0 ([] ++ limAb) = true ∧
    (dirtyRs ++ ([] ++ limAb)).all (covered σW [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S0.mem = some (.lit 1, i)) := by heavy_decide

theorem ok_cellKeep : edgeOk2 σW cell obs 2 wCell.S0 [] = true ∧
    edgeOk2 σW cell obs 2 wCell.S1 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cell obs) = true := by heavy_decide

theorem ok_cellAb : edgeOk2 σW cell obs 2 wCell.S2 ([] ++ limAb) = true ∧
    edgeOk2 σW cell obs 2 wCell.S5 ([] ++ limAb) = true ∧
    (dirtyRs ++ ([] ++ limAb)).all (covered σW [] cell obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S5.mem = some (.lit 1, i)) := by heavy_decide

theorem ok_cellEv : edgeOk2 σW cell ev 2 wCell.S0 [] = true ∧
    edgeOk2 σW cell ev 2 wCell.S3 [] = true ∧ edgeOk2 σW cell ev 2 wCell.S4 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cell ev) = true := by heavy_decide

theorem ok_evRoom : edgeOk2 σG ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered σG [] ev evR) = true := by heavy_decide

theorem ok_evGrow : callOk2 σG [] [] ev evR 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered σG [] ev evR) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by heavy_decide

theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered σV [] evR evS) = true := by heavy_decide

theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 limEv = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  heavy_decide

theorem ok_obsHint : edgeOk2 [] obs pD 2 wObs.S0 [] = true ∧
    (obs.dirty ++ []).all (covered [] [] obs pD) = true := by heavy_decide

theorem ok_pDIn : edgeOk2 [(49, pS)] pD vIn 2 wPD.S0 [] = true ∧
    (pD.dirty ++ []).all (covered [(49, pS)] [] pD vIn) = true := by heavy_decide

theorem ok_pDErr : callOk2 [] [] resErr pD afterErr2 2 wPD.S1 limErr climErr [] = true ∧
    writesWithin wPD.S1 limErr = true ∧
    (pD.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) pD afterErr2) = true ∧
    wPD.S1.reg .rsp = some (.ptr 0 0) ∧ wPD.S1.reg .rdi = some (.ptr 0 200) ∧
    wPD.S1.reg .rcx = some (.ptr 0 536) ∧ wPD.S1.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wPD.S1.mem = some (.lit 6, i)) := by heavy_decide

theorem ok_err2Exit : edgeOk2 [] afterErr2 exitErr 2 wAfterErr2.S0 [] = true ∧
    afterErr2.dirty.all (covered [] [] afterErr2 exitErr) = true := by heavy_decide

end


end ProverX64V3Clmul.Execute.SegWalk.Inverse
