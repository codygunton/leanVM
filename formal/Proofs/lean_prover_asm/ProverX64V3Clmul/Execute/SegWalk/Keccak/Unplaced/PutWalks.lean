module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.PutRun

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: `put`'s walks

The walks of the inlined `put` (`ens` to `exit`, `Unplaced.Cuts`), the copy's cuts as
`PutKit.Cuts` (`cuts`, `cuts_ok`), each walk's leaves of `PutRun`'s and `PutKit`'s kinds
(`walks`), the checks by `decide +kernel`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Cuts Walks WalkOf σPg idxT)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)

set_option Elab.async false

sym_walk wN := run code jt [pgSlot.i, cell.i, 10575] ens.i ens.S

sym_walk wP := run code jt [cell.i] pgSlot.i pgSlot.S

sym_walk wC := run code jt [stored.i, exit.i] cell.i cell.S

sym_walk wT := run code jt [grow.i, linked.i] stored.i stored.S

sym_walk wG := run code jt [evSlot.i] grow.i grow.S

sym_walk wV := run code jt [linked.i] evSlot.i evSlot.S

sym_walk wL := run code jt [exit.i] linked.i linked.S

sym_walk wS := run code jt [exit.i] afterSpread.i afterSpread.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The unplaced write's `put` as a `PutKit` copy: the word's second lane ghost 31, its third
zero; a written cell holding the same word left as it is. -/
def cuts : Cuts where
  ens := ens
  pgSlot := pgSlot
  cell := cell
  stored := stored
  ret := grow
  grow := grow
  evSlot := evSlot
  linked := linked
  afterSpread := afterSpread
  exit := exit
  D := dirtyRs
  vo := 1536
  w1 := .var 31
  w2 := .lit 0
  sameRw := false

end

public section

theorem cuts_ok : cuts.Ok [] where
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
  val := by decide
  after := ⟨rfl, rfl, rfl⟩
  afterA := rfl
  exit := ⟨rfl, rfl, rfl⟩
  exitA := rfl

/-! ## The own test -/

theorem ok_NO : callOk2 [(34, flagK (.reg .r12))] [(.rax, 22)] [] ens cell 2 wN.S0
      (limCall ++ []) climSeg [] = true ∧
    writesWithin wN.S0 (limCall ++ []) = true ∧
    (ens.dirty ++ (limCall ++ []) ++ climSeg).all
      (covered [(34, flagK (.reg .r12))] (exOf [(.rax, 22)] []) ens cell) = true ∧
    wN.S0.reg .rsp = some (.ptr 0 0) ∧ wN.S0.reg .rdi = some (.ptr 1 0) ∧
    wN.S0.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_N_r12 : rg wN.S0 .r12 = flagK (.reg .r12) ∧ rg wN.S2 .r12 = flagK (.reg .r12) := by
  decide +kernel

theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_NP2 : edgeOk2 (σPg (flagK (.reg .r12)) offK idxT) ens pgSlot 2 wN.S2 [] = true ∧
    (ens.dirty ++ []).all (covered (σPg (flagK (.reg .r12)) offK idxT) [] ens pgSlot) = true := by
  decide +kernel

theorem ok_NP4 : edgeOk2 (σPg (.lit 0) offK idxT) ens pgSlot 2 wN.S4 [] = true ∧
    (ens.dirty ++ []).all (covered (σPg (.lit 0) offK idxT) [] ens pgSlot) = true := by
  decide +kernel

/-! ## The slot, the store, the event, `spread` -/

theorem ok_PC : edgeOk2 [(22, .bin .add .W64 (.load 2 0 8) (.var 36))] pgSlot cell 2 wP.S0 [] =
      true ∧
    pgSlot.dirty.all (covered [(22, .bin .add .W64 (.load 2 0 8) (.var 36))] [] pgSlot cell) =
      true := by decide +kernel

theorem ok_CT : edgeOk2 [(48, .un (.zext .W8) .W32 (.load 2 28 1))] cell stored 2 wC.S0
      [(2, 0, 32)] = true ∧
    dirtyRs.all (covered [(48, .un (.zext .W8) .W32 (.load 2 28 1))] [] cell stored) = true := by
  decide +kernel

theorem ok_C_store : (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none) := by decide +kernel

theorem ok_CX : edgeOk2 [] cell exit 2 wC.S1 limAb = true ∧
    edgeOk2 [] cell exit 2 wC.S2 limAb = true ∧ edgeOk2 [] cell exit 2 wC.S3 [] = true ∧
    edgeOk2 [] cell exit 2 wC.S4 limAb = true := by decide +kernel

theorem ok_C_ab : (∀ i < 1, findWrite 1 (264 + i) wC.S1.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S4.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by decide +kernel
theorem ok_TG : edgeOk2 [(38, .load 1 16 8)] stored grow 2 wT.S1 [] = true ∧
    stored.dirty.all (covered [(38, .load 1 16 8)] [] stored grow) = true := by decide +kernel
theorem ok_TGc : callOk2 [(38, .load 1 16 8)] [] [] stored grow 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (stored.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] stored grow) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_GV :
    edgeOk2 [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]
      grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))),
      (39, .load 1 8 8)] [] grow evSlot) = true := by decide +kernel

theorem ok_VL : edgeOk2 [] evSlot linked 2 wV.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true := by decide +kernel

theorem ok_V_push : (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem =
      some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.lit 0, i)) := by decide +kernel

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S0 limCall climSeg [] = true ∧
    writesWithin wL.S0 limCall = true ∧
    (linked.dirty ++ limCall ++ climSeg).all (covered [] [] linked afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some (.un .trunc .W32 (.var 33)) ∧
    wL.S0.reg .rdx = some (.ptr 0 ((1536 : Nat) + 8 : Int)) := by decide +kernel
theorem ok_LX : edgeOk2 [] linked exit 2 wL.S1 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wS.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by decide +kernel

/-- **The copy's walks**, each leaf of its kind. -/
theorem walks : WalksK cuts jt where
  n := .of wN
    ⟨.inl ⟨rfl, by decide +kernel, _, _, rfl, ok_NO.1, ok_NO.2.1, ok_NO.2.2.1,
        ok_NO.2.2.2.1, ok_NO.2.2.2.2.1, ok_NO.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, ok_Npanic.1⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, rfl⟩, rfl, rfl, ok_NP2.1, ok_NP2.2⟩),
      .inl ⟨rfl, by decide +kernel, _, _, rfl, ok_NO.1, ok_NO.2.1, ok_NO.2.2.1,
        ok_NO.2.2.2.1, ok_NO.2.2.2.2.1, ok_NO.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, ok_Npanic.1⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, rfl⟩, rfl, rfl, ok_NP2.1, ok_NP2.2⟩),
      .inr (.inl ⟨rfl, ok_Npanic.2⟩),
      .inr (.inr ⟨rfl, _, _, _, .inr ⟨by decide +kernel, rfl⟩, rfl, rfl, ok_NP4.1, ok_NP4.2⟩),
      trivial⟩
  p := .of wP ⟨⟨rfl, _, rfl, ok_PC.1, ok_PC.2⟩, trivial⟩
  c := .of wC
    ⟨.inl ⟨rfl, by decide +kernel, _, rfl, ok_CT.1, ok_CT.2, ok_C_store.1, ok_C_store.2.1,
        ok_C_store.2.2.1, ok_C_store.2.2.2.1, ok_C_store.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, ok_CX.1, ok_C_ab.1⟩),
      .inr (.inl ⟨rfl, by decide +kernel, ok_CX.2.1, ok_C_ab.2.1⟩),
      .inr (.inr ⟨rfl, by decide +kernel, ok_CX.2.2.1⟩),
      .inr (.inl ⟨rfl, by decide +kernel, ok_CX.2.2.2, ok_C_ab.2.2⟩), trivial⟩
  t := .of wT
    ⟨.inl ⟨rfl, by decide +kernel, ok_TL.1, ok_TL.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, _, rfl, ok_TG.1, ok_TG.2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, _, rfl, ok_TGc.1, ok_TGc.2.1, ok_TGc.2.2.1,
        ok_TGc.2.2.2.1, ok_TGc.2.2.2.2⟩), trivial⟩
  r := .inl rfl
  g := .of wG ⟨⟨rfl, _, _, rfl, rfl, ok_GV.1, ok_GV.2⟩, trivial⟩
  v := .of wV ⟨⟨rfl, ok_VL.1, ok_VL.2, ok_V_push⟩, trivial⟩
  l := .of wL
    ⟨.inl ⟨rfl, by decide +kernel, ok_LS.1, ok_LS.2.1, ok_LS.2.2.1, ok_LS.2.2.2.1,
        ok_LS.2.2.2.2.1, ok_LS.2.2.2.2.2.1, ok_LS.2.2.2.2.2.2⟩,
      .inr ⟨rfl, by decide +kernel, ok_LX.1, ok_LX.2⟩, trivial⟩
  a := .of wS ⟨⟨rfl, ok_SX.1, ok_SX.2⟩, trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
