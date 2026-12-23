module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TailCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TailCuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `Cell`'s `put(a3, c2.word)`: the walks

One walk per cut of the copy (`Write.TailCuts`, `tailCuts a3Ix`), the own cell's state test's
(`CP`) too; the edges' checks (`decide +kernel`); the copy's cuts' shapes (`cuts_ok`) and its
walks' leaves, each of `PutKit.RunW`'s kinds over `a3`'s 8 bytes (ghost 56; the own test's
`setbe`/`setb` in DL, CL, the flag's `setae` in AL, the flag in R14) and the full word
(`walks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TA3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.Deref.Write (tailCuts tailStart tailCellP a3Ix jt σET limET)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (CutsW WalksW WalkOf CellCut σPg flagTL offTL idxTL
  Lanes valAt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)

set_option Elab.async false

@[expose] public section

/-- The entry's further register: R9 `a3`'s `u32`. -/
def regs : List (Reg64 × Sym) := [(.r9, .un .trunc .W32 (.var 56))]

/-- The copy's cuts. -/
abbrev C : CutsW := tailCuts a3Ix regs

/-- The copy's entry. -/
abbrev S : Cut2 := tailStart a3Ix regs

/-- The own cell's state test. -/
abbrev CP : Cut2 := tailCellP a3Ix

end

sym_walk wS := run code jt [C.ens.i] S.i S.S

sym_walk wN := run code jt [C.pgSlot.i, C.cell.i, 9665] C.ens.i C.ens.S

sym_walk wP := run code jt [CP.i, C.cell.i] C.pgSlot.i C.pgSlot.S

sym_walk wC := run code jt [C.stored.i, C.exit.i] C.cell.i C.cell.S

sym_walk wCP := run code jt [C.stored.i, C.exit.i] CP.i CP.S

sym_walk wT := run code jt [C.grow.i, C.linked.i] C.stored.i C.stored.S

sym_walk wG := run code jt [C.evSlot.i] C.grow.i C.grow.S

sym_walk wV := run code jt [C.linked.i] C.evSlot.i C.evSlot.S

sym_walk wL := run code jt [C.exit.i] C.linked.i C.linked.S

sym_walk wA := run code jt [C.exit.i] C.afterSpread.i C.afterSpread.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- To the page's slot. -/
def σN (S : SState) : List (Nat × Sym) := σPg (rg S .r14) (rg S .rax) (rg S .rcx)

/-- To the stored cell: its old state. -/
def σT (S : SState) : List (Nat × Sym) := [(48, rg S .r13)]

/-- To `grow`: the events' length. -/
def σG (S : SState) : List (Nat × Sym) := [(38, rg S .rbx)]

/-- To the event's slot: its address, the events' pointer. -/
def σV (S : SState) : List (Nat × Sym) := [(23, mkAdd64 (rg S .rax) (rg S .rcx)), (39, rg S .rax)]

/-- The not-own flag. -/
abbrev flagS : Sym := flagTL 56 (.reg .r14) (.reg .rax)

end

public section

theorem ok_SE : edgeOk2 (σET wS.S0) S C.ens 2 wS.S0 limET = true ∧
    (S.dirty ++ limET).all (covered (σET wS.S0) [] S C.ens) = true := by decide +kernel

theorem ok_E_vals : σET wS.S0 = [(47, PutKit.usedT (.var 56))] := by decide +kernel

theorem ok_NP2 : edgeOk2 (σN wN.S2) C.ens C.pgSlot 2 wN.S2 [] = true ∧
    C.ens.dirty.all (covered (σN wN.S2) [] C.ens C.pgSlot) = true := by decide +kernel
theorem ok_NP4 : edgeOk2 (σN wN.S4) C.ens C.pgSlot 2 wN.S4 [] = true ∧
    C.ens.dirty.all (covered (σN wN.S4) [] C.ens C.pgSlot) = true := by decide +kernel

theorem ok_NO : callOk2 [(34, rg wN.S0 .r14)] [(.rax, 22)] [] C.ens C.cell 2 wN.S0 limCall climSeg
      [] = true ∧
    writesWithin wN.S0 limCall = true ∧
    (C.ens.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wN.S0 .r14)] (exOf [(.rax, 22)] []) C.ens C.cell) = true ∧
    wN.S0.reg .rsp = some (.ptr 0 0) ∧ wN.S0.reg .rdi = some (.ptr 1 0) ∧
    wN.S0.reg .rsi = some (.var 56) := by decide +kernel

theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_N_regs : rg wN.S0 .r14 = flagS ∧ rg wN.S2 .r14 = flagS ∧ rg wN.S2 .rax = offTL 56 ∧
    rg wN.S2 .rcx = idxTL 56 ∧ rg wN.S4 .r14 = .lit 0 ∧ rg wN.S4 .rax = offTL 56 ∧
    rg wN.S4 .rcx = idxTL 56 := by decide +kernel

theorem ok_PC : edgeOk2 [(22, rg wP.S0 .rax)] C.pgSlot CP 2 wP.S0 [] = true ∧
    C.pgSlot.dirty.all (covered [(22, rg wP.S0 .rax)] [] C.pgSlot CP) = true := by
  decide +kernel

theorem ok_P_rax : rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

/-! ### From the over path's cell (`C.cell`) -/

theorem ok_CT : edgeOk2 (σT wC.S4) C.cell C.stored 2 wC.S4 [(2, 0, 32)] = true ∧
    C.D.all (covered (σT wC.S4) [] C.cell C.stored) = true := by decide +kernel
theorem ok_CX : edgeOk2 [] C.cell C.exit 2 wC.S0 limAb = true ∧
    edgeOk2 [] C.cell C.exit 2 wC.S1 limAb = true ∧
    edgeOk2 [] C.cell C.exit 2 wC.S3 limAb = true ∧
    (C.D ++ limAb).all (covered [] [] C.cell C.exit) = true ∧
    C.D.all (covered [] [] C.cell C.exit) = true := by decide +kernel
theorem ok_CS : edgeOk2 [] C.cell C.exit 2 wC.S2 [] = true := by decide +kernel

theorem ok_C_r13 : rg wC.S4 .r13 = .un (.zext .W8) .W32 (.load 2 28 1) := by decide +kernel

/-- The store's writes: the word's lanes, the state `written`; the count's bytes kept. -/
theorem ok_C_store : (∀ i < 8, findWrite 2 (0 + i) wC.S4.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S4.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S4.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S4.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (24 + i) wC.S4.mem = none) := by decide +kernel

/-- The flag `abandoned`'s store. -/
theorem ok_C_ab : (∀ i < 1, findWrite 1 (264 + i) wC.S0.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S1.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S3.mem = some (.lit 1, i)) := by decide +kernel

/-! ### From the own path's cell (`CP`) -/

theorem ok_PT : edgeOk2 (σT wCP.S0) CP C.stored 2 wCP.S0 [(2, 0, 32)] = true ∧
    C.D.all (covered (σT wCP.S0) [] CP C.stored) = true := by decide +kernel
theorem ok_PX : edgeOk2 [] CP C.exit 2 wCP.S1 limAb = true ∧
    edgeOk2 [] CP C.exit 2 wCP.S2 limAb = true ∧
    edgeOk2 [] CP C.exit 2 wCP.S4 limAb = true ∧
    (C.D ++ limAb).all (covered [] [] CP C.exit) = true ∧
    C.D.all (covered [] [] CP C.exit) = true := by decide +kernel
theorem ok_PS : edgeOk2 [] CP C.exit 2 wCP.S3 [] = true := by decide +kernel

theorem ok_P_r13 : rg wCP.S0 .r13 = .un (.zext .W8) .W32 (.load 2 28 1) := by decide +kernel

theorem ok_P_store : (∀ i < 8, findWrite 2 (0 + i) wCP.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wCP.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wCP.S0.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wCP.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (24 + i) wCP.S0.mem = none) := by decide +kernel

theorem ok_P_ab : (∀ i < 1, findWrite 1 (264 + i) wCP.S1.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCP.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCP.S4.mem = some (.lit 1, i)) := by decide +kernel

/-! ### The event, `spread` -/

theorem ok_TL : edgeOk2 [] C.stored C.linked 2 wT.S0 [] = true ∧
    C.stored.dirty.all (covered [] [] C.stored C.linked) = true := by decide +kernel
theorem ok_TG : edgeOk2 (σG wT.S1) C.stored C.grow 2 wT.S1 [] = true ∧
    C.stored.dirty.all (covered (σG wT.S1) [] C.stored C.grow) = true := by decide +kernel
theorem ok_TGc : callOk2 (σG wT.S2) [] [] C.stored C.ret 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (C.stored.dirty ++ limCall ++ climSeg).all (covered (σG wT.S2) [] C.stored C.ret) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_T_rbx : rg wT.S1 .rbx = .load 1 16 8 ∧ rg wT.S2 .rbx = .load 1 16 8 := by
  decide +kernel

theorem ok_GV : edgeOk2 (σV wG.S0) C.grow C.evSlot 2 wG.S0 [] = true ∧
    C.grow.dirty.all (covered (σV wG.S0) [] C.grow C.evSlot) = true := by decide +kernel

theorem ok_G_regs : rg wG.S0 .rax = .load 1 8 8 ∧
    rg wG.S0 .rcx = .bin .shl .W64 (.var 38) (.lit 5) := by decide +kernel

theorem ok_VL : edgeOk2 [] C.evSlot C.linked 2 wV.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (C.evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] C.evSlot C.linked) = true := by
  decide +kernel

/-- The event's push: the length plus one, the event `Put(a3, c2.word)`. -/
theorem ok_V_push : (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem =
      some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (.un .trunc .W32 (.var 56), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.var 32, i)) := by decide +kernel

theorem ok_LS : callOk2 [] [] [] C.linked C.afterSpread 2 wL.S0 limCall climSeg [] = true ∧
    writesWithin wL.S0 limCall = true ∧
    (C.linked.dirty ++ limCall ++ climSeg).all (covered [] [] C.linked C.afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some (.un .trunc .W32 (.var 56)) ∧
    wL.S0.reg .rdx = some (.ptr 0 ((C.vo : Int) + 8)) := by decide +kernel
theorem ok_LX : edgeOk2 [] C.linked C.exit 2 wL.S1 [] = true ∧
    C.linked.dirty.all (covered [] [] C.linked C.exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] C.afterSpread C.exit 2 wA.S0 [] = true ∧
    C.afterSpread.dirty.all (covered [] [] C.afterSpread C.exit) = true := by decide +kernel

/-- **The copy's cuts' shapes.** -/
theorem cuts_ok : C.Ok [] where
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
  covConf := ok_CX.2.2.2.1
  covSame := ok_CX.2.2.2.2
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
  val := by decide +kernel
  after := ⟨rfl, rfl, rfl⟩
  afterA := rfl
  exit := ⟨rfl, rfl, rfl⟩
  exitA := rfl
  cellsOk A hA := by
    rw [List.mem_singleton.1 hA]
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ok_PX.2.2.2.1, ok_PX.2.2.2.2⟩

/-- **The copy's walks**, each leaf of its kind. -/
theorem walks : WalksW C jt 56 (.reg .rdx) (.reg .rcx) (.reg .rax) Lanes.full where
  n := .of wN
    ⟨.inl ⟨rfl, by decide +kernel, _, _, _, ok_N_regs.1, .inl rfl, ok_NO.1, ok_NO.2.1,
        ok_NO.2.2.1, ok_NO.2.2.2.1, ok_NO.2.2.2.2.1, ok_NO.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, ok_NP2.1, ok_NP2.2⟩),
      .inl ⟨rfl, by decide +kernel, _, _, _, ok_N_regs.1, .inl rfl, ok_NO.1, ok_NO.2.1,
        ok_NO.2.2.1, ok_NO.2.2.2.1, ok_NO.2.2.2.2.1, ok_NO.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, ok_NP2.1, ok_NP2.2⟩),
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inr ⟨by decide +kernel, ok_N_regs.2.2.2.2.1⟩,
        ok_N_regs.2.2.2.2.2.1, ok_N_regs.2.2.2.2.2.2, ok_NP4.1, ok_NP4.2⟩), trivial⟩
  p := .of wP ⟨⟨CP, List.mem_cons_of_mem _ List.mem_cons_self, rfl, _, ok_P_rax, ok_PC.1,
    ok_PC.2⟩, trivial⟩
  c A hA := by
    rcases List.mem_cons.1 hA with rfl | hA
    · exact .of wC ⟨.inr (.inl ⟨rfl, by decide +kernel, ok_CX.1, ok_C_ab.1⟩),
        .inr (.inl ⟨rfl, by decide +kernel, ok_CX.2.1, ok_C_ab.2.1⟩),
        .inr (.inr ⟨rfl, by decide +kernel, .inl ok_CS⟩),
        .inr (.inl ⟨rfl, by decide +kernel, ok_CX.2.2.1, ok_C_ab.2.2⟩),
        .inl ⟨rfl, by decide +kernel, _, ok_C_r13, ok_CT.1, ok_CT.2, ok_C_store.1,
          ok_C_store.2.1, ok_C_store.2.2.1, ok_C_store.2.2.2.1, ok_C_store.2.2.2.2⟩, trivial⟩
    · rw [List.mem_singleton.1 hA]
      exact .of wCP ⟨.inl ⟨rfl, by decide +kernel, _, ok_P_r13, ok_PT.1, ok_PT.2, ok_P_store.1,
          ok_P_store.2.1, ok_P_store.2.2.1, ok_P_store.2.2.2.1, ok_P_store.2.2.2.2⟩,
        .inr (.inl ⟨rfl, by decide +kernel, ok_PX.1, ok_P_ab.1⟩),
        .inr (.inl ⟨rfl, by decide +kernel, ok_PX.2.1, ok_P_ab.2.1⟩),
        .inr (.inr ⟨rfl, by decide +kernel, .inl ok_PS⟩),
        .inr (.inl ⟨rfl, by decide +kernel, ok_PX.2.2.1, ok_P_ab.2.2⟩), trivial⟩
  t := .of wT
    ⟨.inl ⟨rfl, by decide +kernel, ok_TL.1, ok_TL.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, _, ok_T_rbx.1, ok_TG.1, ok_TG.2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, _, ok_T_rbx.2, ok_TGc.1, ok_TGc.2.1, ok_TGc.2.2.1,
        ok_TGc.2.2.2.1, ok_TGc.2.2.2.2⟩), trivial⟩
  r := .inl rfl
  g := .of wG ⟨⟨rfl, _, _, ok_G_regs.1, ok_G_regs.2, ok_GV.1, ok_GV.2⟩, trivial⟩
  v := .of wV ⟨⟨rfl, ok_VL.1, ok_VL.2, ok_V_push⟩, trivial⟩
  l := .of wL
    ⟨.inl ⟨rfl, by decide +kernel, ok_LS.1, ok_LS.2.1, ok_LS.2.2.1, ok_LS.2.2.2.1,
        ok_LS.2.2.2.2.1, ⟨_, .inr rfl, ok_LS.2.2.2.2.2.1⟩, ok_LS.2.2.2.2.2.2⟩,
      .inr ⟨rfl, by decide +kernel, ok_LX.1, ok_LX.2⟩, trivial⟩
  a := .of wA ⟨⟨rfl, ok_SX.1, ok_SX.2⟩, trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TA3
