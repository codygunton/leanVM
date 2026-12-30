module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Front

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: from 6768 to their end

`cells_ok`: from the placed write's entry (6768, `BaseDone`, `place = some cc`), the cells'
walk (`RowKit`'s frame at the entry, `PC` with `cc` and the base) reaches its end (`Goal`): 7823
with `AtCells`, the error exit 10562 past `MAX_CELLS`, or a stop entry. The walks chain from the
entry through the loop (`loop_run` with one, two and three cells collected) to the prior words'
block (`c2_run`, `mret2_run`), `n` the count of cells (`placedCells cc`, two or three).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

/-- The prior words' size test: never past (`cap_cond`). -/
theorem capc_false {env : Env} :
    ((SBool.cmp .eq .W8 (.bin .or .W8 (.lit 9223372036854775552)
      (.bin .merge .W8 (.reg .rax) (.lit 0))) (.lit 0)).not).eval env = false := by
  simp only [eval_notB, cap_cond, Bool.not_true]

/-- **From 7535 with `n` cells** to the end: the prior words' size, `malloc(16 n)`, its block. -/
theorem c2_end (K : KOk ρ k q) {n : Nat} (hn : placedCells q.cc = n) {g : Nat → BitVec 64}
    {st : MachineState} (hA : q.r.At k (c2 n) (QC q) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  have h23 := placedCells_le q.cc
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
  · exact c2_run K hn.symm wC2 (fun _ ↦ capc_false) chk_c2
      (fun _ _ hR ↦ mret2_run K hn.symm wR2 chk_r2 hR) hA
  · exact c2_run K hn.symm wC3 (fun _ ↦ capc_false) chk_c3
      (fun _ _ hR ↦ mret2_run K hn.symm wR3 chk_r3 hR) hA

/-- **From the loop with three cells collected.** -/
theorem l3_run (K : KOk ρ k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k (loopCut 3) (QL q 3) g st) : Eventually ρ.tr (Goal ρ k q) st :=
  loop_run K (j := 3) wL3 chk_l3e (fun _ ↦ chk_l3c)
    (fun h ↦ absurd h (by have := placedCells_le q.cc; omega))
    (fun h _ _ hC ↦ c2_end K h hC)
    (fun h ↦ absurd h (by have := placedCells_le q.cc; omega)) hA

/-- **From the loop with two cells collected.** -/
theorem l2_run (K : KOk ρ k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k (loopCut 2) (QL q 2) g st) : Eventually ρ.tr (Goal ρ k q) st :=
  loop_run K (j := 2) wL2 chk_l2e (fun _ ↦ chk_l2c) (fun _ ↦ chk_l2n)
    (fun h _ _ hC ↦ c2_end K h hC) (fun _ _ _ hN ↦ l3_run K hN) hA

/-- **From the loop with one cell collected.** -/
theorem l1_run (K : KOk ρ k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k (loopCut 1) (QL q 1) g st) : Eventually ρ.tr (Goal ρ k q) st :=
  loop_run K (j := 1) wL1 chk_l1e
    (fun h ↦ absurd h (by have := placedCells_le q.cc; omega)) (fun _ ↦ chk_l1n)
    (fun h ↦ absurd h (by have := placedCells_le q.cc; omega)) (fun _ _ _ hN ↦ l2_run K hN) hA

/-- **The placed write's cells** (6768 to their end). -/
theorem cells_ok {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr}
    {ks : Array KeccakState} (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState}
    {w : List Nat × UInt64} {s : SegMem GPow} {base : Nat} {m : MachineData} {cc : Fin 8}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (hcc : flags.place = some cc)
    (B : BaseDone c la hk ks lanes out w s base m) (hrm : SegWalk.Room ρ s 1 1) :
    ∃ q : PC, q.r.c = c ∧ q.r.s = s ∧ q.la = la ∧ q.hk = hk ∧ q.ks = ks ∧ q.lanes = lanes ∧
      q.cc = cc ∧ q.base = base ∧ q.w = w ∧
      Eventually ρ.tr (Goal ρ k q) ⟨m, Host.addrOf (k + 6768)⟩ := by
  have HO := P.toOpPre
  obtain ⟨σ1, h1, tb1, hk', M0⟩ := PAt.ofMidL P B.toMidL
  let r : RC := ⟨c, fw c, s, m, σ1, h1, tb1⟩
  have kw : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 →
      (∀ w ∈ fwOffs, o + n ≤ w.1 ∨ w.1 + w.2 ≤ o) →
      WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v → WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun hn ho hfw hw ↦ ErrKit.kept_word HO M0.toOpEnd hn ho hfw hw
  have L : r.Loc :=
    { mid := M0.toOpEnd
      rows := M0.rows
      on := M0.on
      fr := M0.frame
      lk := M0.lookups
      off := M0.rowsOff
      own := M0.own
      ownPaged := M0.ownPaged
      align := M0.align
      segW := M0.segW
      pendW := kw (o := 176) (by decide) (by decide) (by decide) P.frameW.pendW
      fixW := kw (o := 488) (by decide) (by decide) (by decide) P.frameW.fixW
      pcW := kw (o := 12) (by decide) (by decide) (by decide) HO.opLocals.pc32 }
  let q : PC := ⟨r, la, hk, ks, lanes, cc, base, w⟩
  have K : KOk ρ k q :=
    { op := HO
      readsOff := P.readsOff
      callees := Cl
      placed := hp
      under := M0.under hp P.readsOff hrm
      loc := L
      baseLt := B.baseLt
      lanesW := B.lanesW
      w1320 := by
        have := B.flagsW.w1320
        rwa [placed_byte P.op hcc] at this
      room := ⟨B.fit, B.nbump⟩
      rowW := B.rowW }
  have S0 : q.St [] m := ⟨σ1, h1, tb1, hk', M0, fun p hp' ↦ .inl (.inl (.inl hp')),
    fun _ hb ↦ absurd hb List.not_mem_nil⟩
  have hbit : (opWord c 4 4 / 2 ^ 16) % 2 = 1 := by
    rw [place_bitK P.op, hcc]; rfl
  have hA := entry_at K B.flagsW.w1080 hbit B.rcx
    (kw (o := 1808) (by decide) (by decide) (by decide) P.frameW.capW) S0
  refine ⟨q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact e_run K (fun _ _ h ↦ n1_run K (fun _ _ h ↦ m1_run K
    (fun _ _ h ↦ p1_run K (fun _ _ h ↦ l1_run K h) h) h) h) hA

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
