import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenStates
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecHost
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Opening
import ProverAsm.Heavy

/-!
# The premises of the rows of the opening, at states with two threads

The rows C10.01 and C10.02 and the row of `pcs::open` to its return start at the entry of `pcs::open`; C10.03, C10.04 and C10.12 at the entry of `open_batch_mixed_whir_stacked`. Here all premises of each row hold together, on
`ColdLib.host2` with the one model library `States.holeLib`, at the states of `OpenStates.lean`:

- **`c10_02_two`**: the premises of C10.02 (`PcsPremises`); **`c10_01_two`**: with them the claims are those that `finish_claims` makes, and there are 145;
- **`c10_12_pcs_two`**: the premises of `Rows.PcsReturn`;
- **`open_rows_two`**: the premises of C10.03, C10.04 and C10.12 (`OpenPremises`), C10.04's on the queries among them.

**What the host is**: a model for two threads where the one C library is code. The second thread is in the runtime's state and the pool is ready (`T = 2`); the library's own `pthread_create` refuses. The contracts of one thread and the
library of the threads' model are not joined here. Nothing uses where the library's code is.

**What it does not show**: that a run comes to these states, and that the claims are true of the stack.
-/

namespace ProverAsm.Witness.TwoState.OpenTwo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open LeanVM.Protocol.Verifier (maxStackedClaims)
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (pE wE End)
open ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.States
open ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Witness.RecTwo (OpeningCuts cuts_two offR)
open ProverAsm.Contract.Bus.Rows (BusCalls)

/-! ## The premises, in the words of the texts -/

/-- **The premises of a row at the entry of `pcs::open`** (`FromPcs`). -/
structure PcsPremises [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : PcsOpenArgs) (m0 : MachineData) : Prop where
  cuts : Nonempty (OpeningCuts rt S0 Sw tb cell sc.off)
  stack : pcsNeed S0 ≤ S
  budget : rt.budget = S0
  thread : sc.tbs 0 = tb
  few : a.rest.length + 1 < maxStackedClaims
  low : ∀ q : BitVec 64, q.toNat < 8 → (m0.dmem.get? q).isNone
  point : 0 < a.point.length
  entry : PcsEntry rt S σ T pool wp tb cell sc a m0

/-- **The premises of a row at the entry of the opening** (`FromOpen`), with that of C10.04 on the levels. -/
structure OpenPremises [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : OpenArgs) (m0 : MachineData) : Prop where
  cuts : Nonempty (OpeningCuts rt S0 Sw tb cell sc.off)
  stack : openNeed S0 ≤ S
  budget : rt.budget = S0
  thread : sc.tbs 0 = tb
  few : a.rest.length < maxStackedClaims
  queries : ∀ level ∈ a.levels, 0 < level.queries
  entry : OpenPre rt S σ T pool wp tb cell sc a m0

/-- **The premises of `Rows.PcsReturn`**, in its order. -/
structure ReturnPremises [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m0 : MachineData) : Prop where
  calls : BusCalls rt S0 Sw tb cell off
  hole : HoleOff rt
  placed : ∃ k, Placed ProverX64V3Clmul.Whir.PcsOpen.code k
  stack : pcsNeed S0 ≤ S
  budget : rt.budget = S0
  thread : sc.tbs 0 = tb
  off : sc.off = off
  few : a.rest.length < maxStackedClaims
  entry : PcsEntry rt S σ T pool wp tb cell sc a m0

/-! ## The library that owns the hole -/

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {es : List Commit.Ent} {rt : Runtime} {L : List (BitVec 64 × Nat)} {σ : RtState} {d : DataMem}

/-- **The same state for a runtime that also owns bytes that are not mapped.** -/
theorem _root_.ProverAsm.Witness.TwoState.Near.addOwn {U : BitVec 64 → Prop} (hN : Near G C es rt L σ d) (hU : ∀ q, U q → Far q) : Near G C es (rt.unmapped U) L (σ.addOwn U) d :=
  { hN with
    own := fun q hq ↦ hq.elim (hN.own q) fun h ↦ .inr (hU q h)
    threads := hN.threads
    live := hN.live
    rt := rtAt_unmapped hN.rt fun q hq ↦ Option.isNone_iff_eq_none.mp ((hU q hq).elim (hN.low q) (hN.top q)) }

end

/-! ## The host -/

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The memory of the small opening on the host**, with the library that owns the hole. -/
theorem mem_two [End] : ∃ σ d, Mem slotOf (startOf cellsAt) holeLib σ d := by
  have h := mem_exists (G := slotOf) (C := startOf cellsAt) (rt := wrt libBudget) hostFacts2 fun _ _ _ h _ ↦ ⟨_, h⟩
  exact ⟨_, _, h.near.addOwn fun q hq ↦ .inr (Nat.le_trans (by decide) hq.1), h.heap⟩

/-- **`PcsEntry` and `OpenPre` on the host**, in the same memory. -/
theorem entries_two : ∃ (σ : RtState) (d : DataMem), (∀ q : BitVec 64, q.toNat < 8 → (d.get? q).isNone) ∧
    PcsEntry holeLib 0xF0000 σ 2 pE wE tbP (tbP + addrOf workerIdDtpoffLabel) (scW (startOf cellsAt)) pa (mP d) ∧
    OpenPre holeLib 0xF0000 σ 2 pE wE tbP (tbP + addrOf workerIdDtpoffLabel) (scW (startOf cellsAt)) oa (mO d) := by
  obtain ⟨_⟩ := end_exists
  obtain ⟨σ, d, hM⟩ := mem_two
  have h1 := pcs_entry_two hostFacts2 ColdFill.threads2 hM (Nat.le_refl _)
  have h2 := open_pre_two hostFacts2 ColdFill.threads2 hM (Nat.le_refl _)
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq, ← tb_eq] at h1 h2
  exact ⟨σ, d, hM.near.low, h1, h2⟩

/-! ## The rows -/

theorem pcs_rows_two : ∃ (sc : Scratches) (S : Nat) (σ : RtState) (pool wp : BitVec 64) (m0 : MachineData),
    PcsPremises holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) sc S σ 2 pool wp pa m0 := by
  obtain ⟨σ, d, hl, h, -⟩ := entries_two
  exact ⟨scW (startOf cellsAt), 0xF0000, σ, pE, wE, mP d, cuts_two, by decide +kernel, rfl, tb_eq.symm,
    by rw [show pa.rest.length = 145 from rest_len]; decide, hl, by decide, h⟩

/-- **C10.02**: all premises hold together, with two threads. -/
theorem c10_02_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : PcsOpenArgs) (m0 : MachineData),
    2 ≤ T ∧ PcsPremises rt S0 Sw tb cell sc S σ T pool wp a m0 := by
  obtain ⟨sc, S, σ, pool, wp, m0, h⟩ := pcs_rows_two
  exact ⟨_, _, _, _, _, sc, S, σ, 2, pool, wp, pa, m0, Nat.le_refl 2, h⟩

/-- **C10.01**: so, and the claims are those of `finish_claims`. They are 145. -/
theorem c10_01_two : ∃ (ty : ProverAsm.Model.Orch.Types) (l : ProverAsm.Model.Orch.Layout ty) (bus : List ProverAsm.Model.Orch.ColumnClaim) (tables : List ProverAsm.Model.Orch.TableClaims)
    (rPi : LeanVM.Parameters.E) (pi : LeanVM.Parameters.E × LeanVM.Parameters.E)
    (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : PcsOpenArgs) (m0 : MachineData),
    2 ≤ T ∧ a.rest.map (pointOf a.μ) = (ProverAsm.Model.Orch.finishClaims l bus tables rPi pi).map (fun c ↦ (⟨c.offset, c.lowPoint, c.value⟩ : StackPoint)) ∧ a.rest.length = 145 ∧
      PcsPremises rt S0 Sw tb cell sc S σ T pool wp a m0 := by
  obtain ⟨sc, S, σ, pool, wp, m0, h⟩ := pcs_rows_two
  exact ⟨typesW, layoutRsW, busW, tablesW, rPiW, piW, _, _, _, _, _, sc, S, σ, 2, pool, wp, pa, m0, Nat.le_refl 2, claims_finish, rest_len, h⟩

/-- **`pcs::open` to its return**: all premises of `Rows.PcsReturn` hold together, with two threads. -/
theorem c10_12_pcs_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m0 : MachineData),
    2 ≤ T ∧ ReturnPremises rt S0 Sw tb cell off S σ T pool wp sc a m0 := by
  obtain ⟨sc, S, σ, pool, wp, m0, h⟩ := pcs_rows_two
  obtain ⟨c⟩ := h.cuts
  exact ⟨holeLib, holeLib.budget, workerStack, tbP, tbP + addrOf workerIdDtpoffLabel, sc.off, S, σ, 2, pool, wp, sc, pa, m0, Nat.le_refl 2, {
    calls := busCalls_two _
    hole := holeOff_lib
    placed := ⟨_, c.pcsPlaced⟩
    stack := h.stack
    budget := h.budget
    thread := h.thread
    off := rfl
    few := by
      have := h.few
      omega
    entry := h.entry }⟩

/-- **C10.03, C10.04 and C10.12**: all premises hold together, with two threads and three levels. -/
theorem open_rows_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : OpenArgs) (m0 : MachineData),
    2 ≤ T ∧ a.levels.length = 3 ∧ OpenPremises rt S0 Sw tb cell sc S σ T pool wp a m0 := by
  obtain ⟨σ, d, -, -, h⟩ := entries_two
  exact ⟨holeLib, holeLib.budget, workerStack, tbP, tbP + addrOf workerIdDtpoffLabel, scW (startOf cellsAt), 0xF0000, σ, 2, pE, wE, oa, mO d, Nat.le_refl 2, by decide, cuts_two,
    by decide +kernel, rfl, tb_eq.symm, by rw [show oa.rest.length = 146 from all_len]; decide, by decide, h⟩

#guard_axioms c10_01_two
#guard_axioms c10_02_two
#guard_axioms c10_12_pcs_two
#guard_axioms open_rows_two

end ProverAsm.Witness.TwoState.OpenTwo
