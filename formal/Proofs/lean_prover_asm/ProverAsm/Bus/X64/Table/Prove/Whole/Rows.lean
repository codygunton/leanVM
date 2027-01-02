module

public import ProverAsm.Bus.X64.Table.Prove.Whole.Run
public import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Bus.X64.Table.Prove.Whole.Lib
import ProverAsm.Bus.X64.Table.Prove.Join
import ProverAsm.Bus.X64.Table.Prove.Whole.Stops
import ProverAsm.Bus.X64.Table.Prove.Whole.AtRound
import ProverAsm.Bus.X64.Table.Prove.Whole.EndRow
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# C8.09 and C8.10 from the stretches

`table_rounds`, `table_return`: the rows `TableRoundLoop` and `TableReturn`, with the loop over the tables' messages (`MessagesAll`) as a premise.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode tableJobAllocs BusCalls busStack TableCall TableRoundLoop TableReturn FromTable)

set_option Elab.async false

@[expose] public section

/-- The allocations of `expand`'s claims, its code at `kx`. -/
abbrev expandAllocs [Host] (kx : Nat) : List LibSite := allocsOf ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx 0 ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code.length

/-- **The messages, for every call** with the bus's premises. -/
def MessagesAll [Host] (S0 Sw : Nat) : Prop := ∀ (c : TCall) (k kx : Nat), Entry c → BusCalls c.rt S0 Sw c.tb c.cell c.sc.off → busStack S0 ≤ c.S → c.rt.budget = S0 → Placed tableCode k →
  Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx → Messages c k (expandAllocs kx)

end

public section
variable [Host]

/-- **A row of the function** from a stretch that starts at its entry. -/
theorem row_of {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat} {need : TableArgs → Prop} {Cut} (hm : MessagesAll S0 Sw)
    (h : ∀ (c : TCall) (k km kp : Nat) (calls : List LibSite), c.rt = rt → c.tb = tb → c.cell = cell → Entry c → need c.a → Placed tableCode k → TableLib c S0 (S0 + 16384) → Messages c k calls → Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km →
      Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Stretch k 0 (· = c.m0) fun st ↦ Cut k c.S c.σ c.T c.pool c.wp c.sc c.a c.m0 st ∨ ClaimNull calls st ∨ ClaimNull (evalsCalls km kp) st) :
    FromTable rt S0 Sw tb cell offS need Cut := by
  intro hB k hp S σ T pool wp sc a m0 hS hbud hoff hneed hC
  subst hoff
  let c : TCall := ⟨rt, S, σ, T, pool, wp, tb, cell, sc, a, m0⟩
  have he : Entry c := ⟨hC.pre, hC.tbs, hC.threads, hC.proof, hC.prods, hC.size, hC.hole⟩
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨kx, hx⟩ := at_ 0 (b := 16) (F := ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code) rfl rfl
  obtain ⟨km, hkm⟩ := at_ 3 (b := 29) (F := ProverX64V3Clmul.Field.MultilinearMleEval.code) rfl rfl
  obtain ⟨kp, hkp⟩ := at_ 3 (b := 31) (F := ProverX64V3Clmul.Field.MultilinearPackedEq.code) rfl rfl
  obtain ⟨ke, hke⟩ := at_ 3 (b := 27) (F := ProverX64V3Clmul.Field.MultilinearFillEqTable.code) rfl rfl
  obtain ⟨calls, hj, j1, j2⟩ := jobs_of hx hkm hkp hke
  have hl : Kraken.label! tableProveLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  have hw := hB.worker
  have hrun := h c k km kp _ rfl rfl rfl he hneed hp (TableLib.of_bus he hB hS hbud le_rfl (by omega)) (hm c k kx he hB hS hbud hp hx) hkm hkp m0 rfl
  rw [hl]
  refine (eventually_reaches hrun).mono fun st ⟨hst, hr⟩ ↦ ?_
  rw [← hl] at hr hst ⊢
  rcases hst with (hst | hst | hst) | hst
  · exact .inl hst
  · exact .inr ⟨calls, hj, table_stop (k := k) rfl hr (.inr (j2 _ hst))⟩
  · exact .inr ⟨calls, hj, table_stop (k := k) rfl hr (.inr (j1 _ hst))⟩
  · exact .inr ⟨calls, hj, table_stop (k := k) rfl hr (.inl hst)⟩

/-- **C8.09**, with the loop over the tables' messages as a premise. -/
theorem table_rounds {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat} (hm : MessagesAll S0 Sw) : TableRoundLoop rt S0 Sw tb cell offS := by
  refine ⟨fun r ↦ row_of hm fun c k km kp calls e1 e2 e3 he hr hp L hM _ _ ↦ ?_, row_of hm fun c k km kp calls e1 e2 e3 he _ hp L hM _ _ ↦ ?_⟩
  · subst e1 e2 e3
    have H : HomeC c := he.home (by have := L.room; omega)
    exact stretch_then (to_round he hp L hM r hr) fun st h ↦ stretch_end (h.elim (fun ⟨hpc, σ', lines, P, d, sp, bytes, pv, h⟩ ↦ .inl ⟨hpc, h.rdx, round_row he H h⟩) fun h ↦ .inr (.inl h))
  · subst e1 e2 e3
    have H : HomeC c := he.home (by have := L.room; omega)
    exact stretch_then (to_final he hp L hM) fun st h ↦ stretch_end (h.elim (fun ⟨hpc, σ', lines, P, d, sp, bytes, pv, h⟩ ↦ .inl ⟨hpc, final_row he H h⟩) fun h ↦ .inr (.inl h))

/-- **C8.10**, with the loop over the tables' messages as a premise. -/
theorem table_return {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat} (hm : MessagesAll S0 Sw) : TableReturn rt S0 Sw tb cell offS :=
  row_of hm fun c k km kp calls e1 e2 e3 he _ hp L hM hkm hkp ↦ by
    subst e1 e2 e3
    have H : HomeC c := he.home (by have := L.room; omega)
    exact stretch_then (to_end he hp L hM hkm hkp) fun st h ↦ stretch_end (h.imp_left (end_row he H))

end

#guard_axioms table_return
#guard_axioms table_rounds

end ProverAsm.Bus.X64.Table.Prove
