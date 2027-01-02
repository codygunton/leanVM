import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Shared
import ProverAsm.Contract.Prove.StartStaticsAt
import ProverAsm.Contract.Bus.Rows.Balance
import ProverAsm.Heavy

/-!
# What the call of `prove_balance` asks of the shared state

At the cut where `prove_execution` calls `prove_balance`, the regions that the call writes being places of the frame and of the held blocks: the clauses of `BalancePre` and of `BalanceCall` on the runtime, the pool, the scratches, the linked file's constants and `IN_TASK`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Contract.Bus (jumpTableRegion pushTermsJT pushTermsArms accumulateFormJT accumulateFormArms)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Commit.X64.Keep (eq_of_inRange_one)

theorem bal_tables : ∀ t ∈ balanceRodata, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by decide +kernel
theorem bal_jumps : (pushTermsJT, pushTermsArms) ∈ proveImageAll.jumps ∧ (accumulateFormJT, accumulateFormArms) ∈ proveImageAll.jumps := by decide +kernel
theorem bal_vtables : ∀ v ∈ balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables, (v.1, vtableCall + 8) ∈ proveImageAll.reads ∧ (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

theorem proveGroups_pools : (stackPools, []) ∈ proveImageAll.groups := layout_sub_proveAll.groups List.mem_cons_self

abbrev balVts [Kraken.Labels] : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables))

/-- What the callee only reads, as its precondition lists it. -/
abbrev balRo [Kraken.Labels] : List (BitVec 64 × Nat) := callIdx ++ tableRegions balanceRodata ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize), jumpTableRegion pushTermsJT pushTermsArms, jumpTableRegion accumulateFormJT accumulateFormArms]

theorem rc_fixed [Kraken.Labels] : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ proveImageAll.fixed := by
  obtain ⟨-, -, t3, -, t4⟩ := run_tables
  have := table_fixed t3
  rwa [t4] at this

theorem idx_fixed [Kraken.Labels] : ∀ r ∈ callIdx, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ callRo_fixed r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))

theorem balTabs_fixed [Kraken.Labels] : ∀ r ∈ tableRegions balanceRodata, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact ⟨table_fixed (bal_tables t ht).1, (bal_tables t ht).2⟩

theorem balVts_fixed [Kraken.Labels] : ∀ r ∈ balVts, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ by
  obtain ⟨_, h, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  exact ⟨read_fixed (bal_vtables v hv).1, Nat.succ_pos _⟩

theorem balRo_fixed [Kraken.Labels] : ∀ r ∈ balRo, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · exact (List.mem_append.mp hr).elim (idx_fixed r) (balTabs_fixed r)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨rc_fixed, show 0 < 192 by decide⟩
    · exact ⟨jump_fixed bal_jumps.1, show 0 < 28 by decide⟩
    · exact ⟨jump_fixed bal_jumps.2, show 0 < 28 by decide⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {m : MachineData}

variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m)
include C

set_option maxHeartbeats 1000000 in
/-- **Constants of the linked file beside the regions that the call writes**: for any list `Ro` of them. -/
theorem call_consts {rs : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, ∃ p : Place, p.Ok own ∧ r = p.reg (xf mx)) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) {Ro : List (BitVec 64 × Nat)} (hf : ∀ r ∈ Ro, r ∈ proveImageAll.fixed ∧ 0 < r.2) :
    RegionsRo σ' m (S - 2944) (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) Ro ∧ RodataSafe σ' pool' wp' T' m.dmem Ro ∧ ScratchPre T' sc' (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ Ro) ∧
      SharedApart σ' (S - 2944) pool' wp' T' cell sc' (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ Ro) m Ro ∧ PanicFree (S - 2944) (rs ++ Ro ++ sc'.regions T') m ∧ RegionsApart Ro rs := by
  have H := C.home
  have h : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + 8) own own (atEntry mx m) σ' sc'.lines own m := C.start
  have hS := C.room
  have hSr : S - 2944 + (2936 + 8) ≤ S := by omega
  rw [C.kept.tbs.1]
  obtain ⟨_, _, _, _, hI⟩ := C.image
  have hL := C.places_lent hr
  have R : RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) Ro := C.image_ro hf
  have O : OffPool σ' T' pool' wp' cell sc' (atEntry mx m) Ro := fun q ⟨r, hr, hq⟩ ↦ C.fixed_pool ⟨r, (hf r hr).1, hq⟩
  have G := C.fixed_got hf
  have pos : ∀ r ∈ rs, 0 < r.2 := fun r hr' ↦ by
    obtain ⟨p, hp, rfl⟩ := hr r hr'
    have : (p.reg (xf mx)).2 = p.n := by unfold Place.reg; split <;> rfl
    rw [this]
    exact hp.1
  obtain ⟨t1, t2, t3, t4, t5⟩ := h.task_now H C.task_dispatch (by omega) hSr
  have one : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q hq ↦ eq_of_inRange_one hq
  have tw : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := by unfold NoWrap; have := (tb + addrOf inTaskDtpoffLabel).isLt; omega
  have tro : ¬ InRegions Ro (tb + addrOf inTaskDtpoffLabel) := fun ⟨r, hr, hq⟩ ↦ (C.free_fixed ⟨r, (hf r hr).1, hq⟩).task rfl
  have mem3 : ∀ {r : BitVec 64 × Nat} {A : List (BitVec 64 × Nat)}, r ∈ rs ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ A → r = (tb + addrOf inTaskDtpoffLabel, 1) ∨ r ∈ rs ++ A := fun hr ↦ by
    simp only [List.mem_append, List.mem_singleton] at hr ⊢
    tauto
  have RR := hL.regionsRo H h (by omega) (by omega) hSr (fun r hr h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp (pos r hr))) hp R (fun t ht ↦ (G t ht).2) (fun t ht ↦ (G t ht).1) fun r hr h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp (pos r hr))
  obtain ⟨⟨ra, rp⟩, rt1, rx⟩ := RR
  refine ⟨⟨⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨rp, List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩⟩, rt1, fun t ht r hr ↦ ?_⟩, fun r hr ↦ R.rodataSafe H h r hr, ?_, ?_,
    hL.panicFree H h (by omega) (by omega) hSr (C.static_wrap Cut.pool_statics_mem.2.2 le_rfl) O, fun q hq hx ↦ hL.ro H h R hx hq⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact ra r hr
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨offStack_of H h (by omega) hSr tw (fun q hq ↦ one q hq ▸ t3) fun h0 ↦ absurd h0 Nat.one_ne_zero, fun i hi hx ↦ t2 (by rwa [show off (tb + addrOf inTaskDtpoffLabel) i = tb + addrOf inTaskDtpoffLabel from one _ (inRange_lt' hi)] at hx), ?_⟩
      obtain ⟨c, hc, hq⟩ := Cut.task_cell (tb := tb)
      exact gotApart_byte (hI.held.cellsGot c hc) hq
  · obtain rfl := List.mem_singleton.mp hr'
    refine Fragment.apart_of_disjoint (pos r hr) Nat.one_pos (hL r hr).1 tw fun q hq hq' ↦ ?_
    exact (hL.now H h (by omega) ⟨r, hr, hq⟩).2.2.2.2.1 (one q hq')
  · rcases List.mem_append.mp hr with hr | hr
    · exact rx t ht r hr
    · obtain rfl := List.mem_singleton.mp hr
      exact Fragment.apart_of_disjoint (G t ht).1 Nat.one_pos (rt1 t ht).1.1 tw fun q hq hq' ↦ tro (one q hq' ▸ ⟨t, ht, hq⟩)
  · have S2 : ScratchPre T' sc' (rs ++ Ro) := hL.scratchPre H h (by omega) R
    intro q hq ⟨r, hr, hin⟩
    rcases mem3 hr with rfl | hr
    · exact t4 (one q hin ▸ hq)
    · exact S2 q hq ⟨r, hr, hin⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ : SharedApart σ' (S - 2944) pool' wp' T' cell sc' (rs ++ Ro) m Ro := hL.sharedApart H h (by omega) (by omega) hSr O
    refine ⟨a1, a2, a3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, a6⟩
    · obtain ⟨b1, b2, b3, b4⟩ := a4 q hq
      refine ⟨b1, b2, b3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact b4 ⟨r, List.mem_append_left _ hr, hin⟩
      · rcases mem3 hr with rfl | hr
        · exact t5 (one q hin ▸ hq)
        · exact b4 ⟨r, List.mem_append_right _ hr, hin⟩
    · obtain ⟨b1, b2, b3, b4, b5⟩ := a5 h2 q hq
      refine ⟨b1, b2, b3, b4, fun r hr hin ↦ ?_⟩
      rcases mem3 hr with rfl | hr
      · exact ((C.free_fixed (threadRo_fixed hq)).task (one q hin)).elim
      · exact b5 r hr hin

set_option maxHeartbeats 1000000 in
/-- **The constants' values**, and the clauses with no region in them. -/
theorem call_image : RtPre rt (S - 2944) σ' m ∧ TablesAt m (S - 2944) balanceRodata ∧ VtablesAt m.dmem (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables) ∧
    (∀ p, InRegions (sc'.regions T') p → ¬ scratchRet m (S - 2944) p) ∧ TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧
    WordAt m.dmem (sc'.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧ TranscriptTier.RcAt m.dmem ∧ JumpTab m.dmem pushTermsJT pushTermsArms.length (fun i ↦ pushTermsArms.getD i "") ∧ JumpTab m.dmem accumulateFormJT accumulateFormArms.length (fun i ↦ accumulateFormArms.getD i "") ∧
    (balancePools.Pairwise fun s t ↦ Apart (addrOf s.1) s.2.length (addrOf t.1) t.2.length) ∧ RodataSafe σ' pool' wp' T' m.dmem [(TranscriptTier.panicCountAddr, 8)] := by
  have H := C.home
  have h : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + 8) own own (atEntry mx m) σ' sc'.lines own m := C.start
  have hS := C.room
  have hSr : S - 2944 + (2936 + 8) ≤ S := by omega
  rw [C.kept.tbs.1]
  obtain ⟨_, _, _, _, hI⟩ := C.image
  have R : RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) (tableRegions balanceRodata) := C.image_ro balTabs_fixed
  have tls : ∀ l ∈ proveImageAll.tls, TlsIndexAt m.dmem (addrOf l) := fun l hl ↦ by
    have hf := tls_fixed hl
    exact ⟨fun i hi ↦ (C.free_fixed ⟨_, hf, inRange_lt' hi⟩).map, C.link.noWrap _ (List.mem_append_left _ hf), (LoaderAt.of_same (m' := m) hI.loader fun r hr q hq ↦ C.kept.image.same q ⟨r, hr, hq⟩).tls l hl⟩
  refine ⟨h.rtPre H (by omega) hSr, R.tablesAt H h (by omega) hSr (C.tables_at bal_tables), fun v hv ↦ ?_, fun p hp ↦ h.scr_stack H (by omega) hSr hp, tls _ call_tls.1, tls _ call_tls.2, C.kept.inTask, (C.file.table _ run_tables.2.2.1).1,
    jumpTab_of C.file bal_jumps.1 le_rfl fun i hi ↦ ?_, jumpTab_of C.file bal_jumps.2 le_rfl fun i hi ↦ ?_, ?_, fun r hr ↦ h.panicSafe H r hr⟩
  · obtain ⟨v1, v2⟩ := bal_vtables v hv
    exact ⟨C.file.slot (v.1, vtableCall, v.2) v2, C.link.noWrap (addrOf v.1, vtableCall + 8) (List.mem_append_left _ (read_fixed v1))⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hg : (stackPools, []) ∈ proveImageAll.groups := proveGroups_pools
    have hw := (C.link.groups _ hg).pairwise (List.Sublist.refl _) (List.Sublist.refl _) (by decide +kernel)
    rw [List.map_nil, List.append_nil, tableRegions, List.pairwise_map] at hw
    have e : stackPools = balancePools := by decide +kernel
    rw [e] at hw
    exact hw

end

#guard_axioms call_consts
#guard_axioms call_image

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
