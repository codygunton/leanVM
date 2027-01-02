import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Image
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Places
import ProverAsm.Heavy

/-!
# What the call of the table sumcheck asks of the shared state

At a cut where `prove_execution` calls `table_sumcheck::prove`, the regions of the arguments being places of its frame and of its held blocks (`Place`): the clauses of the callee's precondition on the
runtime, the pool, the scratches, the linked file's constants and `IN_TASK` (`Cut.table_shared`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Commit.X64.Keep (eq_of_inRange_one)

/-! ## The constants are in the file -/

theorem call_tables : ∀ t ∈ tableRodata, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by decide +kernel

theorem call_vtables : ∀ v ∈ tableVtables ++ fillEqVtables, (v.1, vtableCall + 8) ∈ proveImageAll.reads ∧ (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

theorem call_tls : inTaskTlsIndexLabel ∈ proveImageAll.tls ∧ workerIdTlsIndexLabel ∈ proveImageAll.tls := by decide +kernel

abbrev callIdx [Kraken.Labels] : List (BitVec 64 × Nat) := tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]
abbrev callVts [Kraken.Labels] : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables))

/-- What the callee only reads. -/
abbrev callRo [Kraken.Labels] : List (BitVec 64 × Nat) := callIdx ++ tableRegions tableRodata ++ callVts ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

theorem callRo_fixed [Kraken.Labels] : ∀ r ∈ callRo, r ∈ proveImageAll.fixed ∧ 0 < r.2 := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        exacts [⟨tls_fixed call_tls.1, show 0 < 16 by decide⟩, ⟨tls_fixed call_tls.2, show 0 < 16 by decide⟩]
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact ⟨table_fixed (call_tables t ht).1, (call_tables t ht).2⟩
    · obtain ⟨_, h, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact ⟨read_fixed (call_vtables v hv).1, Nat.succ_pos _⟩
  · obtain rfl := List.mem_singleton.mp hr
    obtain ⟨-, -, t3, -, t4⟩ := run_tables
    have := table_fixed t3
    rw [t4] at this
    exact ⟨this, show 0 < 192 by decide⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {q : BitVec 64}

namespace Cut

/-- **No dispatch reads `IN_TASK`.** -/
theorem task_dispatch (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) : ¬ DispatchReads pool' wp' T' cell m.dmem (tb + addrOf inTaskDtpoffLabel) := by
  obtain ⟨_, _, _, _, hI⟩ := C.image
  obtain ⟨s1, s2, s3⟩ := pool_statics_mem
  have st : ∀ {l : Label × Nat} {n : Nat}, l ∈ proveImageAll.statics → n ≤ l.2 → ¬ InRange (addrOf l.1) n (tb + addrOf inTaskDtpoffLabel) := fun hl hn hx ↦ by
    obtain ⟨w, hw, hq⟩ := static_image hl hn hx
    obtain ⟨c, hc, hq'⟩ := task_cell (tb := tb)
    exact hI.held.cellsOff w (List.mem_append_right _ hw) c hc _ hq hq'
  rintro (hx | hx | hx | hx | hx)
  · obtain ⟨b, hb, hq⟩ := C.pool_heap (.inl hx)
    exact C.task_off.2.2 b hb hq
  · exact st s1 (by decide) hx
  · exact st s2 (by decide) hx
  · rw [show cell = tb + addrOf workerIdDtpoffLabel from C.kept.ready.1.2.2.2.2.1.trans (by rw [C.kept.tbs.1])] at hx
    exact hI.held.cellsApart _ proveImageAll_statics.worker _ proveImageAll_statics.inTask (by decide +kernel) _ hx (by simp [InRange])
  · exact st s3 le_rfl hx

/-- What the program only reads is none of what the pool and its threads use. -/
theorem fixed_pool (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) (h : InRegions proveImageAll.fixed q) :
    ¬ (DispatchReads pool' wp' T' cell m.dmem q ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem q) := fun hx ↦ by
  rcases C.shared hx with hp | ⟨i, hi, hp⟩ | ⟨⟨w, hw, hq⟩, -⟩
  · obtain ⟨b, hb, hq⟩ := C.pool_heap hp
    exact (C.image_off (fixed_image h)).2.2 b hb hq
  · exact C.kept.image.threads i hi q (.inr hp) h
  · obtain ⟨r, hr, hq'⟩ := h
    exact C.link.off r hr w hw q hq' hq

/-- The frame and the held blocks at a cut. -/
theorem boxes (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) : Boxes mx own := by
  have H := C.home
  have h := C.start
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have h2 := C.room
  have h4 : ∀ o < 2888, (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := fun o ho ↦ H.xgf_nat (o := o) (by omega)
  refine ⟨by rw [h4 0 (by omega)]; omega, fun b hb ↦ (own_live h hb).2.1, fun b hb o ho hx ↦ ?_, fun b hb b' hb' hne q hq hq' ↦ hne (own_eq h hb hb' hq hq')⟩
  refine H.stk_blocks (H.stkR.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat + 8 from ?_)) ⟨b, hb, hx⟩
  rw [h4 o ho]
  omega

variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m)
include C

/-- Places of the frame and of the held blocks are the body's own memory, above the callee's stack. -/
theorem places_lent {rs : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, ∃ p : Place, p.Ok own ∧ r = p.reg (xf mx)) : Lent S (S - 2944) [] own (atEntry mx m) m rs := by
  have H := C.home
  have h := C.start
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have h2 := C.room
  have B := C.boxes
  intro r hr'
  obtain ⟨p, hp, rfl⟩ := hr r hr'
  refine ⟨hp.nat B, fun q hq ↦ ?_⟩
  obtain ⟨i, hi, hi', e⟩ := p.byte hq
  obtain ⟨box, lo, n⟩ := p
  cases box with
  | none =>
    have hp : lo + n ≤ 2888 := hp.2
    have hi' : i < lo + n := hi'
    have e : q = xf mx i := e
    subst e
    have h4 : (xf mx i).toNat = (rspOf mx).toNat - 2936 + i := H.xgf_nat (o := i) (by omega)
    refine ⟨.inl ⟨H.stk.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat by omega), fun hx ↦ ?_⟩, fun hx ↦ ?_⟩
    · have : (rspOf mx).toNat - 48 ≤ (xf mx i).toNat ∧ (xf mx i).toNat < (rspOf mx).toNat := (H.pushes (by omega)).mp hx
      omega
    · have e1 : (rspOf m).toNat = (rspOf mx).toNat - 2944 := by rw [h.rsp]; exact H.sub (by omega)
      have e2 : (rspOf m - BitVec.ofNat 64 (S - 2944)).toNat = (rspOf mx).toNat - S := by rw [Fragment.sub_toNat (by omega), e1]; omega
      unfold scratchRet at hx
      have := (inRange_iff (by rw [e2]; omega)).mp hx
      rw [e2] at this
      omega
  | some b =>
    have hin : InRange b.1 b.2 q := by
      have e : q = b.1 + BitVec.ofNat 64 i := e
      have h3 : lo + n ≤ b.2 := hp.2.2
      have hi' : i < lo + n := hi'
      rw [e]
      exact inRange_lt' (by omega)
    exact ⟨.inr (.inr ⟨b, hp.2.1, hin⟩), fun hx ↦ h.own_stk H hp.2.1 hin (stk_ret H (h.callee_ret H (by omega) (by omega) hx))⟩

/-- **The clauses on the shared state**, for the arguments' regions `rs`. -/
theorem table_shared {rs : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, ∃ p : Place, p.Ok own ∧ r = p.reg (xf mx)) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    RtPre rt (S - 2944) σ' m ∧ RodataPre (S - 2944) tableRodata rs m ∧ VtablesAt m.dmem (tableVtables ++ fillEqVtables) ∧ PanicFree (S - 2944) (rs ++ sc'.regions T') m ∧
      RodataSafe σ' pool' wp' T' m.dmem (tableRegions tableRodata ++ busShared ++ callIdx ++ callVts) ∧ RegionsRo σ' m (S - 2944) (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) callRo ∧
      ScratchPre T' sc' (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ callRo) ∧ (∀ p, InRegions (sc'.regions T') p → ¬ scratchRet m (S - 2944) p) ∧
      SharedApart σ' (S - 2944) pool' wp' T' cell sc' (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ callRo) m callRo ∧ TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧
      WordAt m.dmem (sc'.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧ TranscriptTier.RcAt m.dmem := by
  have H := C.home
  have h : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + 8) own own (atEntry mx m) σ' sc'.lines own m := C.start
  have hS := C.room
  have hSr : S - 2944 + (2936 + 8) ≤ S := by omega
  rw [C.kept.tbs.1]
  obtain ⟨_, _, _, _, hI⟩ := C.image
  have hL := C.places_lent hr
  have R : RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) callRo := C.image_ro callRo_fixed
  have O : OffPool σ' T' pool' wp' cell sc' (atEntry mx m) callRo := fun q ⟨r, hr, hq⟩ ↦ C.fixed_pool ⟨r, (callRo_fixed r hr).1, hq⟩
  have G := C.fixed_got callRo_fixed
  have pos : ∀ r ∈ rs, 0 < r.2 := fun r hr' ↦ by
    obtain ⟨p, hp, rfl⟩ := hr r hr'
    have : (p.reg (xf mx)).2 = p.n := by unfold Place.reg; split <;> rfl
    rw [this]
    exact hp.1
  obtain ⟨t1, t2, t3, t4, t5⟩ := h.task_now H C.task_dispatch (by omega) hSr
  have one : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q hq ↦ eq_of_inRange_one hq
  have tw : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := by unfold NoWrap; have := (tb + addrOf inTaskDtpoffLabel).isLt; omega
  have tro : ¬ InRegions callRo (tb + addrOf inTaskDtpoffLabel) := fun ⟨r, hr, hq⟩ ↦ (C.free_fixed ⟨r, (callRo_fixed r hr).1, hq⟩).task rfl
  have mem3 : ∀ {r : BitVec 64 × Nat} {A : List (BitVec 64 × Nat)}, r ∈ rs ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ A → r = (tb + addrOf inTaskDtpoffLabel, 1) ∨ r ∈ rs ++ A := fun hr ↦ by
    simp only [List.mem_append, List.mem_singleton] at hr ⊢
    tauto
  have mt : ∀ r ∈ tableRegions tableRodata, r ∈ callRo := fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have mi : ∀ r ∈ callIdx, r ∈ callRo := fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have mv : ∀ r ∈ callVts, r ∈ callRo := fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have tls : ∀ l ∈ proveImageAll.tls, TlsIndexAt m.dmem (addrOf l) := fun l hl ↦ by
    have hf := tls_fixed hl
    exact ⟨fun i hi ↦ (C.free_fixed ⟨_, hf, inRange_lt' hi⟩).map, C.link.noWrap _ (List.mem_append_left _ hf), (LoaderAt.of_same (m' := m) hI.loader fun r hr q hq ↦ C.kept.image.same q ⟨r, hr, hq⟩).tls l hl⟩
  have RR := hL.regionsRo H h (by omega) (by omega) hSr (fun r hr h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp (pos r hr))) hp R (fun t ht ↦ (G t ht).2) (fun t ht ↦ (G t ht).1) fun r hr h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp (pos r hr))
  obtain ⟨⟨ra, rp⟩, rt1, rx⟩ := RR
  refine ⟨h.rtPre H (by omega) hSr, ⟨(R.sub mt).tablesAt H h (by omega) hSr (C.tables_at call_tables), fun q ⟨r, hr, hq⟩ hx ↦ hL.ro H h R hx ⟨r, mt r hr, hq⟩⟩, fun v hv ↦ ?_, ?_, ?_, ?_, ?_, fun p hp ↦ h.scr_stack H (by omega) hSr hp, ?_, tls _ call_tls.1, tls _ call_tls.2,
    C.kept.inTask, (C.file.table _ run_tables.2.2.1).1⟩
  · obtain ⟨v1, v2⟩ := call_vtables v hv
    have w1 := C.file.slot (v.1, vtableCall, v.2) v2
    have w2 := C.link.noWrap (addrOf v.1, vtableCall + 8) (List.mem_append_left _ (read_fixed v1))
    exact ⟨w1, w2⟩
  · have := hL.panicFree H h (ts := []) (by omega) (by omega) hSr (C.static_wrap pool_statics_mem.2.2 le_rfl) fun q ⟨r, hr, _⟩ ↦ absurd hr List.not_mem_nil
    rwa [List.append_nil] at this
  · have S1 := R.rodataSafe H h
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact S1 r (mt r hr)
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact h.panicSafe H _ (List.mem_singleton.mpr rfl)
          · exact S1 r (List.mem_append_right _ hr)
      · exact S1 r (mi r hr)
    · exact S1 r (mv r hr)
  · refine ⟨⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨rp, List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩⟩, rt1, fun t ht r hr ↦ ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ra r hr
      · obtain rfl := List.mem_singleton.mp hr
        refine ⟨offStack_of H h (by omega) hSr tw (fun q hq ↦ one q hq ▸ t3) fun h0 ↦ absurd h0 Nat.one_ne_zero, fun i hi hx ↦ t2 (by rwa [show off (tb + addrOf inTaskDtpoffLabel) i = tb + addrOf inTaskDtpoffLabel from one _ (inRange_lt' hi)] at hx), ?_⟩
        obtain ⟨c, hc, hq⟩ := task_cell (tb := tb)
        exact gotApart_byte (hI.held.cellsGot c hc) hq
    · obtain rfl := List.mem_singleton.mp hr'
      refine Fragment.apart_of_disjoint (pos r hr) Nat.one_pos (hL r hr).1 tw fun q hq hq' ↦ ?_
      exact (hL.now H h (by omega) ⟨r, hr, hq⟩).2.2.2.2.1 (one q hq')
    · rcases List.mem_append.mp hr with hr | hr
      · exact rx t ht r hr
      · obtain rfl := List.mem_singleton.mp hr
        exact Fragment.apart_of_disjoint (G t ht).1 Nat.one_pos (rt1 t ht).1.1 tw fun q hq hq' ↦ tro (one q hq' ▸ ⟨t, ht, hq⟩)
  · have S2 : ScratchPre T' sc' (rs ++ callRo) := hL.scratchPre H h (by omega) R
    intro q hq ⟨r, hr, hin⟩
    rcases mem3 hr with rfl | hr
    · exact t4 (one q hin ▸ hq)
    · exact S2 q hq ⟨r, hr, hin⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ : SharedApart σ' (S - 2944) pool' wp' T' cell sc' (rs ++ callRo) m callRo := hL.sharedApart H h (by omega) (by omega) hSr O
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

end Cut
end

#guard_axioms Cut.table_shared

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
