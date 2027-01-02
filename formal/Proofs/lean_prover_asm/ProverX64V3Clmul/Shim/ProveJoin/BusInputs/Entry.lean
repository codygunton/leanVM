import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Call
import ProverAsm.Heavy

/-!
# `prove_balance`'s precondition holds at the call

`Joined.balance_call`: at the state to which the run comes (`Joined`), `BalanceCall` holds of the arguments `busArgs`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.Bus.Balance
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Whir (DataBufs)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option maxRecDepth 2000

/-- The frame's part of what the call writes: its stack arguments, the result and the `ProverState`. -/
abbrev fr3 : List Place := [⟨none, 0, 64⟩, ⟨none, 480, 120⟩, ⟨none, 960, 288⟩]

/-- **What the call writes.** -/
abbrev wrs (mx : MachineData) (heap : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := [(xf mx 0, 64), (xf mx 480, 120), (xf mx 960, 288)] ++ heap

theorem fr3_ok : (∀ p ∈ fr3, p.box = none ∧ 0 < p.n ∧ p.lo + p.n ≤ 2888) ∧ fr3.Pairwise Place.Sep := by
  refine ⟨by simp, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨.inr (.inl (by decide)), .inr (.inl (by decide))⟩, .inr (.inl (by decide))⟩

theorem wrs_eq (mx : MachineData) (heap : List (BitVec 64 × Nat)) : fr3.map (fun p ↦ p.reg (xf mx)) ++ (heap.map fun c ↦ (c, c.2)).map (fun c ↦ (c.1.1, c.2)) = wrs mx heap := by
  rw [List.map_map]
  exact congrArg _ ((List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id _))

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own0 : List (BitVec 64 × Nat)} {t : PsArgs} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}
  {columns layout : List (BitVec 64 × Nat)} {L : ProverAsm.Model.Layout.LayoutRs} {program bytes : BitVec 64} {st0 : MachineState} {pl po pi bP bQ bC : BitVec 64} {bo bi : Nat → BitVec 64} {sl sp q0 q1 q2 : BitVec 64} {σ1 : RtState} {own : List (BitVec 64 × Nat)} {st : MachineState}

variable (J : Joined cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own0 t q stack bufs zb columns layout L program bytes st0 pl po pi bP bQ bC bo bi sl sp q0 q1 q2 σ1 own st)
include J

namespace Joined

theorem heap_own : t.heap.blocks.Nodup ∧ ∀ c ∈ t.heap.blocks, c ∈ own :=
  ⟨(List.nodup_append.mp (List.nodup_append.mp J.from_.held.2.2.1).1).1, fun c hc ↦ (J.old (J.heap_old.1 c hc)).1⟩

/-- **The transcript, at the call.** -/
theorem transcript : PsPre σ1 (xf mx 960) t st.data.dmem := by
  obtain ⟨-, -, -, ⟨hP, hg, -⟩, -⟩ := J.from_.transcript
  have hr := (call_image J.cut).2.2.2.2.2.2.2.1
  refine ⟨ProverAsm.Transcript.X64Tier.ProverStateAt.keepF_rt hP (R := fun p ↦ st.data.dmem.get? p ≠ st0.data.dmem.get? p) (fun b hb _ ↦ J.cut.kept.own.live b (J.heap_own.2 b hb)) (fun p h ↦ not_not.mp h) fun p ⟨r, hr, hp⟩ ↦ not_not.mpr ?_, hg, hr⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 288, p = xf mx 960 + BitVec.ofNat 64 i := ⟨(p - xf mx 960).toNat, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    exact J.frame (o := 960) (n := 288) (by decide) (by decide) i hi
  · exact (J.old (J.heap_old.1 r hr)).2 p hp

/-- **A byte of the inputs** is off all that the call writes and shares. -/
theorem input {p : BitVec 64} (h : Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length) p) : (st.data.dmem.get? p).isSome ∧ ¬ σ1.own p ∧ ¬ InRegions (sc'.regions T') p ∧ ¬ scratchRet st.data (S - 2944) p ∧
    ¬ (DispatchReads pool' wp' T' cell st.data.dmem p ∨ WorkerMem σ1 wp' T' sc'.tbs st.data.dmem p) ∧ p ≠ tb + addrOf inTaskDtpoffLabel ∧ GotApart p 1 ∧ ¬ InRegions (wrs mx t.heap.blocks) p := by
  have C := J.cut
  rcases h with h | h
  · exact input_byte C J.heap_own.2 h
  · obtain ⟨-, f, g, -, w⟩ := J.code (.inr h)
    have H := C.home
    have hS := C.room
    have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
    have h : KeptAt rt S σ1 T' pool' wp' tb cell sc' (2936 + 8) own own (atEntry mx st.data) σ1 sc'.lines own st.data := C.start
    have hSr : S - 2944 + (2936 + 8) ≤ S := by omega
    have hst : scratchRet st.data (S - 2944) p → scratchRet (atEntry mx st.data) S p := fun hx ↦ stk_ret H (h.callee_ret H (by omega) hSr hx)
    rw [Cut.at_ret] at hst
    refine ⟨f.map, f.rt, f.scr, fun hx ↦ f.stack (hst hx), w, f.task, g, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · have key : ∀ {o n : Nat}, o + n ≤ 2888 → InRange (xf mx o) n p → False := fun {o n} ho hp ↦ by
        have hp' : (p - xf mx o).toNat < n := hp
        refine f.stack ?_
        have e : p = xf mx (o + (p - xf mx o).toNat) := by rw [xf_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [e]
        have h4 : (xf mx (o + (p - xf mx o).toNat)).toNat = (rspOf mx).toNat - 2936 + (o + (p - xf mx o).toNat) := H.xgf_nat (o := o + (p - xf mx o).toNat) (by omega)
        exact H.stkR.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat + 8 by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [key (o := 0) (n := 64) (by decide) hx, key (o := 480) (n := 120) (by decide) hx, key (o := 960) (n := 288) (by decide) hx]
    · exact f.blocks ⟨r, J.heap_own.2 r hr, hx⟩

/-- **A byte of the inputs** is in no object that the linked file fixes. -/
theorem input_fixed {p : BitVec 64} (h : Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length) p) : ¬ InRegions proveImageAll.fixed p := fun hf ↦ by
  have C := J.cut
  have F := C.free_fixed hf
  rcases h with (⟨i, hi, -, rfl⟩ | ⟨c, hc, -, hq⟩) | h
  · have H := C.home
    have hS := C.room
    have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
    have h4 : (xf mx i).toNat = (rspOf mx).toNat - 2936 + i := H.xgf_nat (o := i) (by omega)
    exact F.stack (H.stkR.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat + 8 by omega))
  · exact F.blocks ⟨c, hc, hq⟩
  · exact (J.code (.inr h)).2.2.2.1 hf

/-- **The constants beside what the call writes.** -/
theorem consts {Ro : List (BitVec 64 × Nat)} (hx : ∀ r ∈ Ro, r ∈ proveImageAll.fixed ∧ 0 < r.2) : RegionsRo σ1 st.data (S - 2944) (wrs mx t.heap.blocks ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) Ro ∧ RodataSafe σ1 pool' wp' T' st.data.dmem Ro ∧
    ScratchPre T' sc' (wrs mx t.heap.blocks ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ Ro) ∧ SharedApart σ1 (S - 2944) pool' wp' T' cell sc' (wrs mx t.heap.blocks ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ Ro) st.data Ro ∧
      PanicFree (S - 2944) (wrs mx t.heap.blocks ++ Ro ++ sc'.regions T') st.data ∧ RegionsApart Ro (wrs mx t.heap.blocks) := by
  have h := call_all J.cut (fr := fr3) (bs := t.heap.blocks.map fun c ↦ (c, c.2)) fr3_ok.1 fr3_ok.2 (by rw [List.map_map]; exact (List.map_id _).symm ▸ J.heap_own.1) (fun c hc ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact ⟨J.heap_own.2 b hb, (own_live J.cut.start (J.heap_own.2 b hb)).2.2.2.2.1, Nat.le_refl _⟩) hx
  simp only [wrs_eq] at h
  exact h

/-- **The three lists of the `Layout`, beside what the call writes and the tables.** -/
theorem lists : RegionsRo σ1 st.data (S - 2944) (wrs mx t.heap.blocks ++ [(bP, 2360), (bQ, 2360), (bC, 1960)]) (tableRegions balanceRodata) := by
  obtain ⟨n1, n2, n3, n4, g1, g2, g3, -, hsub⟩ := J.given.blocks
  have hl : ∀ c ∈ [(bP, n1), (bQ, n2), (bC, n3)], c ∈ layout := fun c hc ↦ hsub.subset (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)
  have ho : ∀ c ∈ [(bP, n1), (bQ, n2), (bC, n3)], c ∈ own ∧ c ∉ t.heap.blocks := fun c hc ↦ have h := J.heap_old.2.1 c (List.mem_append_right _ (hl c hc)); ⟨(J.old h.1).1, h.2⟩
  have hn : [(bP, n1), (bQ, n2), (bC, n3), (pl, n4)].Nodup := (List.nodup_append.mp J.from_.held.2.1).2.1.sublist hsub
  have hn3 : [(bP, n1), (bQ, n2), (bC, n3)].Nodup := hn.sublist (List.sublist_append_left [(bP, n1), (bQ, n2), (bC, n3)] [(pl, n4)])
  have h := call_all J.cut (fr := fr3) (bs := (t.heap.blocks.map fun c ↦ (c, c.2)) ++ [((bP, n1), 2360), ((bQ, n2), 2360), ((bC, n3), 1960)]) fr3_ok.1 fr3_ok.2 (by
      rw [List.map_append, List.map_map]
      refine List.nodup_append.mpr ⟨(List.map_id _).symm ▸ J.heap_own.1, hn3, fun a ha b hb e ↦ ?_⟩
      subst e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact (ho c hb).2 hc) (fun c hc ↦ by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact ⟨J.heap_own.2 b hb, (own_live J.cut.start (J.heap_own.2 b hb)).2.2.2.2.1, Nat.le_refl _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [⟨(ho _ (by simp)).1, show 0 < 2360 by decide, g1⟩, ⟨(ho _ (by simp)).1, show 0 < 2360 by decide, g2⟩, ⟨(ho _ (by simp)).1, show 0 < 1960 by decide, g3⟩]) balTabs_fixed
  simp only [List.map_append, ← List.append_assoc, wrs_eq] at h
  exact ro_mono h.1 (List.sublist_append_left _ _) fun _ h ↦ h

set_option maxHeartbeats 1000000 in
/-- **The entry of `prove_balance`, as its cuts use it.** -/
theorem balance_inputs : BalanceInputs rt (S - 2944) σ1 (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) st.data := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  have C := J.cut
  have H := C.home
  have hS := C.room
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have nat : ∀ o < 2888, (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := fun o ho ↦ H.xgf_nat (o := o) (by omega)
  have e1 : (rspOf st.data).toNat = (rspOf mx).toNat - 2944 := by rw [C.start.rsp]; exact H.sub (by omega)
  have back : ∀ p : BitVec 64, BitVec.ofNat 64 p.toNat = p := fun p ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨-, -, -, -, -, a6, a7, a8⟩ := J.args
  have hps : BitVec.ofNat 64 (stackArg st.data 8) = xf mx 960 := by rw [a8, back]
  have hrdi : reg st.data .rdi = xf mx 480 := J.at_.rdi
  have map : ∀ {o n : Nat}, o + n ≤ 2888 → Mapped st.data.dmem (xf mx o) n := fun {o n} ho i hi ↦ by
    rw [← xf_add]
    exact C.start.stk_map H (H.xslot_stk (o := o + i) (by omega))
  obtain ⟨i1, i2, -⟩ := call_image C
  obtain ⟨-, -, -, -, -, -, -, -, -, -, i11, -⟩ := call_image C
  obtain ⟨⟨k1, k2, k3⟩, -⟩ := J.consts balRo_fixed
  have hpre : preRs st.data (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) = wrs mx t.heap.blocks := by
    unfold preRs PsArgs.regions
    rw [hps, hrdi, J.base]
    rfl
  obtain ⟨s1, s2, s3⟩ := sides_length hW
  have hbl : balanceBlocks st.data (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) = [(bP, 2360), (bQ, 2360), (bC, 1960)] := by
    show [(reg st.data .rsi, 40 * (sidesOf W.layout).1.length), (reg st.data .rcx, 40 * (sidesOf W.layout).2.1.length), (reg st.data .r9, 40 * (sidesOf W.layout).2.2.length)] = _
    rw [J.at_.rsi, J.at_.rcx, J.at_.r9, s1, s2, s3]
  have hrc : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ balRo := List.mem_append_right _ List.mem_cons_self
  have hal : (rspOf mx).toNat % 16 = 8 := C.kept.frame.rule
  exact
    { df := C.kept.df
      align := by omega
      rt := loose_pre i1
      result := by rw [hrdi]; exact map (by decide)
      top := by omega
      args := by rw [J.base]; exact map (by decide)
      ps := by rw [hps]; exact J.transcript
      regions := by
        rw [hpre]
        refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨k1.2.sublist (List.sublist_append_left _ _), List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩⟩
        · rcases List.mem_append.mp hr with hr | hr
          · exact k1.1 r (List.mem_append_left _ hr)
          · obtain rfl := List.mem_singleton.mp hr
            exact k2 _ hrc
        · obtain rfl := List.mem_singleton.mp hr'
          have := k3 _ hrc r (List.mem_append_left _ hr)
          unfold Apart at this ⊢
          omega
      inputsAt := J.inputs_at fun _ _ ↦ rfl
      stable := fun d hd ↦ J.inputs_at hd
      bounded := honest_bounded hW
      len := witness_bytecode_length hW
      columns := by show 5 ≤ (colsL W).length; rw [colsL_length hW]; decide
      built := by show LayoutBuilt W.layout (colsL W).length; rw [colsL_length hW]; exact honest_built hW
      tables := i2
      regionsRo := by rw [hpre, hbl]; exact J.lists
      pools := i11
      spansWrap := by rw [a7, back]; exact (own_live C.start (J.new (c := (sp, 96)) (by simp)).1).2.1
      ownersWrap := by rw [a6, back]; unfold NoWrap; rw [nat _ (by decide)]; omega
      apart := fun p hp ↦ by
        obtain ⟨j1, j2, -, j4, -, -, -, j8⟩ := J.input hp
        rw [hpre]
        exact ⟨j8, j2, j4, j1⟩ }

set_option maxHeartbeats 1000000 in
/-- **The precondition of `prove_balance`.** -/
theorem balance_pre : BalancePre rt (S - 2944) σ1 T' pool' wp' cell sc' (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) st.data := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  have C := J.cut
  have I := J.balance_inputs
  have back : ∀ p : BitVec 64, BitVec.ofNat 64 p.toNat = p := fun p ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hps : BitVec.ofNat 64 (stackArg st.data 8) = xf mx 960 := by rw [J.args.2.2.2.2.2.2.2, back]
  have hrdi : reg st.data .rdi = xf mx 480 := J.at_.rdi
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, -, i9, i10, -, i12⟩ := call_image C
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := J.consts balRo_fixed
  have rc := k2 (TranscriptTier.rcAddr, TranscriptTier.rcSize) (List.mem_append_right _ List.mem_cons_self)
  have hw : ∀ r ∈ (xf mx 480, 120) :: t.regions (xf mx 960), r ∈ wrs mx t.heap.blocks := fun r hr ↦ List.mem_cons_of_mem _ hr
  have ht : ∀ r ∈ tableRegions balanceRodata, r ∈ balRo := fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hsub : ((xf mx 480, 120) :: t.regions (xf mx 960)).Sublist (wrs mx t.heap.blocks ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) := (List.sublist_cons_self _ _).trans (List.sublist_append_left _ _)
  have hargs := I.args
  have hres := I.result
  rw [J.base] at hargs
  rw [hrdi] at hres
  unfold BalancePre
  simp only [hps, hrdi, J.base]
  refine ⟨I.df, I.align, i1, C.kept.ready, hres, hargs, I.inputsAt, I.stable, I.len, witness_bytecode_zero hW, I.columns, J.transcript, ⟨i2, fun p hp ⟨r, hr, hx⟩ ↦ k6 p (let ⟨r, hr, hx⟩ := hp; ⟨r, ht r hr, hx⟩) ⟨r, hw r hr, hx⟩⟩, i3,
    (ro_mono (ts' := []) k1 hsub fun _ h ↦ absurd h List.not_mem_nil).1, scratch_mono k3 fun r hr ↦ List.mem_append_left _ (hsub.subset hr), panic_mono k5 fun r hr ↦ ?_, fun r hr ↦ ?_, k1, k2, k3, i4, k4, i5, i6, i7, i9, i10, fun p hp ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (hw r h)) fun h ↦ List.mem_append_right _ (ht r h)
      · obtain rfl := List.mem_singleton.mp hr
        exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    · exact List.mem_append_right _ hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact k2 r (ht r hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact i12 _ (List.mem_singleton.mpr rfl)
      · obtain rfl := List.mem_singleton.mp hr
        exact rc
  · obtain ⟨j1, j2, j3, j4, -, -, -, j8⟩ := J.input hp
    exact ⟨fun ⟨r, hr, hx⟩ ↦ j8 ⟨r, hw r hr, hx⟩, j2, j3, fun hx ↦ j4 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)), j1⟩

omit J in
/-- The `tls_index` of `IN_TASK` and Keccak's round constants are apart, as the linked file has them. -/
theorem task_rc (h : LinkOk proveImageAll) : Apart (addrOf inTaskTlsIndexLabel) 16 TranscriptTier.rcAddr TranscriptTier.rcSize := by
  obtain ⟨-, -, t3, -, t4⟩ := run_tables
  have := h.tlsOff _ call_tls.1 (addrOf ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes.length) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, t3, rfl⟩)))
  rw [t4] at this
  exact this

set_option maxHeartbeats 1000000 in
/-- **The call of `prove_balance`.** -/
theorem balance_call (hHole : HoleOff rt) : BalanceCall rt (S - 2944) σ1 T' pool' wp' tb cell sc' (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) st.data := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  have C := J.cut
  have back : ∀ p : BitVec 64, BitVec.ofNat 64 p.toNat = p := fun p ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hps : BitVec.ofNat 64 (stackArg st.data 8) = xf mx 960 := by rw [J.args.2.2.2.2.2.2.2, back]
  have h4 : BitVec.ofNat 64 (stackArg st.data 4) = bytes := by rw [J.args.2.2.2.1, back]
  have hrdi : reg st.data .rdi = xf mx 480 := J.at_.rdi
  obtain ⟨v1, v2, v3, -⟩ := J.consts balVts_fixed
  have mono : ∀ {vs vs' : List (Label × Label)}, (∀ v ∈ vs, v ∈ vs') → ∀ r ∈ vtableRegions (dispatchVtables vs), r ∈ vtableRegions (dispatchVtables vs') := fun h r hr ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, h v hv, rfl⟩, rfl⟩
  exact
    { pre := J.balance_pre
      inputs := J.balance_inputs
      tbs := C.kept.tbs.1
      honest := ⟨_, _, _, W, hW, rfl, busArgs_cols _ _ _ _⟩
      vtables := by
        rw [hps, hrdi, J.base]
        exact ⟨ro_mono v1 (List.sublist_append_left _ _) fun _ h ↦ h, v2, scratch_mono v3 fun r hr ↦ List.mem_append_right _ hr⟩
      threads := J.from_.threads
      proof := by
        show t.proof.length < _
        rw [J.from_.transcript.2.1]
        exact Nat.lt_of_le_of_lt (start_short J.from_.start) (by decide)
      inputsOff := fun p hp ↦ ⟨(J.input hp).2.2.2.2.1, (J.input hp).2.2.2.2.2.1⟩
      inputsGot := fun p hp ↦ (J.input hp).2.2.2.2.2.2.1
      vtablesOff := fun p ⟨r, hr, hp⟩ ↦ ⟨C.fixed_pool ⟨r, (balVts_fixed r hr).1, hp⟩, (C.free_fixed ⟨r, (balVts_fixed r hr).1, hp⟩).task⟩
      bytecode := by
        rw [h4]
        obtain ⟨-, -, -, -, -, h5, h6, -⟩ := J.from_.program
        exact ⟨h5, h6⟩
      inputsRo := fun p hp ↦ by
        have hf := J.input_fixed hp
        refine ⟨fun ⟨r, hr, hx⟩ ↦ hf ⟨r, ?_, hx⟩, fun h ↦ hf (Cut.threadRo_fixed h)⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact (List.mem_append.mp hr).elim (fun h ↦ (idx_fixed r h).1) fun h ↦ (balTabs_fixed r h).1
        · exact (balVts_fixed r (mono (fun v hv ↦ (List.mem_append.mp hv).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)) r hr)).1
      hole := fun p hp ↦ hHole _ _ C.kept.rt.1 p hp
      rcOff := task_rc C.link }

end Joined
end

#guard_axioms Joined.balance_call

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
