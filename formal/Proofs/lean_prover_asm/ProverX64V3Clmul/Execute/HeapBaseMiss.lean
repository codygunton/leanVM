module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.HeapBaseProbe
public import ProverX64V3Clmul.Hints.Find.Call
public import ProverX64V3Clmul.Hints.IndexNew

/-!
# `heap_base::<Mem>`'s run (x86-64): the call of `GPow::log_miss`

A miss in the index (83, `Miss`) calls `GPow::log_miss(&mem.gpow, x, MAX_CELLS)` with RSP 48 below
the entry's. Its precondition comes from `HeapCore` (`miss_pre`): the frame's writes are inside the
budget's window, which every region the call reads is apart from, so they read as at the entry.
At the return (92) `Some k` writes `Ok k`, `None` writes `NotAGPower`, and the run's effect from
the entry is `GPow::log_miss`'s with the frame and the result's 48 bytes added (`miss_step`).
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_writes Frame.of_post Frame.trans Frame.mono
  scratchRet_iff scratch_iff isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.Grow (load_word)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-! ## Ranges -/

public section

theorem sub_toNat' (b p : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A byte of a range apart from a stack window is not in it. -/
theorem not_scratchRet {m : MachineData} {T : Nat} (hT : T ≤ (rspOf m).toNat)
    (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : Apart a n (rspOf m - BitVec.ofNat 64 T) (T + 8)) (hp : InRange a n p) :
    ¬ scratchRet m T p := fun hs ↦ by
  unfold Apart at hap; unfold NoWrap at hnw
  rw [KeccakGkr.toNat_sub_of_le hT] at hap
  rw [scratchRet_iff hT htop] at hs
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hp
  omega

/-- Two apart ranges share no byte. -/
theorem not_both' {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hpa : InRange a n p) (hpb : InRange b m p) : False := by
  unfold Apart at hap; unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hpa
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at hpb
  omega

/-- A list of regions apart, its head replaced by a range inside it. -/
theorem disjoint_head {r r' : Region} {rs : List Region} (h : Disjoint (r :: rs))
    (hnw : NoWrap r'.1 r'.2) (h1 : r.1.toNat ≤ r'.1.toNat) (h2 : r'.1.toNat + r'.2 ≤ r.1.toNat + r.2) :
    Disjoint (r' :: rs) := by
  obtain ⟨hn, hp⟩ := h
  refine ⟨fun q hq ↦ ?_, List.Pairwise.cons (fun q hq ↦ ?_) (List.pairwise_cons.1 hp).2⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact hnw
    · exact hn q (List.mem_cons_of_mem _ hq)
  · have := (List.pairwise_cons.1 hp).1 q hq
    unfold Apart at this ⊢
    omega

/-- A byte of a block a call handed out was the runtime's, unmapped, or in `G`. -/
theorem handed_byte {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}
    {b : Region} (hh : Handed S σ σ' G m m' b.1 b.2) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ G p := by
  have := (hh.2.2 _ hp).1
  rwa [sub_toNat'] at this

/-- A byte the runtime does not own and that is mapped is in no block of the table a call built,
if it was in none before. -/
theorem not_tableMem [Kraken.Labels] {n : Nat} {σ σ' : RtState} {m m' : MachineData}
    {tb tb' : Option GPowHdr} (hstep : TableStep tb tb')
    (hhand : HandedAll n σ σ' m m' (tableNew tb tb')) {p : BitVec 64} (hown : ¬ σ.own p)
    (hmap : (m.dmem.get? p).isSome) (hold : ¬ TableMem tb p) : ¬ TableMem tb' p := by
  rintro (h | ⟨g, hg, hb⟩)
  · exact hold (.inl h)
  · subst hg
    cases tb with
    | some g0 =>
      have e : g = g0 := Option.some.inj (hstep rfl)
      subst e
      exact hold (.inr ⟨g, rfl, hb⟩)
    | none =>
      obtain ⟨b, hbm, hbin⟩ := hb
      rcases handed_byte (hhand b hbm) hbin with h | h | h
      · exact hown h
      · exact not_isNone_of_isSome hmap h
      · exact h

end

/-! ## The call's precondition -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData}

/-- The call's environment: the frame, the return past the call. -/
abbrev mEnv (k : Nat) (m0 dm : MachineData) : Env :=
  Env.ofMachine dm [(stackBelow m0 hbFrame, hbFrame + 8)] (fun _ ↦ 0) (Host.addrOf (k + 92)).toBitVec

/-- The budget's window as numbers. -/
theorem HeapCore.win (H : HeapCore rt S σ0 h t tb m0) {p : BitVec 64} :
    scratchRet m0 (budget S) p ↔
      (rspOf m0).toNat - budget S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff H.T H.top

/-- A range apart from the budget's window, apart from the call's. -/
theorem HeapCore.win_call (H : HeapCore rt S σ0 h t tb m0) {m1 : MachineData}
    (hr : rspOf m1 = stackBelow m0 hbFrame) {a : BitVec 64} {n : Nat}
    (hap : Apart a n (rspOf m0 - BitVec.ofNat 64 (budget S)) (budget S + 8)) :
    Apart a n (rspOf m1 - BitVec.ofNat 64 (S + logMissFrame)) (S + logMissFrame + 8) := by
  have hT := H.T
  have hT48 := H.T48
  have h1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 := by
    rw [hr, stackBelow_toNat (F := hbFrame) hT48]; rfl
  unfold Apart at hap ⊢
  rw [KeccakGkr.toNat_sub_of_le hT] at hap
  rw [KeccakGkr.toNat_sub_of_le (by rw [h1]; simp only [budget, logMissFrame, hbFrame] at hT ⊢; omega), h1]
  simp only [budget, logMissFrame, hbFrame] at *
  omega

/-- The `GPow` and its blocks are off the budget's window. -/
theorem HeapCore.obj_off (H : HeapCore rt S σ0 h t tb m0) (p : BitVec 64)
    (hp : InRange (gpOf m0) gpowBytes p ∨ InRegions (h.blocks t) p) : ¬ scratchRet m0 (budget S) p := by
  rcases hp with hp | ⟨b, hb, hin⟩
  · exact not_scratchRet H.T H.top H.gpNW.2 (H.heap_win (List.mem_cons_self ..)).symm hp
  · exact not_scratchRet H.T H.top (H.heap_nw (List.mem_cons_of_mem _ hb))
      (H.heap_win (List.mem_cons_of_mem _ hb)).symm hin

/-- **The `GPow::log_miss` precondition at its call**, RSP 48 below the entry's, the frame's
first 48 bytes the only ones written since the entry. -/
theorem HeapCore.miss_pre (H : HeapCore rt S σ0 h t tb m0) {m1 : MachineData}
    (hr : rspOf m1 = stackBelow m0 hbFrame) (hk : Kept m0.dmem m1.dmem)
    (hs : SameOutside m0.dmem m1.dmem (InRange (rspOf m0 - BitVec.ofNat 64 hbFrame) hbFrame))
    (hdf : m1.df = false) (hrdi : reg m1 .rdi = gpOf m0)
    (hrdx : reg m1 .rdx = BitVec.ofNat 64 268435456) :
    GPowPre rt (S + logMissFrame) σ0 h t m1 ∧ (reg m1 .rdx).toNat ≤ maxIndex ∧
      DlogTableAt σ0 m1.dmem tb ∧ TableOffStack m1 (S + logMissFrame) ∧ VtableAt m1.dmem ∧
      VtableOffStack σ0 m1 (S + logMissFrame) ∧ ConstsOffTable ∧
      OffTable tb ((reg m1 .rdi, gpowBytes) :: h.blocks t) ∧
      TableBlocksOffStack tb m1 (S + logMissFrame) := by
  have hT := H.T
  have hT48 := H.T48
  have htop := H.top
  have h1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 := by
    rw [hr, stackBelow_toNat (F := hbFrame) hT48]; rfl
  -- A byte off the budget's window reads as at the entry.
  have hag : ∀ p, ¬ scratchRet m0 (budget S) p → m1.dmem.get? p = m0.dmem.get? p := fun p hp ↦
    hs p fun hq ↦ hp (by
      rw [H.win]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (S := hbFrame) hT48]; unfold hbFrame; omega),
        KeccakGkr.toNat_sub_of_le (S := hbFrame) hT48] at hq
      simp only [budget, logMissFrame, hbFrame] at hq ⊢
      omega)
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 (budget S) p :=
    ProverX64V3Clmul.Hints.FindProof.tableMem_off_stack H.rt.1 H.table H.tableStack H.tableBlocks
  have hobj := H.obj_off
  have hcS : ∀ p, ConstByte p → ¬ scratchRet m0 (budget S) p := by
    obtain ⟨hl, hf, hfa⟩ := H.consts
    rintro p (⟨l, hlm, hin⟩ | hin | hin)
    · obtain ⟨-, -, hnw, hap, -⟩ := hl l hlm
      exact not_scratchRet hT htop hnw hap hin
    · obtain ⟨hnw, hap, -⟩ := hfa
      exact not_scratchRet hT htop hnw hap hin
    · obtain ⟨hnw, hap, -⟩ := hf.2.1.2
      exact not_scratchRet hT htop hnw hap hin
  have hvS : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ scratchRet m0 (budget S) p :=
    fun p hp ↦ not_scratchRet hT htop H.vtableStack.1 H.vtableStack.2.1 hp
  have hn1 : S + logMissFrame ≤ (rspOf m1).toNat := by
    rw [h1]; simp only [budget, logMissFrame, hbFrame] at hT ⊢; omega
  have hwin1 : (rspOf m0).toNat - budget S ≤ (rspOf m1).toNat - (S + logMissFrame) := by
    rw [h1]; simp only [budget, logMissFrame, hbFrame]; omega
  have hwin2 : (rspOf m1).toNat ≤ (rspOf m0).toNat := by rw [h1]; omega
  obtain ⟨hlive, hamap, hdis, hnown, hgot⟩ := H.heap
  refine ⟨⟨ProverX64V3Clmul.Runtime.RtPre.of_push (S := S + logMissFrame) (j := hbFrame) H.rt hr hk hs, hdf,
    by rw [h1]; have := H.align; omega,
    HintsConsts.of_agree H.consts (fun p hp ↦ hag p (hcS p hp)) hT hn1 hwin1 hwin2,
    by rw [hrdi]; exact GPowAt.of_agree H.gpow fun p hp ↦ hag p (hobj p hp), H.inv,
    ⟨fun b hb ↦ ⟨(hlive b hb).1, fun i hi ↦ hk _ ((hlive b hb).2.1 i hi), (hlive b hb).2.2⟩,
      by rw [hrdi]; exact fun i hi ↦ hk _ (hamap i hi), ?_, by rw [hrdi]; exact hnown,
      by rw [hrdi]; exact hgot⟩, by rw [hrdi]; exact H.constsOff⟩,
    by rw [hrdx]; decide, DlogTableAt.of_agree H.table fun p hp ↦ hag p (hTo p hp),
    H.win_call hr H.tableStack, ⟨H.vtable.1.of_agree fun i hi ↦ hag _ (hvS _ (inRange_off0 hi)),
      H.vtable.2⟩, ConstArea.of_stack H.vtableStack hT hn1 hwin1 hwin2, H.constsTable,
    by rw [hrdi]; exact H.offTable, fun g hg b hb ↦ H.win_call hr (H.tableBlocks g hg b hb)⟩
  rw [hrdi]
  refine disjoint_head hdis ?_ ?_ ?_
  · show (rspOf m1 - BitVec.ofNat 64 (S + logMissFrame)).toNat + (S + logMissFrame + 8) ≤ 2 ^ 64
    rw [KeccakGkr.toNat_sub_of_le hn1, h1]; simp only [logMissFrame]; omega
  · show (rspOf m0 - BitVec.ofNat 64 (budget S)).toNat ≤
      (rspOf m1 - BitVec.ofNat 64 (S + logMissFrame)).toNat
    rw [KeccakGkr.toNat_sub_of_le hn1, KeccakGkr.toNat_sub_of_le hT]; exact hwin1
  · show (rspOf m1 - BitVec.ofNat 64 (S + logMissFrame)).toNat + (S + logMissFrame + 8) ≤
      (rspOf m0 - BitVec.ofNat 64 (budget S)).toNat + (budget S + 8)
    rw [KeccakGkr.toNat_sub_of_le hn1, KeccakGkr.toNat_sub_of_le hT, h1]
    simp only [budget, logMissFrame, hbFrame] at hT ⊢
    omega

/-- The result's bytes: not the runtime's, mapped, and apart from the `GPow`, its blocks and the
table. -/
theorem HeapCore.out_off (H : HeapCore rt S σ0 h t tb m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rdi) 48 p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (gpOf m0) gpowBytes p ∧
      ¬ InRegions (h.blocks t) p ∧ ¬ TableMem tb p := by
  refine ⟨H.outOwn p ⟨_, List.mem_singleton_self _, hp⟩, ?_, fun hg ↦ not_both' H.outFar.2.1
    H.outNW H.gpNW.2 hp hg, fun ⟨b, hb, hin⟩ ↦ not_both' (H.outFar.2.2 b hb) H.outNW
    (H.heap_nw (List.mem_cons_of_mem _ hb)) hp hin, ?_⟩
  · have := H.out _ hp
    rwa [sub_toNat'] at this
  · rintro (hT | ⟨g, hg, b, hb, hin⟩)
    · exact not_both' (H.outFar.1 _ (List.mem_singleton_self _)).1 H.outNW H.table.2.1 hp hT
    · subst hg
      obtain ⟨-, -, -, -, -, hbuilt⟩ := H.table
      exact not_both' ((H.outFar.1 _ (List.mem_singleton_self _)).2 g rfl b hb) H.outNW
        (hbuilt.2.2.1 b hb).2.2 hp hin

omit [Host] in
theorem inRange_48 {a p : BitVec 64} (hnw : NoWrap a 48) (h : InRange a 8 p) : InRange a 48 p := by
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
  omega

omit [Host] in
theorem log_of_miss {t : GPow} {y : LeanVM.Parameters.K} (h : t.index.find y = none) :
    t.log y = t.logMiss y maxCells := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [h]
  rfl

omit [Host] in
theorem logMiss_lt {t : GPow} {y : LeanVM.Parameters.K} {b kk : Nat}
    (h : (t.logMiss y b).1 = some kk) : kk < b := by
  have h' : t.findBelow y b = some kk := h
  rw [GPow.findBelow, Option.filter_eq_some_iff] at h'
  exact of_decide_eq_true h'.2

/-- The return's environment: the frame, the `Mem`, the result. -/
abbrev rEnv (m0 dm : MachineData) : Env :=
  frameEnv m0 dm hbFrame [(reg m0 .rsi, 744), (reg m0 .rdi, 48)]

/-- A call's window is mapped. -/
theorem rt_stack_mapped {T : Nat} {σ : RtState} {m : MachineData} (h : RtPre rt T σ m)
    {p : BitVec 64} (hp : scratchRet m T p) : (m.dmem.get? p).isSome := by
  unfold scratchRet InRange at hp
  have := h.1.2.2 _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- **A block handed out during the call**, as the run from the entry hands it out: what the call
took was the runtime's, unmapped or `G` at the call, so at the entry; none of it is on the entry's
window, which is mapped and not the runtime's. -/
theorem HeapCore.lift_handed (H : HeapCore rt S σ0 h t tb m0) {σ' : RtState}
    {G : BitVec 64 → Prop} {m1 m2 m3 : MachineData} (hk01 : Kept m0.dmem m1.dmem)
    (hk23 : Kept m2.dmem m3.dmem) (hG : ∀ q, G q → ¬ scratchRet m0 (budget S) q) {p : BitVec 64}
    {n : Nat} (hh : Handed (S + logMissFrame) σ0 σ' G m1 m2 p n) :
    Handed (budget S) σ0 σ' G m0 m3 p n := by
  obtain ⟨hmap, hnw, hall⟩ := hh
  refine ⟨fun i hi ↦ hk23 _ (hmap i hi), hnw, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hall i hi
  have h1' : σ0.own (p + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (p + BitVec.ofNat 64 i)).isNone ∨
      G (p + BitVec.ofNat 64 i) := by
    rcases h1 with h | h | h
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hk01 h))
    · exact .inr (.inr h)
  refine ⟨h1', h2, fun hs ↦ ?_⟩
  rcases h1' with h | h | h
  · exact H.rt.2.2.2.1 _ hs h
  · exact not_isNone_of_isSome (rt_stack_mapped H.rt hs) h
  · exact hG _ h hs

/-- **The miss** (83): the call of `GPow::log_miss`, the return with its `Some k` as `Ok k`, its
`None` as `NotAGPower`. -/
theorem miss_step (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0)
    (hlm : LogMissSpec rt S) {d : DataMem} (P : Pushed m0 d) {st : MachineState}
    (M : Miss k m0 t x d st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      HeapRun rt S σ0 h t (t.logMiss (kOf x) maxCells).2 tb m0 st'.data ∧
      ResOut st'.data.dmem (reg m0 .rdi) x (reg m0 .rcx) (reg m0 .r8) (t.logMiss (kOf x) maxCells).1) ∨
      AllocAbort st') st := by
  have B := M.base
  have hT := H.T
  have hT48 := H.T48
  have htop := H.top
  have hsb : (stackBelow m0 hbFrame).toNat = (rspOf m0).toNat - 48 :=
    stackBelow_toNat (F := hbFrame) hT48
  have hwf1 : (mEnv k m0 st.data).WFRo := by
    refine (Env.wf_of (env := mEnv k m0 st.data) ⟨⟨fun i hi ↦ ?_, frame_noWrap H.stackOk⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
    show (st.data.dmem.get? _).isSome
    rw [B.mem]
    exact P.kept _ (H.stackOk.2.2 i hi)
  have hm0 : Match (mEnv k m0 st.data) mS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨B.rsp.trans (congrArg (stackBelow m0 hbFrame + ·)
      (by decide : 8#64 = BitVec.ofInt 64 8)), trivial⟩ trivial trivial trivial
  refine walk_then hp wMiss hwf1 ⟨rfl, trivial⟩ M.pc hm0 ⟨fun st1 hl1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hl1
  obtain ⟨hmem1, hrsp1, hrdi1, hrsi1, hrdx1, hr141, hrbp1, hr131, hr121, hr151, hrbx1⟩ := miss_leaf
  have e_rsp1 : rspOf st1.data = stackBelow m0 hbFrame :=
    (hm1.regs .rsp _ hrsp1).trans (add_ofInt_zero' _)
  have e_rdi1 : reg st1.data .rdi = gpOf m0 := by
    refine (hm1.regs .rdi _ hrdi1).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (reg st.data .rsi) = _
    rw [add64_eval, B.rsi, BitVec.add_comm]
    rfl
  have e_rsi1 : reg st1.data .rsi = x := (hm1.regs .rsi _ hrsi1).trans B.rbx
  have e_rdx1 : reg st1.data .rdx = BitVec.ofNat 64 268435456 := hm1.regs .rdx _ hrdx1
  have e_r141 : reg st1.data .r14 = reg m0 .rdi := (hm1.regs .r14 _ hr141).trans B.rdi
  have e_rbp1 : reg st1.data .rbp = reg m0 .rbp := (hm1.regs .rbp _ hrbp1).trans B.rbp
  have e_r131 : reg st1.data .r13 = reg m0 .r13 := (hm1.regs .r13 _ hr131).trans B.r13
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (stackBelow m0 hbFrame) 8) := by
    intro q hq
    refine hm1.get?_mem0_ro hwf1 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem1, List.mem_singleton] at hw'
    subst hw'
    cases hbs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
    dsimp only at h1 h2
    rw [hsb] at h1 h2
    omega
  have hk01 : Kept m0.dmem st1.data.dmem := fun p hp ↦ hk1 p (by rw [B.mem]; exact P.kept p hp)
  have hs01 : SameOutside m0.dmem st1.data.dmem
      (InRange (rspOf m0 - BitVec.ofNat 64 hbFrame) hbFrame) := by
    intro q hq
    have hb48 : (rspOf m0 - BitVec.ofNat 64 hbFrame).toNat = (rspOf m0).toNat - 48 := hsb
    have hq' : ¬ ((rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) := fun hc ↦ by
      refine hq ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb48]; unfold hbFrame; omega), hb48]
      unfold hbFrame; omega
    refine (hs1 q fun hc ↦ hq' ?_).trans ((congrArg (·.get? q) B.mem).trans (P.same q fun hc ↦ hq' ?_))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb] at hc; omega
    · have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
        rw [KeccakGkr.toNat_add_of_lt (i := 8) (by rw [hsb]; omega), hsb]; omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb8]; omega), hsb8] at hc; omega
  have hpre := H.miss_pre e_rsp1 hk01 hs01 (hm1.df.trans B.df) e_rdi1 e_rdx1
  refine call_leafS (env := mEnv k m0 st.data) (Stp := AllocAbort)
    (Q := fun m m' ↦ let r := t.logMiss ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat
      ∃ σ' h' tb', GPowPost rt (S + logMissFrame) σ0 σ' (reg m .rdi) h h' t r.2 (TableMem tb') tb tb'
        m m' ∧ DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
        OffTable tb' ((reg m .rdi, gpowBytes) :: h'.blocks r.2) ∧ OptU32 m' r.1)
    hpc1 (hlm σ0 h t tb) hpre
    (fun st2 hpc2 hrsp2 hQ ↦ ?_) fun st' h' ↦ .done _ (.inr h')
  obtain ⟨σ', h', tb', ⟨hdf2, hrp, hnown2, hgpow2, hswap, hmoved, hhand, hlk2⟩, htab2, hstep, hoff2, hopt⟩ := hQ
  rw [e_rdi1] at hrp hnown2 hgpow2 hoff2
  have hmc : (reg st1.data .rdx).toNat = maxCells := by rw [e_rdx1]; rfl
  have hky : (⟨UInt64.ofBitVec (reg st1.data .rsi)⟩ : LeanVM.Parameters.K) = kOf x := by rw [e_rsi1]
  rw [hky, hmc] at hgpow2 hmoved hlk2 hopt hswap hoff2
  -- What the call kept: the entry's window but the call's own stack.
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 (budget S) p :=
    ProverX64V3Clmul.Hints.FindProof.tableMem_off_stack H.rt.1 H.table H.tableStack H.tableBlocks
  have hobj := H.obj_off
  have hrsp1N : (rspOf st1.data).toNat = (rspOf m0).toNat - 48 := by rw [e_rsp1, hsb]
  have hn1 : S + logMissFrame ≤ (rspOf st1.data).toNat := by
    rw [hrsp1N]; simp only [budget, logMissFrame, hbFrame] at hT ⊢; omega
  have hag2 : ∀ p, scratchRet m0 (budget S) p → (rspOf m0).toNat - 48 ≤ p.toNat →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hs hge ↦ by
    refine hrp.2.2.2.1 p fun hc ↦ ?_
    rcases hc with hc | hc | hc | hc
    · exact H.rt.2.2.2.1 p hs hc
    · rw [scratch_iff hn1, hrsp1N] at hc; omega
    · rcases hc with hc | hc | hc
      · exact hobj p (.inl hc) hs
      · exact hobj p (.inr hc) hs
      · exact not_tableMem hstep hhand (H.rt.2.2.2.1 p hs) (hk01 p (rt_stack_mapped H.rt hs))
          (fun h ↦ hTo p h hs) hc
    · exact not_isNone_of_isSome (hk01 p (rt_stack_mapped H.rt hs)) hc
  -- The frame from `E - 40`: as the pushes left it.
  have hfr2 : ∀ p, (rspOf m0).toNat - 40 ≤ p.toNat → p.toNat < (rspOf m0).toNat + 8 →
      st2.data.dmem.get? p = d.get? p := fun p h1 h2 ↦ by
    rw [hag2 p (by rw [H.win]; simp only [budget, logMissFrame, hbFrame]; omega) (by omega)]
    rw [hs1 p fun hc ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb] at hc; omega, B.mem]
  have hk02 : KeptOff (fun p ↦ σ0.own p ∨ InRegions (h.blocks t) p) m0.dmem st2.data.dmem :=
    fun p hp hm ↦ hrp.1.2 p hp (hk01 p hm)
  -- The return's walk.
  have hwf2 : (rEnv m0 st2.data).WFRo := by
    refine (Env.wf_of (env := rEnv m0 st2.data) ⟨⟨fun i hi ↦ ?_,
      frame_noWrap H.stackOk⟩, ⟨fun i hi ↦ hk02 _ (fun h ↦ h.elim (H.memOwn _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩)
        fun ⟨b, hb, h⟩ ↦ not_both' (H.memFar b hb) H.memAway.1 (H.heap_nw (List.mem_cons_of_mem _ hb))
          (inRange_off0 hi) h) (H.mem i hi), H.memAway.1⟩,
      ⟨fun i hi ↦ hk02 _ (fun h ↦ h.elim (H.out_off (inRange_off0 hi)).1 (H.out_off (inRange_off0 hi)).2.2.2.1)
        (H.out i hi), H.outNW⟩, trivial⟩ ?_).toWFRo
    · have hs : scratchRet m0 (budget S) (stackBelow m0 hbFrame + BitVec.ofNat 64 i) := by
        have hi' : i < 56 := hi
        rw [H.win, KeccakGkr.toNat_add_of_lt (by rw [hsb]; omega), hsb]
        simp only [budget, logMissFrame, hbFrame] at hT ⊢; omega
      exact hk02 _ (fun h ↦ h.elim (H.rt.2.2.2.1 _ hs) fun h ↦ hobj _ (.inr h) hs) (H.stackOk.2.2 i hi)
    refine List.Pairwise.cons (fun e he ↦ ?_) (List.Pairwise.cons (fun e he ↦ ?_)
      (List.pairwise_singleton _ _))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact H.frame_win H.memAway.2.1.symm
      · exact H.frame_out
    · rw [List.mem_singleton] at he
      subst he
      exact H.memAway.2.2
  have e_r142 : reg st2.data .r14 = reg m0 .rdi := (hrp.1.1 .r14 rfl).trans e_r141
  have hpc2' : st2.pc = Host.addrOf (k + 92) := hpc2
  have hm2 : Match (rEnv m0 st2.data) rS st2.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨(hrsp2.trans (by rw [e_rsp1])).trans
      (congrArg (stackBelow m0 hbFrame + ·) (by decide : 8#64 = BitVec.ofInt 64 8)),
      e_r142.trans (add_ofInt_zero' _).symm, trivial⟩ trivial trivial trivial
  have e_r121 : reg st1.data .r12 = reg m0 .rcx := (hm1.regs .r12 _ hr121).trans B.rcx
  have e_r151 : reg st1.data .r15 = reg m0 .r8 := (hm1.regs .r15 _ hr151).trans B.r8
  have e_rbx1 : reg st1.data .rbx = x := (hm1.regs .rbx _ hrbx1).trans B.rbx
  have e_r122 : reg st2.data .r12 = reg m0 .rcx := (hrp.1.1 .r12 rfl).trans e_r121
  have e_r152 : reg st2.data .r15 = reg m0 .r8 := (hrp.1.1 .r15 rfl).trans e_r151
  have e_rbx2 : reg st2.data .rbx = x := (hrp.1.1 .rbx rfl).trans e_rbx1
  have hnw := H.outNW
  unfold NoWrap at hnw
  have hsave : ∀ y ∈ pushed, (rEnv m0 st2.data).load 0 y.1 8 = reg m0 y.2 := by
    intro y hy
    have hy' : 16 ≤ y.1 ∧ y.1 ≤ 40 := by
      simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> decide
    have hw : WordAt (rEnv m0 st2.data).mem0 ((rEnv m0 st2.data).base 0 + BitVec.ofNat 64 y.1) 8
        (reg m0 y.2).toNat := by
      show WordAt st2.data.dmem (stackBelow m0 hbFrame + BitVec.ofNat 64 y.1) 8 _
      refine (P.saves y hy).of_agree fun i hi ↦ hfr2 _ ?_ ?_
      · rw [KeccakGkr.toNat_add_of_lt (by rw [KeccakGkr.toNat_add_of_lt (by rw [hsb]; omega), hsb]; omega),
          KeccakGkr.toNat_add_of_lt (by rw [hsb]; omega), hsb]; omega
      · rw [KeccakGkr.toNat_add_of_lt (by rw [KeccakGkr.toNat_add_of_lt (by rw [hsb]; omega), hsb]; omega),
          KeccakGkr.toNat_add_of_lt (by rw [hsb]; omega), hsb]; omega
    rw [load_word hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hret : Int64.ofBitVec ((rEnv m0 st2.data).load 0 48 8) = retOf m0 :=
    load_ret (m := st2.data) (F := hbFrame) H.stackOk fun j hj ↦ by
      rw [hfr2 _ (by rw [KeccakGkr.toNat_add_of_lt (by omega)]; omega)
        (by rw [KeccakGkr.toNat_add_of_lt (by omega)]; omega)]
      refine P.same _ fun hq ↦ ?_
      have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
        rw [KeccakGkr.toNat_add_of_lt (i := 8) (by rw [hsb]; omega), hsb]; omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb8]; omega), hsb8,
        KeccakGkr.toNat_add_of_lt (by omega)] at hq
      omega
  -- The result's 48 bytes: the call made none of them the runtime's, the `GPow`'s or the table's.
  have hout : ∀ p, InRange (reg m0 .rdi) 48 p → ¬ σ'.own p ∧ ¬ InRange (gpOf m0) gpowBytes p ∧
      ¬ InRegions (h.blocks t) p ∧ ¬ TableMem tb' p ∧ ¬ σ0.own p ∧
      (st1.data.dmem.get? p).isSome := by
    intro p hp
    obtain ⟨ho, hmap, hg, hbl, htb⟩ := H.out_off hp
    have hmap1 := hk01 p hmap
    have htb' := not_tableMem hstep hhand ho hmap1 htb
    refine ⟨fun ho' ↦ ?_, hg, hbl, htb', ho, hmap1⟩
    rcases hrp.2.2.2.2.1 p ho' with h | h | h | h | h
    · exact ho h
    · exact not_isNone_of_isSome hmap1 h
    · exact hg h
    · exact hbl h
    · exact htb' h
  have hnew : ∀ p, InRange (reg m0 .rdi) 48 p →
      ¬ InRegions (h'.blocks (t.logMiss (kOf x) maxCells).2) p := by
    rintro p hp ⟨b, hb, hin⟩
    obtain ⟨-, -, hbl, -, ho, hmap1⟩ := hout p hp
    rcases hmoved with he | hall
    · rw [he] at hb; exact hbl ⟨b, hb, hin⟩
    · rcases handed_byte (hall b hb) hin with h | h | h
      · exact ho h
      · exact not_isNone_of_isSome hmap1 h
      · exact hbl h
  have hW01 : ∀ p, InRange (rspOf m0 - BitVec.ofNat 64 hbFrame) hbFrame p →
      scratchRet m0 (budget S) p := fun p hp ↦ by
    have hb48 : (rspOf m0 - BitVec.ofNat 64 hbFrame).toNat = (rspOf m0).toNat - 48 := hsb
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb48]; unfold hbFrame; omega), hb48] at hp
    rw [H.win]; simp only [budget, logMissFrame, hbFrame] at hp ⊢; omega
  have hown3 : ∀ p, σ'.own p → σ0.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions (h.blocks t) p := by
    intro p ho
    rcases hrp.2.2.2.2.1 p ho with hc | hc | hc | hc | hc
    · exact .inl hc
    · exact .inr (.inl (isNone_of_kept hk01 hc))
    · exact absurd ho (hnown2 p ⟨_, List.mem_singleton_self _, hc⟩)
    · exact .inr (.inr hc)
    · exfalso
      rcases hc with hT' | ⟨g, hg, b, hb, hin⟩
      · exact htab2.2.2.1 p ⟨_, List.mem_singleton_self _, hT'⟩ ho
      · subst hg
        obtain ⟨-, -, -, -, -, hbuilt⟩ := htab2
        have := hrp.2.2.1.1 b (hbuilt.2.2.1 b hb).1 _ hin
        rw [sub_toNat'] at this
        exact this ho
  -- **The return** from a leaf writing only the result: the run's effect from the entry.
  have hfin : ∀ (Sy : SState) (st3 : MachineState), Match (rEnv m0 st2.data) Sy st3.data →
      st3.pc = Int64.ofBitVec ((rEnv m0 st2.data).load 0 48 8) → RetLeaf Sy →
      (∀ w ∈ Sy.mem, w.r = 2 ∧ w.off + w.n ≤ 48) →
      st3.pc = retOf m0 ∧ rspOf st3.data = rspOf m0 + 8#64 ∧
        HeapRun rt S σ0 h t (t.logMiss (kOf x) maxCells).2 tb m0 st3.data := by
    intro Sy st3 hm3 hpc3 hl3 hw3
    have hk23 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
    have hs23 : SameOutside st2.data.dmem st3.data.dmem (InRange (reg m0 .rdi) 48) := by
      intro q hq
      refine hm3.get?_mem0_ro hwf2 fun hw ↦ hq ?_
      obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
      obtain ⟨hr, hon⟩ := hw3 w hwm
      rw [hr] at hb
      simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
    obtain ⟨hrsp3, hsv⟩ := ret_saved hm3 rfl hsave ((hrp.1.1 .rbp rfl).trans e_rbp1)
      ((hrp.1.1 .r13 rfl).trans e_r131) hl3
    have F13 := ProverX64V3Clmul.KeccakGkr.Frame.ext
      ((Frame.of_writes H.rt hk01 hs01 hW01).trans (Frame.of_postRel hrp fun _ h ↦ .inr (.inl h))) hk23 hs23
      (fun p hp ↦ (hout p hp).1) fun l hl i hi hin ↦ H.outGot l hl i hi hin
    have hrt3 : RtPostRel rt (budget S) σ0 σ' (fun p ↦ InRange (gpOf m0) gpowBytes p ∨
        InRegions (h.blocks t) p ∨ (InRange (reg m0 .rdi) 48 p ∨ TableMem tb' p))
        (InRegions (h.blocks t)) m0 st3.data := by
      refine ⟨⟨hsv, fun p hp hm ↦ hk23 p (hk02 p hp hm)⟩, F13.2.1, F13.2.2.1, fun p hp ↦ F13.2.2.2.1 p fun hw ↦ hp ?_,
        fun p hp ↦ (F13.2.2.2.2.1 p hp).imp_right (Or.imp_right fun hg ↦ ?_), F13.2.2.2.2.2⟩
      · rcases hw with hp | ((hp | hp) | hp) | (hp | hp | hp | hp) | hp
        · exact .inl hp
        · exact .inr (.inl ((scratch_iff hT).2 ((scratchRet_iff hT htop).1 (hW01 p hp) |>.imp_right
            fun _ ↦ by
              have hb48 : (rspOf m0 - BitVec.ofNat 64 hbFrame).toNat = (rspOf m0).toNat - 48 := hsb
              rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb48]; unfold hbFrame; omega), hb48] at hp
              unfold hbFrame at hp; omega)))
        · rw [scratch_iff hn1, hrsp1N] at hp
          exact .inr (.inl ((scratch_iff hT).2 (by simp only [budget, logMissFrame, hbFrame] at hp ⊢; omega)))
        · exact .inr (.inr (.inl (.inr (.inr (.inl hp)))))
        · exact hp.elim
        · exact .inr (.inr (.inl (.inl hp)))
        · exact .inr (.inr (.inl (.inr (.inl hp))))
        · exact .inr (.inr (.inl (.inr (.inr (.inr hp)))))
        · exact .inr (.inr (.inr hp))
      · rcases hg with hp | hp | hp | hp
        · exact hp.elim
        · exact .inl hp
        · exact .inr (.inl hp)
        · exact .inr (.inr (.inr hp))
    -- The hole: the frame's bytes and the result's are mapped; the callee keeps it.
    have hhk : HoleKept m0 st3.data :=
      (HoleKept.of_sameOutside hs01 fun p hp ↦ rt_stack_mapped H.rt (hW01 p hp)).trans
        (hlk2.2.2.trans (HoleKept.of_sameOutside hs23 fun p hp ↦
          hrp.1.2 p (fun h ↦ h.elim (hout p hp).2.2.2.2.1 (hout p hp).2.2.1) (hout p hp).2.2.2.2.2))
    refine ⟨hpc3.trans hret, hrsp3, σ', h', tb', ⟨hm3.df.trans hdf2, hrt3, hnown2, ?_, hswap, ?_, ?_,
      hlk2.1, hlk2.2.1, hhk⟩, ?_, hstep, hoff2, hown3⟩
    · exact GPowAt.of_agree hgpow2 fun p hp ↦ hs23 p fun hin ↦ by
        rcases hp with hp | hp
        · exact (hout p hin).2.1 hp
        · exact hnew p hin hp
    · rcases hmoved with he | hall
      · exact .inl he
      · exact .inr fun b hb ↦ H.lift_handed hk01 hk23 (fun q hq ↦ hobj q (.inr hq)) (hall b hb)
    · exact fun b hb ↦ H.lift_handed hk01 hk23 (fun q hq ↦ hq.elim) (hhand b hb)
    · exact DlogTableAt.of_agree htab2 fun p hp ↦ hs23 p fun hin ↦ (hout p hin).2.2.2.1 hp
  refine walk_then hp wRet hwf2 ⟨trivial, trivial, trivial⟩ hpc2' hm2 ⟨fun st3 hl3 ↦ ?_,
    fun st3 hl3 ↦ ?_, trivial⟩
  · -- `Some kk`: `Ok kk` written, the pops, the return.
    obtain ⟨hm3, ⟨hc, -⟩, hpc3⟩ := hl3
    change ((reg st2.data .rax).setWidth 32 == (BitVec.ofNat 64 1).setWidth 32) = true at hc
    rcases hr : (t.logMiss (kOf x) maxCells).1 with _ | kk
    · exfalso
      have hax : (reg st2.data .rax).setWidth 32 = 0#32 := by rw [hopt.1, hr]; rfl
      rw [hax] at hc
      exact absurd hc (by decide)
    have hkk28 : kk < 2 ^ 28 := logMiss_lt hr
    obtain ⟨hmem3, hl3⟩ := ret_leaf
    obtain ⟨hpc, hrsp, hrun⟩ := hfin _ st3 hm3 hpc3 hl3 (by rw [hmem3]; decide)
    have hwrite : ∀ (o : Nat) (v : Sym), o + 4 ≤ 48 →
        (∀ j < 4, findWrite 2 (o + j) wRet.S0.mem = some (v, j)) →
        BytesAt st3.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o)
          ((List.range 4).map (Sym.byteOf (v.eval (rEnv m0 st2.data)))) :=
      fun o v ho hw ↦ hm3.bytesAt_write (r := 2) rfl ho hw
    have hw0 : WordAt st3.data.dmem (reg m0 .rdi) 4 (2 ^ 32 - 1) := by
      have hb := hwrite 0 (.lit 4294967295) (by decide) fun j hj ↦ by
        rw [hmem3]; interval_cases j <;> rfl
      rw [add_ofNat_zero'] at hb
      exact wordAt4_of_byteOf (x := BitVec.ofNat 64 4294967295) (by decide) hb
    have hw4 : WordAt st3.data.dmem (reg m0 .rdi + 4#64) 4 kk := by
      have hb := hwrite 4 (.un .trunc .W32 (.reg .rdx)) (by decide) fun j hj ↦ by
        rw [hmem3]; interval_cases j <;> rfl
      have hv : (Sym.un .trunc .W32 (.reg .rdx)).eval (rEnv m0 st2.data) = BitVec.ofNat 64 kk := by
        show UnOp.apply .trunc .W32 (reg st2.data .rdx) = _
        rw [trunc32_eval]
        have := congrArg BitVec.toNat (hopt.2 kk hr)
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := kk) (by omega)] at this
        rw [this]
      rw [hv] at hb
      have := wordAt4_of_byteOf (x := BitVec.ofNat 64 kk) (by rw [BitVec.toNat_ofNat]; omega) hb
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact .done _ (.inl ⟨hpc, hrsp, hrun, ResOut_some.2 ⟨hw0, hw4⟩⟩)
  · -- `None`: `NotAGPower` written, the pops, the return.
    obtain ⟨hm3, ⟨hc, -⟩, hpc3⟩ := hl3
    change ((reg st2.data .rax).setWidth 32 == (BitVec.ofNat 64 1).setWidth 32) = false at hc
    rcases hr : (t.logMiss (kOf x) maxCells).1 with _ | kk
    swap
    · exfalso
      have hax : (reg st2.data .rax).setWidth 32 = 1#32 := by rw [hopt.1, hr]; rfl
      rw [hax] at hc
      exact absurd hc (by decide)
    obtain ⟨hmem3, hl3⟩ := ret_none
    obtain ⟨hpc, hrsp, hrun⟩ := hfin _ st3 hm3 hpc3 hl3 (by rw [hmem3]; decide)
    have hw8 : ∀ (o : Nat) (v : Sym), o + 8 ≤ 48 →
        (∀ j < 8, findWrite 2 (o + j) wRet.S1.mem = some (v, j)) →
        WordAt st3.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval (rEnv m0 st2.data)).toNat :=
      fun o v ho hf ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
        (hm3.bytesAt_write (r := 2) (o := o) (n := 8) (v := v) rfl ho hf)
    refine .done _ (.inl ⟨hpc, hrsp, hrun, ResOut_none.2 ⟨?_, ?_, ?_, ?_⟩⟩)
    · have hb := hm3.bytesAt_write (r := 2) (o := 0) (n := 4) (v := .lit 3) rfl (by decide)
        fun j hj ↦ by rw [hmem3]; interval_cases j <;> rfl
      rw [add_ofNat_zero'] at hb
      exact wordAt4_of_byteOf (x := BitVec.ofNat 64 3) (by decide) hb
    · have := hw8 8 (.reg .rbx) (by decide) fun j hj ↦ by rw [hmem3]; interval_cases j <;> rfl
      rwa [show (Sym.reg .rbx).eval (rEnv m0 st2.data) = x from e_rbx2] at this
    · have := hw8 16 (.reg .r12) (by decide) fun j hj ↦ by rw [hmem3]; interval_cases j <;> rfl
      rwa [show (Sym.reg .r12).eval (rEnv m0 st2.data) = reg m0 .rcx from e_r122] at this
    · have := hw8 24 (.reg .r15) (by decide) fun j hj ↦ by rw [hmem3]; interval_cases j <;> rfl
      rwa [show (Sym.reg .r15).eval (rEnv m0 st2.data) = reg m0 .r8 from e_r152] at this

end


end ProverX64V3Clmul.Execute.HeapBase
