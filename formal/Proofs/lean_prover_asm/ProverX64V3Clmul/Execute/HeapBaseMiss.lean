module

public import ProverX64V3Clmul.Execute.HeapBaseProbe
public import ProverX64V3Clmul.Hints.Find.Call
public import ProverX64V3Clmul.Hints.IndexNew

/-!
# `heap_base::<Mem>`'s run (x86-64): the call of `GPow::log_miss`

A miss in the index (83, `Miss`) calls `GPow::log_miss(&mem.gpow, x, MAX_CELLS)` with RSP 48 below
the entry's. Its precondition comes from `HeapPre` (`miss_pre`): the frame's writes are inside the
budget's window, which every region the call reads is apart from, so they read as at the entry.
At the return (92) `logOk` excludes `None`; `Some k` writes `Ok k` and returns, and the run's
effect from the entry is `GPow::log_miss`'s with the frame and the result's 8 bytes added
(`miss_step`).
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_writes Frame.of_post Frame.trans Frame.mono
  scratchRet_iff scratch_iff isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.Grow (load_word)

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
theorem HeapPre.win (H : HeapPre rt S σ0 pp pg x h t tb m0) {p : BitVec 64} :
    scratchRet m0 (budget S) p ↔
      (rspOf m0).toNat - budget S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff H.T H.top

/-- A range apart from the budget's window, apart from the call's. -/
theorem HeapPre.win_call (H : HeapPre rt S σ0 pp pg x h t tb m0) {m1 : MachineData}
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

/-- **The `GPow::log_miss` precondition at its call**, RSP 48 below the entry's, the frame's
first 48 bytes the only ones written since the entry. -/
theorem HeapPre.miss_pre (H : HeapPre rt S σ0 pp pg x h t tb m0) {m1 : MachineData}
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
  have hobj : ∀ p, InRange (gpOf m0) gpowBytes p ∨ InRegions (h.blocks t) p →
      ¬ scratchRet m0 (budget S) p := by
    rintro p (hp | ⟨b, hb, hin⟩)
    · exact not_scratchRet hT htop H.gpNW.2 (H.heap_win (List.mem_cons_self ..)).symm hp
    · exact not_scratchRet hT htop (H.heap_nw (List.mem_cons_of_mem _ hb))
        (H.heap_win (List.mem_cons_of_mem _ hb)).symm hin
  have hcS : ∀ p, ConstByte p → ¬ scratchRet m0 (budget S) p := by
    obtain ⟨hl, -, hfa⟩ := H.consts
    rintro p (⟨l, hlm, hin⟩ | hin)
    · obtain ⟨-, -, hnw, hap, -⟩ := hl l hlm
      exact not_scratchRet hT htop hnw hap hin
    · obtain ⟨hnw, hap, -⟩ := hfa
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
      by rw [hrdi]; exact hgot⟩, by rw [hrdi]; exact H.lookups⟩,
    by rw [hrdx]; decide, DlogTableAt.of_agree H.table hk fun p hp ↦ hag p (hTo p hp),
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
theorem HeapPre.out_off (H : HeapPre rt S σ0 pp pg x h t tb m0) {p : BitVec 64}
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

end

end ProverX64V3Clmul.Execute.HeapBase
