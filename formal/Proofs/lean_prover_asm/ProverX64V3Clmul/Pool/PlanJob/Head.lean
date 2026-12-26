module

public import ProverX64V3Clmul.Pool.PlanJob.Val
public import ProverAsm.Runtime.Ranges

/-!
# `Plan::new`'s dispatched job (x86-64): from the dispatch's head to either call

The publication writes only the dispatch's own bytes (`DispKit.PubKeep`: `IN_TASK`, the frame's slots
and return slot, the pool's memory, the callees' stack), so what the job needs at the kit's head
(`PlanHead`) holds at `drain`'s entry and the trampoline's:

- `listsAt_of_agree`, `planReads_of_agree`, `planConsts_of_agree`: the job's memory under memory
  that agrees on what the closure reads;
- `PlanHead.mem`: `PlanMem` after the publication, with any `S` bytes of stack that fit the call's;
- `PlanHead.drainIn`: `PlanDrainIn` at `drain`'s entry (`AtDrain`).
-/

namespace ProverX64V3Clmul.Pool.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint NotOwned)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime (LiveApart.of_kept GotSlots.of_sameOutside BytesAt.of_same)

@[expose] public section

/-- **What the closure reads of the hints**: their 40 bytes and their names' (`PlanReads` but the
lists' headers). -/
def HintReads (d : DataMem) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (q : BitVec 64) :
    Prop :=
  (∃ i, ∃ hi : i < ls.length, InRange (hp i) (40 * ls[i].1.length) q) ∨ HintNames d ls hp q

/-- **What the job needs at the dispatch's head** `d`, the runtime at `σc` and the scratches at
`lines`, for `n` tasks: the lists, the constants, the captures' words in the frame off the bytes the
dispatch writes; the slots data memory; the slots, what the closure reads and its constants none of
the runtime's, off the call's stack, the dispatch's shared bytes, the GOT slots and the scratches'
cells; the slots apart from the rest; the cells off the call's stack and the bytes the dispatch
writes; the hints' names' bytes among `Nm`. -/
structure PlanHead [Kraken.Labels] (K : DispSite) (cx : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (Nm : BitVec 64 → Prop) (e : PlanEnv)
    (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (n : Nat) (d : MachineData) : Prop where
  nLt : n < 2 ^ 64
  tasks : n ≤ e.tasks
  words : ∀ w ∈ e.words, WordAt d.dmem w.1 8 w.2 ∧ NoWrap w.1 8 ∧ ∀ i < 8,
    InRange cx.base K.fsz (w.1 + BitVec.ofNat 64 i) ∧ ¬ DispW K cx d (w.1 + BitVec.ofNat 64 i)
  lists : ListsAt d.dmem e ls hp
  count : (ls.flatMap (·.1)).length < 2 ^ 32
  consts : PlanConsts d.dmem
  constsDisj : Disjoint planConstRegions
  slots : Mapped d.dmem (e.slot 0) (56 * n) ∧ NoWrap (e.slot 0) (56 * n) ∧
    GotApart (e.slot 0) (56 * n)
  reads : ∀ q, PlanReads d.dmem e ls hp q → (d.dmem.get? q).isSome
  names : ∀ q, HintNames d.dmem ls hp q → Nm q
  off : ∀ q, e.Slots 0 n q ∨ PlanReads d.dmem e ls hp q ∨ InRegions planConstRegions q →
    ¬ σc.own q ∧ ¬ K.Stk cx q ∧ ¬ cx.X.Shared lines d.dmem q ∧ GotApart q 1 ∧
      ∀ i < cx.X.T, ¬ InRange (scratchCell (cx.X.tbs i) cx.X.off) scratchCellBytes q
  slotsApart : ∀ q, e.Slots 0 n q → ¬ PlanReads d.dmem e ls hp q ∧ ¬ InRegions planConstRegions q
  cells : ∀ i < cx.X.T, ∀ q, InRange (scratchCell (cx.X.tbs i) cx.X.off) scratchCellBytes q →
    ¬ K.Stk cx q ∧ ¬ cx.X.Fixed d.dmem q

end

public section

/-! ## The job's memory under agreement -/

/-- Byte `j` of a field at offset `o` of `N` bytes. -/
theorem inRange_field (b : BitVec 64) {N o j : Nat} (h : o + j < N) :
    InRange b N (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [add_add_ofNat]
  exact inRange_of_lt b h

/-- Byte `j` of a field at offset `o2` past offset `o` of `N` bytes. -/
theorem inRange_field2 (b : BitVec 64) {N o o2 j : Nat} (h : o + o2 + j < N) :
    InRange b N (b + BitVec.ofNat 64 o + BitVec.ofNat 64 o2 + BitVec.ofNat 64 j) := by
  rw [add_add_ofNat b o o2]
  exact inRange_field b h

/-- A string's bytes are its UTF-8 size. -/
theorem utf8_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [ProverAsm.Model.Shim.length_toUTF8_toList]
  rfl

/-- `PlanReads` is the lists' headers and `HintReads`. -/
theorem planReads_iff {d : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)}
    {hp : Nat → BitVec 64} {q : BitVec 64} :
    PlanReads d e ls hp q ↔ InRange e.lists (32 * e.n) q ∨ HintReads d ls hp q := by
  constructor
  · rintro (h | ⟨i, hi, h | ⟨j, hj, h⟩⟩)
    · exact .inl h
    · exact .inr (.inl ⟨i, hi, h⟩)
    · exact .inr (.inr ⟨i, hi, j, hj, h⟩)
  · rintro (h | ⟨i, hi, h⟩ | h)
    · exact .inl h
    · exact .inr ⟨i, hi, .inl h⟩
    · exact h.reads

/-- **The hints' names' bytes** in memory that agrees on the hints' 40 bytes. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.HintNames.of_agree {d d' : DataMem}
    {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}
    (hag : ∀ i (hi : i < ls.length) q, InRange (hp i) (40 * ls[i].1.length) q →
      d'.get? q = d.get? q) {q : BitVec 64} (h : HintNames d' ls hp q) : HintNames d ls hp q := by
  obtain ⟨i, hi, j, hj, a, len, h1, h2, h3, h4⟩ := h
  refine ⟨i, hi, j, hj, a, len, h1.of_agree fun k hk ↦ ?_, h2.of_agree fun k hk ↦ ?_, h3, h4⟩
  · exact (hag i hi _ (inRange_field2 (hp i) (o2 := 24) (by omega))).symm
  · exact (hag i hi _ (inRange_field2 (hp i) (o2 := 32) (by omega))).symm

/-- **The bytes the closure reads** are those it read in memory that agrees on them. -/
theorem planReads_of_agree {d d' : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)}
    {hp : Nat → BitVec 64} (hag : ∀ q, PlanReads d e ls hp q → d'.get? q = d.get? q) {q : BitVec 64}
    (h : PlanReads d' e ls hp q) : PlanReads d e ls hp q := by
  rw [planReads_iff] at h ⊢
  exact h.imp_right (Or.imp_right (HintNames.of_agree fun i hi _ hq ↦ hag _ (.inr ⟨i, hi, .inl hq⟩)))

/-- **The lists under memory that agrees on what the closure reads.** -/
theorem listsAt_of_agree {d d' : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)}
    {hp : Nat → BitVec 64} (h : ListsAt d e ls hp)
    (hag : ∀ q, PlanReads d e ls hp q → d'.get? q = d.get? q) : ListsAt d' e ls hp := by
  obtain ⟨hn, hnw, h0, hl⟩ := h
  refine ⟨hn, hnw, h0, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl i hi
  refine ⟨h1.of_agree fun k hk ↦ hag _ (.inl (inRange_field e.lists (by omega))), h2,
    h3.of_agree fun k hk ↦ hag _ (.inl (inRange_field2 e.lists (o2 := 8) (by omega))), h4,
    fun j hj ↦ ?_⟩
  obtain ⟨ht, hnm⟩ := h5 j hj
  refine ⟨ht.of_agree fun k hk ↦
    hag _ (.inr ⟨i, hi, .inl (inRange_field (hp i) (by omega))⟩), fun s hs ↦ ?_⟩
  obtain ⟨p, hp0, hp8, hb, hnwp⟩ := hnm s hs
  have e8 : hp i + BitVec.ofNat 64 (40 * j) + 24#64 + 8#64 =
      hp i + BitVec.ofNat 64 (40 * j) + 32#64 := add_add_ofNat _ 24 8
  refine ⟨p, hp0.of_agree fun k hk ↦
      hag _ (.inr ⟨i, hi, .inl (inRange_field2 (hp i) (o2 := 24) (by omega))⟩), ?_,
    BytesAt.of_same hb fun k hk ↦ hag _ (.inr ⟨i, hi, .inr ⟨j, hj, p.toNat, s.utf8ByteSize, hp0,
      e8 ▸ hp8, by rw [hs]; rfl, ?_⟩⟩), hnwp⟩
  · rw [e8] at hp8 ⊢
    exact hp8.of_agree fun k hk ↦
      hag _ (.inr ⟨i, hi, .inl (inRange_field2 (hp i) (o2 := 32) (by omega))⟩)
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inRange_of_lt p (by rw [← utf8_length]; exact hk)

/-- **The closure's constants under memory that agrees on them.** -/
theorem planConsts_of_agree [Kraken.Labels] {d d' : DataMem} (h : PlanConsts d)
    (hag : ∀ q, InRegions planConstRegions q → d'.get? q = d.get? q) : PlanConsts d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hr : ∀ r ∈ planConstRegions, ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ hag _ ⟨r, hr, inRange_of_lt r.1 hi⟩
  refine ⟨h1.of_agree fun i hi ↦ hr _ List.mem_cons_self i (by dsimp only; omega),
    BytesAt.of_same h2 fun i hi ↦ ?_, BytesAt.of_same h3 fun i hi ↦ ?_, h4, fun p hp ↦ ?_⟩
  · rw [List.length_replicate] at hi
    exact hag _ ⟨_, List.mem_cons_self, inRange_field _ (o := 8) (by omega)⟩
  · rw [List.length_replicate] at hi
    exact hr _ (List.mem_cons_of_mem _ List.mem_cons_self) i hi
  · refine ⟨BytesAt.of_same (h5 p hp).1 fun i hi ↦ ?_, (h5 p hp).2⟩
    simp only [strPools, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hr ((Kraken.label! nextPoolLabel).toBitVec, 16) (by simp [planConstRegions]) i
        (by simpa using hi)
    · exact hr ((Kraken.label! ".LCPI273_0").toBitVec, 16) (by simp [planConstRegions]) i
        (by simpa using hi)

/-! ## From the head to a call -/

section
variable [Kraken.Labels] {K : DispSite} {cx : DispCtx} {σc : RtState}
  {lines : Nat → BitVec 64 × Nat} {Nm : BitVec 64 → Prop} {e : PlanEnv} {ls : List (List RHint × Nat)}
  {hp : Nat → BitVec 64} {n : Nat} {d : MachineData} {sl : List (Nat × Nat × DVal)}
  {m : MachineData} {S : Nat}

omit [Kraken.Labels] in
/-- A byte of the callee's stack at a call from region `0`'s `8` is below region `0`'s `16`. -/
theorem scratchRet_low (hf : FrameOk K cx) (hsp : rspOf m = cx.base + 8#64) (hS : S + 8 ≤ cx.S)
    {q : BitVec 64} (hq : scratchRet m S q) : q.toNat < cx.base.toNat + 16 := by
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hbase : (cx.base + 8#64).toNat = cx.base.toNat + 8 := hf.base_add (o := 8) (by omega)
  have e1 : (cx.base + 8#64 - BitVec.ofNat 64 S).toNat = cx.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbase]
    omega
  unfold scratchRet at hq
  rw [hsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
  omega

/-- A byte off the call's stack and the bytes the dispatch writes is the head's after the
publication. -/
theorem keep_same (hf : FrameOk K cx) (hk : PubKeep K cx sl d m.dmem) {q : BitVec 64}
    (hs : ¬ K.Stk cx q) (hx : ¬ cx.X.Fixed d.dmem q) : m.dmem.get? q = d.dmem.get? q := by
  refine hk.same q ?_
  rintro (h | h | h | h)
  · exact hx (.inr (.inl (by rw [h]; exact inRange_self _)))
  · exact hs (hf.frame_stk h)
  · exact hx (.inl h)
  · exact hs (hf.out_stack h).1

/-- **A byte the dispatch may write is no GOT slot's**: it is in no scratch's cell. -/
theorem PlanHead.gotFixed (h : PlanHead K cx σc lines Nm e ls hp n d) (hI : HeadInv K cx σc lines d)
    {q : BitVec 64} (hx : cx.X.Fixed d.dmem q) : GotApart q 1 :=
  (hI.own q (DispPool.shared_of_fixed hx)).2 fun i hi hin ↦ (h.cells i hi q hin).2 hx

/-- **What either call takes of memory and the runtime**, after the publication: `PlanMem` with `S`
bytes of stack at a call from region `0`'s `8`. -/
theorem PlanHead.mem (h : PlanHead K cx σc lines Nm e ls hp n d) (hI : HeadInv K cx σc lines d)
    (hk : PubKeep K cx sl d m.dmem) (hsp : rspOf m = cx.base + 8#64) (hS : S + 8 ≤ cx.S) :
    PlanMem cx.rt S cx.X.T cx.X.tbs cx.X.off Nm e ls hp n σc lines m := by
  have hf := hI.fr
  have hstk : ∀ q, scratchRet m S q → K.Stk cx q := fun q hq ↦ scratchRet_stk hf hsp hS hq
  have hsame : ∀ q, ¬ K.Stk cx q → ¬ cx.X.Shared lines d.dmem q →
      m.dmem.get? q = d.dmem.get? q := fun q h1 h2 ↦
    keep_same hf hk h1 fun hx ↦ h2 (DispPool.shared_of_fixed hx)
  have hoff := fun q hq ↦ hsame q (h.off q hq).2.1 (h.off q hq).2.2.1
  have hrd : ∀ q, PlanReads m.dmem e ls hp q → PlanReads d.dmem e ls hp q := fun q hq ↦
    planReads_of_agree (fun q hq ↦ hoff q (.inr (.inl hq))) hq
  have hwS : ∀ q, (∃ w ∈ e.words, InRange w.1 8 q) →
      InRange cx.base K.fsz q ∧ ¬ DispW K cx d q := by
    rintro q ⟨w, hw, hq⟩
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact (h.words w hw).2.2 i hi
  refine ⟨⟨stackOk_of hf hsp hS fun q hq ↦ hk.kept q (hI.stkMapped q hq), ?_, ?_,
      fun q hq ↦ hI.stkOwn q (hstk q hq), ?_, fun l hl i hi hq ↦ hI.stkGot l hl i hi (hstk _ hq)⟩,
    h.nLt, h.tasks, fun w hw ↦ ⟨?_, (h.words w hw).2.1⟩,
    listsAt_of_agree h.lists fun q hq ↦ hoff q (.inr (.inl hq)), h.count,
    planConsts_of_agree h.consts fun q hq ↦ hoff q (.inr (.inr hq)), h.constsDisj,
    ⟨fun i hi ↦ hk.kept _ (h.slots.1 i hi), h.slots.2⟩,
    fun q hq ↦ hk.kept q (h.reads q (hrd q hq)),
    fun q hq ↦ h.names q (hq.of_agree fun i hi q hq ↦ hoff q (.inr (.inl (.inr ⟨i, hi, .inl hq⟩)))),
    ?_, ?_, fun i hi ↦ ?_, fun i hi q hq ↦
      ⟨fun hs ↦ (h.cells i hi q hq).1 (hstk q hs), fun hs ↦ (h.off q (.inl hs)).2.2.2.2 i hi hq⟩⟩
  · exact cx.rt.inv_frame σc _ _ hI.rt.1 fun q hq ↦
      hsame q (fun hs ↦ hI.stkOwn q hs hq) fun hs ↦ (hI.own q hs).1 hq
  · exact LiveApart.of_kept hI.rt.2.1 hk.kept
  · refine GotSlots.of_sameOutside (W := fun q ↦ K.Stk cx q ∨ cx.X.Fixed d.dmem q) hI.rt.2.2
      (fun q hq ↦ keep_same hf hk (fun hs ↦ hq (.inl hs)) fun hs ↦ hq (.inr hs)) ?_
    rintro l hl i hi (hs | hs)
    · exact hI.stkGot l hl i hi hs
    · exact h.gotFixed hI hs l hl i hi (inRange_self _)
  · exact (h.words w hw).1.of_agree fun i hi ↦
      hk.frame _ ((h.words w hw).2.2 i hi).2 ((h.words w hw).2.2 i hi).1
  · have hall : ∀ q, e.Slots 0 n q ∨ PlanReads d.dmem e ls hp q ∨ InRegions planConstRegions q →
        ¬ σc.own q ∧ ¬ scratchRet m S q := fun q hq ↦
      ⟨(h.off q hq).1, fun hs ↦ (h.off q hq).2.1 (hstk q hs)⟩
    rintro q (hq | hq | hq | hq)
    · exact hall q (.inl hq)
    · exact hall q (.inr (.inl (hrd q hq)))
    · exact hall q (.inr (.inr hq))
    · obtain ⟨hfr, hnd⟩ := hwS q hq
      refine ⟨hI.stkOwn q (hf.frame_stk hfr), fun hs ↦ hnd (.inr (.inl ?_))⟩
      have h1 := scratchRet_low hf hsp hS hs
      have := hf.top; have := hf.f16
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hfr ⊢
      omega
  · intro q hq
    exact ⟨fun hr ↦ (h.slotsApart q hq).1 (hrd q hr), (h.slotsApart q hq).2, fun hw ↦
      (h.off q (.inl hq)).2.1 (hf.frame_stk (hwS q hw).1)⟩
  · obtain ⟨hsc, hl, hdis, hcell, htb, htw, hoff'⟩ := hI.tls i hi
    exact ⟨hsc.of_sameOutside hk.kept
      (R := fun q ↦ ¬ InRange (scratchCell (cx.X.tbs i) cx.X.off) scratchCellBytes q)
      (fun q hq ↦ keep_same hf hk (h.cells i hi q (Classical.not_not.mp hq)).1
        (h.cells i hi q (Classical.not_not.mp hq)).2)
      fun j hj _ hn ↦ hn (inRange_of_lt _ hj), hl, hdis, hcell, htb,
      fun p hp ↦ ⟨hk.kept p (htw p hp).1, (htw p hp).2⟩, hoff'⟩

/-- A byte of the call's stack is off the runtime's state. -/
theorem PlanHead.stk_offRt (h : PlanHead K cx σc lines Nm e ls hp n d) (hI : HeadInv K cx σc lines d)
    {q : BitVec 64} (hq : K.Stk cx q) : OffRt σc cx.X.T cx.X.tbs cx.X.off lines q := by
  refine ⟨hI.stkOwn q hq, fun l hl i hi hin ↦ hI.stkGot l hl i hi ?_, fun i hi hin ↦ ?_⟩
  · have e1 : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
    rw [e1]
    exact hq
  · rcases hin with hin | hin
    · exact (h.cells i hi q hin).1 hq
    · exact hI.stackX q hq (.inl (.inr (.inr ⟨i, hi, hin⟩)))

end

section
variable [Host] {K : DispSite} {k : Nat} {cx : DispCtx} {σc : RtState}
  {lines : Nat → BitVec 64 × Nat} {Nm : BitVec 64 → Prop} {e : PlanEnv} {ls : List (List RHint × Nat)}
  {hp : Nat → BitVec 64} {n Sd : Nat} {d : MachineData} {st : MachineState}

/-- **What `drain` takes beyond `DrainPre`**, at its entry (`eo_disp`'s `hpreD`). -/
theorem PlanHead.drainIn (h : PlanHead K cx σc lines Nm e ls hp n d) (hI : HeadInv K cx σc lines d)
    (hSd : Sd + drainFrame + 8 ≤ cx.S) (hD : AtDrain K k cx n Sd d st) :
    PlanDrainIn cx.rt Sd cx.X.T cx.X.tbs cx.X.off cx.X.cell Nm e ls hp n σc lines st.data := by
  have hf := hI.fr
  have hrd : ∀ q, PlanReads st.data.dmem e ls hp q → PlanReads d.dmem e ls hp q := fun q hq ↦
    planReads_of_agree (fun q hq ↦ keep_same hf hD.keep (h.off q (.inr (.inl hq))).2.1 fun hx ↦
      (h.off q (.inr (.inl hq))).2.2.1 (DispPool.shared_of_fixed hx)) hq
  -- a byte of the job is one the head's facts cover or the frame's
  have hcase : ∀ q, PlanBytes e ls hp n st.data.dmem q →
      (e.Slots 0 n q ∨ PlanReads d.dmem e ls hp q ∨ InRegions planConstRegions q) ∨ K.Stk cx q := by
    rintro q (hq | hq | hq | ⟨w, hw, hq⟩)
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl (hrd q hq)))
    · exact .inl (.inr (.inr hq))
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact .inr (hf.frame_stk ((h.words w hw).2.2 i hi).1)
  refine ⟨h.mem hI hD.keep hD.rsp hSd, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq
    · rcases hcase q hq with hq | hq
      · obtain ⟨h1, -, h3, h4, h5⟩ := h.off q hq
        exact ⟨h1, h4, fun i hi hin ↦ hin.elim (h5 i hi) fun hin ↦
          h3 (.inl (.inr (.inr ⟨i, hi, hin⟩)))⟩
      · exact h.stk_offRt hI hq
    · exact h.stk_offRt hI (scratchRet_stk hf hD.rsp hSd hq)
  · have hx : cx.X.Fixed d.dmem q := by
      rcases hq with hq | hq
      · rw [hD.rdi] at hq
        exact .inl ⟨hD.T2, hD.T2, .inl hq⟩
      · exact .inr (.inr (.inr (.inr hq)))
    have hs : cx.X.Shared lines d.dmem q := DispPool.shared_of_fixed hx
    refine ⟨⟨(hI.own q hs).1, h.gotFixed hI hx, fun i hi hin ↦ ?_⟩, fun hb ↦ ?_, fun hb ↦
      hI.stackX q (scratchRet_stk hf hD.rsp hSd hb) hs⟩
    · rcases hin with hin | hin
      · exact (h.cells i hi q hin).2 hx
      · exact hI.linesApart i hi q hin hx
    · rcases hcase q hb with hq' | hq'
      · exact (h.off q hq').2.2.1 hs
      · exact hI.stackX q hq' hs

end

end

end ProverX64V3Clmul.Pool.PlanJob
