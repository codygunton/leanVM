module

public import ProverX64V3Clmul.Ntt.Transform.ValHoReady
public import ProverAsm.Contract.Commit.SinkRealized

/-!
# The hand-over's trampoline: the sink's part from the sink's realization with its frames

The facts of the sink's part of the hand-over's trampoline (`TrampSinkPart`), for the closure's own code `Call.hoOwn`
and every sink whose code realizes its claims' steps with the frames of `SinkCodeStepsIn`
(`Contract/Commit/SinkRealized.lean`):

- `Call.hoOwn_carry` from `segRt`: the envelope holds after the segment (`EnvAt.link`, from the segment's `RtLink` and the model's
  `placed` steps); the closure's frame, the private bytes of the other claims and the claim's later blocks are kept;
- `Call.hoOwn_stableCall` from `stableAt`: the envelope at the new memory gives the call's precondition there
  (`Call.hoOwn_callAtM`), the rows being the model's;
- `Call.hoOwn_exclCall`, `Call.hoOwn_accCall` from `rdIn` and `wrIn'`: the job's bytes, the rows and the GOT slots are
  off the claims' stacks and off the pool's counter.

A claim's facts (`Call.HoCl`) put its stack in `drain`'s scratch stack, where the stacks of two claims always overlap.
So the statements ask nothing of the two stacks but at one byte: `hoOwn_exclCall` at a byte that is not on both, and
`hoOwn_carry` keeps the private bytes that are off the claim's own stack. `StacksApart` would make them vacuous.

The premise `hPl` puts the model's new heap blocks (`Place`) in the memory that the runtime could change at `drain`'s
entry, which `drain`'s post leaves unstated, or gives a heap that is not empty there, so that no step allocates.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverAsm.Contract.Commit.SinkRealized
open ProverX64V3Clmul.Runtime.StepsKit
open ProverX64V3Clmul.Ntt.HandOver (CallW)

@[expose] public section

/-! ## The call's precondition at another memory -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {sink : Sink} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {f : Nat} {xs : List K}

/-- **The call's precondition at another memory and runtime state**: the call's registers as at `m`, the memory `M'`
holding the rows, its stack mapped, the runtime at `σ₁` with the heap live and off the stack, the rows and `J`. -/
theorem sinkCallAt_move {σ σ₁ : RtState} {m : MachineData} (hc : SinkCallAt rt S sink J H σ f xs m) {M' : DataMem}
    (hstk : ∀ q, scratchRet m S q → (M'.get? q).isSome ∧ ¬ σ₁.own q) (hrt : RtAt rt σ₁ M')
    (hks : KsAt M' (reg m .rdx) xs) (hJ : ∀ q, J q → ¬ σ₁.own q) (hl : ∀ b ∈ H M', b ∈ σ₁.live)
    (hrow : ∀ i < 8 * xs.length, ¬ σ₁.own (off (reg m .rdx) i) ∧ ¬ HeapAt H M' (off (reg m .rdx) i))
    (hHS : ∀ q, HeapAt H M' q → ¬ scratchRet m S q) :
    SinkCallAt rt S sink J H σ₁ f xs { m with dmem := M' } := by
  obtain ⟨⟨hso, -, -, -, -, hgo⟩, hdi, hsi, hcx, -, hdf, hal, hsJ, hJo, -, hoff, -, hrgot, hrJ, -, -⟩ := hc
  exact ⟨⟨⟨hso.1, hso.2.1, fun i hi ↦ (hstk _ (HandOver.inRange_add' hi)).1⟩, hrt.1, hrt.2.1,
      fun q hq ↦ (hstk q hq).2, hrt.2.2, hgo⟩,
    hdi, hsi, hcx, hks, hdf, hal, hsJ, fun q hq ↦ ⟨hJ q hq, (hJo q hq).2⟩, hl, hoff, fun i hi ↦ (hrow i hi).1, hrgot,
    hrJ, fun i hi b hb hin ↦ (hrow i hi).2 ⟨b, hb, hin⟩, fun b hb q hin hq ↦ hHS q ⟨b, hb, hin⟩ hq⟩

end

/-! ## The model's steps of a segment -/

section
variable {Loc : Type} {J Place : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **A run of a claim's steps** writes only `J` and its result's heap, keeps the heap's bytes, and puts new ones only
in `Place` and only while the heap is empty, as each step does. -/
theorem placed_run {c : Claim} : ∀ (fs : List (DataMem × Loc → DataMem × Loc)),
    (∀ f ∈ fs, ∀ s : DataMem × Loc, SameOutside s.1 (f s).1 (fun p ↦ J p ∨ HeapAt H (f s).1 p) ∧
      (∀ p, HeapAt H s.1 p → HeapAt H (f s).1 p) ∧
        ∀ p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ (Place p ∧ ∀ p', ¬ HeapAt H s.1 p')) →
    ∀ s : DataMem × (Claim → Loc),
      SameOutside s.1 (runSteps (fs.map (liftStep c)) s).1
          (fun p ↦ J p ∨ HeapAt H (runSteps (fs.map (liftStep c)) s).1 p) ∧
        (∀ p, HeapAt H s.1 p → HeapAt H (runSteps (fs.map (liftStep c)) s).1 p) ∧
        ∀ p, HeapAt H (runSteps (fs.map (liftStep c)) s).1 p → HeapAt H s.1 p ∨ (Place p ∧ ∀ p', ¬ HeapAt H s.1 p')
  | [], _, _ => ⟨fun _ _ ↦ rfl, fun _ h ↦ h, fun _ h ↦ .inl h⟩
  | f :: fs, hf, s => by
    obtain ⟨h1, h2, h3⟩ := hf f List.mem_cons_self (s.1, s.2 c)
    obtain ⟨k1, k2, k3⟩ := placed_run (c := c) fs (fun g hg ↦ hf g (List.mem_cons_of_mem _ hg)) (liftStep c f s)
    simp only [List.map_cons, runSteps]
    refine ⟨fun p hp ↦ (k1 p hp).trans (h1 p fun h ↦ hp (h.imp_right (k2 p))), fun p hp ↦ k2 p (h2 p hp),
      fun p hp ↦ (k3 p hp).elim (h3 p) fun ⟨h, hn⟩ ↦ .inr ⟨h, fun p' hp' ↦ hn p' (h2 p' hp')⟩⟩

end

/-! ## The envelope across a segment of the sink's code -/

section
variable [Kraken.Labels] {rt : Runtime} {S Ss T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}
  {Js Free Place : BitVec 64 → Prop} {j : SinkJob} {Loc : Type}

omit [Kraken.Labels] in
/-- Memory that stays mapped: a byte unmapped after is unmapped before. -/
theorem isNone_of_kept {M M' : DataMem} (hk : Kept M M') {q : BitVec 64} (h : (M'.get? q).isNone) :
    (M.get? q).isNone := by
  cases e : M.get? q with
  | none => rfl
  | some v =>
    have := hk q (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Kraken.Labels] in
/-- A byte of a live block is mapped and not the runtime's. -/
theorem live_off {σ' : RtState} {M : DataMem} (h : LiveApart σ' M) {b : BitVec 64 × Nat} (hb : b ∈ σ'.live)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ (σ'.own q ∨ (M.get? q).isNone) := by
  obtain ⟨e, hi⟩ := HandOver.inRange_base hq
  rintro (ho | hn)
  · exact h.1 b hb _ hi (by rw [e]; exact ho)
  · have := (h.2.2 b hb).1 _ hi
    rw [e, Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **The envelope holds after a segment of the sink's code**: from the envelope at `σ₀` and `lines'` with the memory
`M` and the model's state `s`, the segment's link to `σ₁` and `M'` (`RtLink`, the call entered at `m1`, its stack inside
`drain`'s scratch stack), and the model's steps to `s'` (`placed_run`), the new blocks of the model's heap in memory
that the runtime could change at `drain`'s entry, unless the heap was not empty there. The scratches are untouched. -/
theorem _root_.ProverX64V3Clmul.Runtime.StepsKit.EnvAt.link {σ₀ σ₁ : RtState}
    {lines' : Nat → BitVec 64 × Nat} {M M' : DataMem}
    {s s' : DataMem × (Claim → Loc)} {m1 : MachineData}
    (he : EnvAt rt S T tbs off σ lines H m Js Free j σ₀ lines' M s) (hl : RtLink rt Ss Js H m1 σ₀ σ₁ M M')
    (hJ : ∀ q, Js q → OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome)
    (hoff : ∀ q, scratch m (S + drainFrame) q ∨ Ctr m q → OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome)
    (hsc : ∀ q, scratchRet m1 Ss q → scratch m (S + drainFrame) q)
    (hm1 : SameOutside s.1 s'.1 (fun q ↦ Js q ∨ HeapAt H s'.1 q))
    (hm2 : ∀ q, HeapAt H s'.1 q → HeapAt H s.1 q ∨ (Place q ∧ ∀ q', ¬ HeapAt H s.1 q'))
    (hm3 : ∀ q, HeapAt H s.1 q → HeapAt H s'.1 q)
    (hPl : ∀ q, Place q → RtMem σ T lines m.dmem q ∨ ∃ q', HeapAt H m.dmem q') :
    EnvAt rt S T tbs off σ lines H m Js Free j σ₁ lines' M' s' := by
  obtain ⟨⟨hrt, htls⟩, h3, h4, h5, h6⟩ := and_assoc.mpr he.rtStep
  -- the runtime's memory and the unmapped at `σ₀` is of the memory the runtime could change at the entry
  have rtm : ∀ q, σ₀.own q ∨ (M.get? q).isNone → RtMem σ T lines m.dmem q := fun q h ↦
    h.elim (h5 q) fun h ↦ .inr (.inl (isNone_of_kept he.kept h))
  have offb : ∀ q, OffRt σ T tbs off lines q → (m.dmem.get? q).isSome → ¬ (σ₀.own q ∨ (M.get? q).isNone) := by
    rintro q h1 h2 (h | h)
    · exact he.not_own h1 h2 h
    · have := he.kept q h2
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  -- the workers' scratches are off that memory
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      ¬ (σ₀.own q ∨ (M.get? q).isNone) := by
    rintro i hi q hq (h | h)
    · exact ((htls i hi).2.2.2 q hq).1 h
    · obtain ⟨e, hk⟩ := HandOver.inRange_base hq
      have := (htls i hi).1.2.2.2.2.2.2.2.2.1 _ hk
      rw [e, Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hline : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      ¬ (σ₀.own q ∨ (M.get? q).isNone) := fun i hi q hq ↦
    live_off hrt.2.1 ((htls i hi).2.1 (Nat.pos_of_ne_zero fun h ↦ by
      have hq' : (q - (lines' i).1).toNat < lineBytes * (lines' i).2 := hq
      rw [h] at hq'
      exact Nat.not_lt_zero _ hq')) hq
  -- the bytes of the new heap: off the runtime and the scratches
  have hheap : JobHeap σ₁ T tbs off lines' H M' := by
    intro b hb
    refine ⟨hl.live b hb, fun q hq ↦ ⟨fun h ↦ live_off hl.rtAt.2.1 (hl.live b hb) hq (.inl h), fun l hla i hi h ↦ ?_,
      fun i hi h ↦ ?_⟩⟩
    · refine hl.rtAt.2.2.2.1 b (hl.live b hb) l hla i hi ?_
      have e : gotAddr l + BitVec.ofNat 64 i = q := by
        obtain ⟨e, hk⟩ := HandOver.inRange_base h
        rw [← e, show (gotAddr l + BitVec.ofNat 64 i - q).toNat = 0 by omega]
        simp
      rw [e]
      exact hq
    · by_cases h0 : b ∈ σ₀.live
      · exact ((he.heap b ((hl.old b hb).resolve_right fun h ↦ h h0)).2 q hq).2.2 i hi h
      · have hn := (hl.born b (hl.live b hb) h0).2 q hq
        exact h.elim (fun h ↦ hcell i hi q h hn) fun h ↦ hline i hi q h hn
  -- a byte of the new heap: a byte of the old one, or of the runtime's memory at `σ₀`
  have hsplit : ∀ q, HeapAt H M' q → HeapAt H M q ∨ σ₀.own q ∨ (M.get? q).isNone := fun q ⟨b, hb, hq⟩ ↦ by
    by_cases h0 : b ∈ σ₀.live
    · exact .inl ⟨b, (hl.old b hb).resolve_right fun h ↦ h h0, hq⟩
    · exact .inr ((hl.born b (hl.live b hb) h0).2 q hq)
  have hmono : ∀ q, JobByte Js H M q → JobByte Js H M' q := fun q h ↦
    h.imp_right fun ⟨b, hb, hq⟩ ↦ ⟨b, hl.mono b hb, hq⟩
  -- a block new since the entry was new at `σ₀`, or is in the new heap
  have hnew : ∀ q, NewLive σ σ₁ T lines lines' q → NewLive σ σ₀ T lines lines' q ∨ JobByte Js H M' q :=
    fun q ⟨b, hb, h1, h2, hq⟩ ↦ by
      by_cases h0 : b ∈ σ₀.live
      · exact .inl ⟨b, h0, h1, h2, hq⟩
      · exact .inr (.inr ⟨b, (hl.born b hb h0).1, hq⟩)
  have hnewJ : ∀ q, NewLive σ σ₀ T lines lines' q → JobByte Js H M q := fun q ⟨b, hb, h1, h2, hq⟩ ↦
    (he.newIn b hb h1).elim (fun h ↦ .inr ⟨b, h, hq⟩) fun ⟨i, hi, e⟩ ↦ absurd e (h2 i hi)
  have hG : ∀ q, DrainG S T σ lines m Free σ₀ lines' q → JobByte Js H M' q ∨ DrainG S T σ lines m Free σ₁ lines' q := by
    rintro q (h | h | h | ⟨h, hn⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · by_cases hn' : NewLive σ σ₁ T lines lines' q
      · exact .inl ((hnew q hn').resolve_left hn)
      · exact .inr (.inr (.inr (.inr ⟨h, hn'⟩)))
  have hmodel : ∀ q, HeapAt H s'.1 q → JobByte Js H M' q ∨ DrainG S T σ lines m Free σ₁ lines' q := fun q hq ↦ by
    rcases hm2 q hq with h | ⟨h, hne⟩
    · exact (he.model q h).elim (fun h ↦ .inl (hmono q h)) (hG q)
    · by_cases hn : NewLive σ σ₁ T lines lines' q
      · exact .inl ((hnew q hn).elim (fun h ↦ hmono q (hnewJ q h)) id)
      · exact .inr (.inr (.inr (.inr ⟨(hPl q h).resolve_right fun ⟨q', h'⟩ ↦ hne q' (he.grow q' h'), hn⟩)))
  refine ⟨⟨hl.rtAt, fun i hi ↦ ⟨ScratchAt.of_sameOutside (htls i hi).1 hl.kept hl.same fun k hk _ h ↦ ?_,
      fun h ↦ hl.keeps _ ((htls i hi).2.1 h), (htls i hi).2.2.1, fun q hq ↦ ⟨fun h ↦ hcell i hi q hq (hl.own q h),
        ((htls i hi).2.2.2 q hq).2⟩⟩, h3, fun b hb hn ↦ hl.keeps b (h4 b hb hn), fun q h ↦ rtm q (hl.own q h),
      fun b hb hn q hq ↦ ?_⟩, hheap, fun q hq ↦ ?_, fun q hq hg ↦ ?_, hmodel, fun q hq hs ↦ ?_,
    fun q hq ↦ hl.kept q (he.kept q hq), fun b hb ↦ ?_, fun b hb h ↦ ?_, fun q hq ↦ hm3 q (he.grow q hq)⟩
  · -- a byte of a cell is none of the segment's writes
    have hin : InRange (scratchCell (tbs i) off) scratchCellBytes (scratchCell (tbs i) off + BitVec.ofNat 64 k) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) hk
    rcases h with h | h | h | h
    · exact (hJ _ h).1.2.2 i hi (.inl hin)
    · exact (hoff _ (.inl (hsc _ h))).1.2.2 i hi (.inl hin)
    · obtain ⟨b, hb, hq⟩ := h
      exact ((hheap b hb).2 _ hq).2.2 i hi (.inl hin)
    · exact hcell i hi _ hin h
  · by_cases h0 : b ∈ σ₀.live
    · exact h6 b h0 hn q hq
    · exact rtm q ((hl.born b hb h0).2 q hq)
  · rcases hq with h | h | ⟨i, hi, -⟩
    · exact he.fresh q ((hl.own q h).imp_right .inl)
    · exact he.fresh q (.inr (.inl (isNone_of_kept hl.kept h)))
    · exact absurd hi (Nat.not_lt_zero i)
  · -- memory off the job's bytes and `drain`'s frame is the model's
    have hnr : ¬ (σ₀.own q ∨ (M.get? q).isNone) := fun h ↦ by
      have hn : NewLive σ σ₁ T lines lines' q :=
        Classical.byContradiction fun hn ↦ hg (.inr (.inr (.inr ⟨rtm q h, hn⟩)))
      exact hq ((hnew q hn).elim (fun h ↦ hmono q (hnewJ q h)) id)
    have hns : ¬ scratchRet m1 Ss q := fun h ↦ hg (.inl (hsc q h))
    have e1 : M'.get? q = M.get? q := hl.same q fun h ↦
      h.elim (fun h ↦ hq (.inl h)) fun h ↦ h.elim hns fun h ↦ h.elim (fun h ↦ hq (.inr h)) hnr
    have e2 := he.agree q (fun h ↦ hq (hmono q h)) fun h ↦ (hG q h).elim hq hg
    have e3 : s'.1.get? q = s.1.get? q := hm1 q fun h ↦
      h.elim (fun h ↦ hq (.inl h)) fun h ↦ (hmodel q h).elim hq hg
    rw [e1, e2, e3]
  · rcases hq with h | h
    · exact he.pool q (.inl h) hs
    · rcases hsplit q h with h | h
      · exact he.pool q (.inr h) hs
      · exact offb q (hoff q hs).1 (hoff q hs).2 h
  · -- `HeapOk`
    rcases hl.old b hb with h | h
    · exact he.ok b h
    · by_cases h0 : b ∈ σ.live
      · refine .inr (.inr (Classical.byContradiction fun hn ↦ h (h4 b h0 fun i hi e ↦ hn ⟨i, hi, e⟩)))
      · exact .inr (.inl h0)
  · by_cases h0 : b ∈ σ₀.live
    · exact (he.newIn b h0 h).imp_left (hl.mono b)
    · exact .inl (hl.born b hb h0).1

end

/-! ## The hand-over's call -/

section
variable [Host] {c : Call} {Sd : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} {kH : Nat}
  {x : HoLinW} {Q : DataMem × (Claim → x.Loc) → Prop}

/-- **What `Own.Call` fixes of a call**: the walks' hypotheses, the claim's facts, the block below the claim's end, the
call's RSP and its rows' address and count. -/
theorem Call.hoCall_facts (hnf : c.plan.fusesRows = false) {cl : Claim} {m0 : MachineData} {i : Nat} {σ : RtState}
    {m1 : MachineData} (hc : (c.hoOwn Sd σc lines m kH x Q).Call cl m0 i σ m1) :
    (c.hoCC Sd σc lines cl m0).WOk ∧ FrameIn Sd m m0 ∧ c.HoCl Sd σc lines m cl m0 ∧ i < cl.stop ∧
      rspOf m1 = rspOf m0 - 32#64 ∧
      reg m1 .rdx = c.a.w + BitVec.ofNat 64 (8 * (i * (c.a.numNtts * 2 ^ c.kL))) := by
  obtain ⟨⟨hw, hF, -, mf, d, -, -, hla, hcw⟩, hcl, -⟩ := hc
  refine ⟨hw, hF, hcl, hla.hi, hcw.rsp, ?_⟩
  have h := hcw.rdx
  rw [← c.lr_kL hnf]
  exact h

/-- The call's stack is inside the claim's. -/
theorem Call.sink_stack (hSs : c.Ss + 32 ≤ Sd) {cl : Claim} {m0 m1 : MachineData}
    (hw : (c.hoCC Sd σc lines cl m0).WOk) (hrsp : rspOf m1 = rspOf m0 - 32#64) {q : BitVec 64}
    (hq : scratchRet m1 c.Ss q) : scratchRet m0 Sd q ∧ (rspOf m0).toNat - 32 - c.Ss ≤ q.toNat ∧
      q.toNat < (rspOf m0).toNat - 24 := by
  have hF : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
  have hS : Sd ≤ (rspOf m0).toNat := hw.S_le
  have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 32 := by rw [hrsp, hF]
  rw [HandOver.scratchRet_iff' (by rw [hr1]; omega) (by rw [hr1]; omega), hr1] at hq
  exact ⟨hw.scratchRet_iff.mpr (show (rspOf m0).toNat - Sd ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 by omega),
    by omega, by omega⟩

omit [Host] in
/-- A block's rows are `2^k · numNtts` words. -/
theorem length_blockRows (N st n k : Nat) (lane : Nat → Array K) (b : Nat) :
    (blockRows N st n k lane b).length = 2 ^ k * n := by simp [blockRows]

/-- **The call's rows are the window's**, one of the job's regions. -/
theorem Call.sink_rows (hnf : c.plan.fusesRows = false) {cl : Claim} {m0 m1 : MachineData} {i : Nat}
    (hw : (c.hoCC Sd σc lines cl m0).WOk) (hi : i < cl.stop)
    (hrdx : reg m1 .rdx = c.a.w + BitVec.ofNat 64 (8 * (i * (c.a.numNtts * 2 ^ c.kL)))) {q : BitVec 64}
    (hq : InRange (reg m1 .rdx) (8 * (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane
      (c.a.firstRow + i * 2 ^ c.kL)).length) q) : InRegions c.hoArgs.rs q := by
  rw [length_blockRows, hrdx] at hq
  obtain ⟨e, hj⟩ := HandOver.inRange_base hq
  have hlk : c.hoArgs.lr = c.kL := c.lr_kL hnf
  have hcount : i < c.hoN := Nat.lt_of_lt_of_le hi hw.stop_le
  have hlt : i * (c.a.numNtts * 2 ^ c.hoArgs.lr) + (2 ^ c.hoArgs.lr * c.a.numNtts - 1) <
      c.a.windowRows * c.a.numNtts := HandOver.HoArgs.rowIdx_lt (x := c.hoArgs) hw.dvdHeld hcount
    (show 2 ^ c.hoArgs.lr * c.a.numNtts - 1 < 2 ^ c.hoArgs.lr * c.a.numNtts by rw [hlk]; omega)
  rw [hlk] at hlt
  refine ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, Call.win_rs, ?_⟩
  show InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q
  rw [← e, Sym.addr_add]
  exact HandOver.inRange_add' (by omega)

/-- **The call's precondition at a memory of the run**: with the envelope there at `σ₁`, the memory related to the
model's state by the sink's representation and the guard in the model's memory, the call of block `i` meets its
precondition at `σ₁`, which could hand out only `Fresh` memory. -/
theorem Call.hoOwn_callAtM {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd) (hcomp : c.j.Composes c.J c.H)
    (hreads : HeapReads c.J c.H) (hg : c.HoGuard) (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p)
    (hD : c.HoDrainAt Sd σc lines m) (hRs : c.HoRsOff Sd σc lines m)
    (hJoff : ∀ q, c.J q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome)
    {cl : Claim} {m0 : MachineData} {i : Nat} {σ : RtState} {m1 : MachineData}
    (hc : (c.hoOwn Sd σc lines m kH x Q).Call cl m0 i σ m1) {σ₁ : RtState} {lines' : Nat → BitVec 64 × Nat}
    {M : DataMem} {s : DataMem × (Claim → x.Loc)}
    (he : EnvAt c.rt Sd c.T c.sc.tbs c.sc.off σc lines c.H m c.J c.cellsF c.j σ₁ lines' M s) (hr : w.Rep M s)
    (hG : c.hoG s.1) :
    CallAtM c.rt c.Ss c.a.sink c.j c.J c.H (c.a.firstRow + i * 2 ^ c.kL)
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) m1 σ₁ M := by
  obtain ⟨hw, hF, hcl, hi, hrsp, hrdx⟩ := c.hoCall_facts hnf hc
  have hlk : c.hoArgs.lr = c.kL := c.lr_kL hnf
  have hcount : i < c.hoN := Nat.lt_of_lt_of_le hi hw.stop_le
  have hag : ∀ q, InRegions c.hoArgs.rs q → M.get? q = s.1.get? q := fun q hq ↦
    c.rs_agree sk hcomp hreads hg hJrs hRs ⟨σ₁, lines', he⟩ hr hG hq
  have hwin : c.WinCode M := fun r hr l hl ↦
    (winBuf_congr (fun p hp ↦ hag p ⟨_, Call.win_rs, hp⟩) hr hl).trans (hG.2.1 r hr l hl)
  have hHoff := c.heapOff_rep sk hcomp hreads hg hr hG
  have hwmap : Mapped M c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := fun k hk ↦
    he.kept _ (hRs _ ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, Call.win_rs, HandOver.inRange_add' hk⟩).2.1
  have hks : KsAt M (reg m1 .rdx) (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane
      (c.a.firstRow + i * 2 ^ c.kL)) := by
    rw [← (c.handRows_code hnf hwin hcount : c.hoArgs.rows M i = _), hrdx, ← hlk]
    exact hoArgs_ksAt_rows hw.dvdHeld
      (hw.nw (winRegion c.a.w c.a.numNtts c.a.windowRows) Call.win_rs) hwmap hcount
  refine ⟨sinkCallAt_move hc.2.2 (fun q hq ↦ ?_) he.rtStep.1 hks (fun q hq ↦ he.not_own (hJoff q hq).1 (hJoff q hq).2)
    (fun b hb ↦ (he.heap b hb).1) (fun k hk ↦ ?_) (fun q hq hs ↦ ?_), he.fresh⟩
  · have h := hcl.2.1 q (c.sink_stack hSs hw hrsp hq).1
    have h2 := (hD.off q (.inl h.2.1)).2
    exact ⟨he.kept q h2, he.not_own h.1 h2⟩
  · have h := c.sink_rows hnf hw hi hrdx (HandOver.inRange_add' hk)
    exact ⟨he.not_own (hRs _ h).1 (hRs _ h).2.1, fun hh ↦ hHoff _ hh h⟩
  · exact he.pool q (.inr hq) (.inl (hcl.2.1 q (c.sink_stack hSs hw hrsp hs).1).2.1)

/-! ## The sets at a call -/

/-- A byte of one of the runtime's GOT slots is off no byte that is `OffRt`. -/
theorem got_offRt {q : BitVec 64} (h : OffRt σc c.T c.sc.tbs c.sc.off lines q)
    (hq : ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) : False := by
  obtain ⟨l, hl, hin⟩ := hq
  obtain ⟨e, hk⟩ := HandOver.inRange_base hin
  exact HandOver.GotApart.ne h.2.1 l hl _ hk e

variable {w : SinkW x.Loc} {Place Wj : BitVec 64 → Prop}

/-- **What a claim may write at one of its points** is on its stack, or, at a call, one of the job's bytes. -/
theorem Call.hoOwn_wrP
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hWj : ∀ q, Wj q → c.J q) (hnf : c.plan.fusesRows = false)
    (hSs : c.Ss + 32 ≤ Sd) {cl : Claim} {m0 : MachineData} {p : Pt}
    {st : MachineState} {s : DataMem × (Claim → x.Loc)} {q : BitVec 64}
    (ha : AtP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p st s)
    (hq : WrP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p s q) :
    (c.hoCC Sd σc lines cl m0).WOk ∧ c.HoCl Sd σc lines m cl m0 ∧
      (scratchRet m0 Sd q ∨ ((∃ i b, p = .call i b) ∧ c.J q)) := by
  cases p with
  | ret => exact hq.elim
  | own i =>
    have hw := ha.1.1.2.1
    obtain ⟨e, hi⟩ := HandOver.inRange_base hq.1
    exact ⟨hw, ha.1.1.1.1, .inl (by rw [← e]; exact hw.frame_stack hi)⟩
  | call i b =>
    obtain ⟨σ, m1, hc, hwr⟩ := hq
    obtain ⟨hw, -, hcl, -, hrsp, -⟩ := c.hoCall_facts hnf hc
    exact ⟨hw, hcl, (sk.wrIn' _ _ _ _ _ _ _ hwr).elim (fun h ↦ .inr ⟨⟨i, b, rfl⟩, hWj q h⟩) fun h ↦
      .inl (c.sink_stack hSs hw hrsp h).1⟩

/-- **What a claim may read at one of its points** is on its stack, in the job's regions, or, at a call, one of the
job's bytes or in one of the runtime's GOT slots. -/
theorem Call.hoOwn_rdP
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd) {cl : Claim} {m0 : MachineData} {p : Pt}
    {st : MachineState} {s : DataMem × (Claim → x.Loc)} {q : BitVec 64}
    (ha : AtP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p st s)
    (hq : RdP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p s q) :
    c.HoCl Sd σc lines m cl m0 ∧ (scratchRet m0 Sd q ∨ InRegions c.hoArgs.rs q ∨
      ((∃ i b, p = .call i b) ∧ c.J q) ∨ ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) := by
  cases p with
  | ret => exact hq.elim
  | own i =>
    have hw := ha.1.1.2.1
    refine ⟨ha.1.1.1.1, hq.1.elim (fun h ↦ ?_) fun h ↦ .inr (.inl h)⟩
    obtain ⟨e, hi⟩ := HandOver.inRange_base h
    exact .inl (by rw [← e]; exact hw.frame_stack hi)
  | call i b =>
    obtain ⟨σ, m1, hc, hrd⟩ := hq
    obtain ⟨hw, -, hcl, hi, hrsp, hrdx⟩ := c.hoCall_facts hnf hc
    refine ⟨hcl, ?_⟩
    rcases sk.rdIn _ _ _ _ _ _ _ hrd with h | h | h | h
    · exact .inr (.inr (.inl ⟨⟨i, b, rfl⟩, h⟩))
    · exact .inl (c.sink_stack hSs hw hrsp h).1
    · exact .inr (.inl (c.sink_rows hnf hw hi hrdx h))
    · exact .inr (.inr (.inr h))

/-- **`exclCall`**: a claim's writes at one of its points are none of a concurrent claim's reads or writes, but for two
calls on a byte of the job (`SinkCodeStepsOff.excl`). It takes that the byte is not on both claims' stacks (`hsa`), not
that the stacks are apart: at every byte off the claim's own stack it holds of any two claims, two placed at one stack
in `drain`'s scratch stack too, for which `StacksApart` is false. -/
theorem Call.hoOwn_exclCall
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hWj : ∀ q, Wj q → c.J q) (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p)
    {cl cl' : Claim} {m0 m0' : MachineData} {p p' : Pt} {st st' : MachineState} {s : DataMem × (Claim → x.Loc)}
    {q : BitVec 64} (hsa : scratchRet m0 Sd q → ¬ scratchRet m0' Sd q)
    (ha : AtP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p st s)
    (ha' : AtP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' st' s)
    (hw : WrP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p s q)
    (hj : ¬ ((∃ i b, p = .call i b) ∧ (∃ i b, p' = .call i b) ∧ JobByte c.J c.H s.1 q)) :
    ¬ RdP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' s q ∧
      ¬ WrP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' s q := by
  obtain ⟨hok, hcl, hq⟩ := c.hoOwn_wrP sk hWj hnf hSs ha hw
  have hrd : ¬ RdP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' s q := fun hr ↦ by
    obtain ⟨hcl', hr⟩ := c.hoOwn_rdP sk hnf hSs ha' hr
    rcases hq with hs | ⟨hp, hJ⟩
    · rcases hr with h | h | ⟨-, h⟩ | h
      · exact hsa hs h
      · exact hok.stackRs q hs h
      · exact (hcl.2.1 q hs).2.2.2 (.inr h)
      · exact got_offRt (hcl.2.1 q hs).1 h
    · rcases hr with h | h | ⟨hp', h⟩ | ⟨l, hl, hin⟩
      · exact (hcl'.2.1 q h).2.2.2 (.inr hJ)
      · exact hJrs q h hJ
      · exact hj ⟨hp, hp', .inl hJ⟩
      · obtain ⟨i, b, rfl⟩ := hp
        obtain ⟨σ, m1, hc, -⟩ := hw
        obtain ⟨e, hk⟩ := HandOver.inRange_base hin
        exact (hc.2.2.2.2.2.2.2.2.2.2.1 q hJ).2 l hl _ hk (by rw [e]; simp [InRange])
  refine ⟨hrd, fun hw' ↦ ?_⟩
  obtain ⟨-, hcl', hq'⟩ := c.hoOwn_wrP sk hWj hnf hSs ha' hw'
  rcases hq with hs | ⟨hp, hJ⟩
  · rcases hq' with h | ⟨-, h⟩
    · exact hsa hs h
    · exact (hcl.2.1 q hs).2.2.2 (.inr h)
  · rcases hq' with h | ⟨hp', -⟩
    · exact (hcl'.2.1 q h).2.2.2 (.inr hJ)
    · exact hj ⟨hp, hp', .inl hJ⟩

/-- **`accCall`**: a call accesses no byte of the pool's counter. -/
theorem Call.hoOwn_accCall
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hWj : ∀ q, Wj q → c.J q) (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd) (hD : c.HoDrainAt Sd σc lines m)
    (hRs : c.HoRsOff Sd σc lines m) {cl : Claim} {m0 : MachineData} {i b : Nat} {s : DataMem × (Claim → x.Loc)}
    {q : BitVec 64} (hq : RdP w (c.hoOwn Sd σc lines m kH x Q) cl m0 (.call i b) s q ∨
      WrP w (c.hoOwn Sd σc lines m kH x Q) cl m0 (.call i b) s q) : ¬ Ctr m q := by
  have hst : ∀ {m1 : MachineData}, (c.hoCC Sd σc lines cl m0).WOk → c.HoCl Sd σc lines m cl m0 →
      rspOf m1 = rspOf m0 - 32#64 → scratchRet m1 c.Ss q → ¬ Ctr m q := fun hw hcl hrsp h ↦
    (hcl.2.1 q (c.sink_stack hSs hw hrsp h).1).2.2.1
  intro hctr
  rcases hq with ⟨σ, m1, hc, h⟩ | ⟨σ, m1, hc, h⟩ <;> obtain ⟨hw, -, hcl, hi, hrsp, hrdx⟩ := c.hoCall_facts hnf hc
  · rcases sk.rdIn _ _ _ _ _ _ _ h with h | h | h | h
    · exact hD.pool q (.inl h) (.inr hctr)
    · exact hst hw hcl hrsp h hctr
    · exact (hRs q (c.sink_rows hnf hw hi hrdx h)).2.2.2.1 hctr
    · exact got_offRt (hD.off q (.inr hctr)).1 h
  · rcases sk.wrIn' _ _ _ _ _ _ _ h with h | h
    · exact hD.pool q (.inl (hWj q h)) (.inr hctr)
    · exact hst hw hcl hrsp h hctr

/-! ## The boundaries of a call -/

/-- A step of a call's segment is a step of its claim. -/
theorem mem_steps_of_seg
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At) {cl : Claim} {i b : Nat} (hi : cl.start ≤ i) (hi' : i < cl.stop)
    {f : DataMem × x.Loc → DataMem × x.Loc} (hf : f ∈ (w.segs cl i).getD b []) :
    f ∈ w.bsteps cl i ∧ f ∈ x.steps cl := by
  have h1 : f ∈ w.bsteps cl i := by
    rw [← sk.flat cl i]
    rw [List.getD_eq_getElem?_getD] at hf
    cases e : (w.segs cl i)[b]? with
    | none => rw [e] at hf; cases hf
    | some g =>
      rw [e] at hf
      exact List.mem_flatten.mpr ⟨g, List.mem_of_getElem? e, hf⟩
  refine ⟨h1, ?_⟩
  rw [sk.split cl]
  exact List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hi, by omega⟩, h1⟩

/-- **`carry`**: a segment of the sink's code (`SinkCodeStepsIn.segRt`) keeps the envelope and the run invariant, the
closure's frame, the claim's later blocks' readiness and, off the claim's own stack, every claim's private bytes. -/
theorem Call.hoOwn_carry
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd) (hQ : c.HoQ x Q) (hQO : c.HoQOwn Q w.bsteps)
    (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H) (hg : c.HoGuard)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hD : c.HoDrainAt Sd σc lines m) (hRs : c.HoRsOff Sd σc lines m)
    (hJoff : ∀ q, c.J q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome)
    (hPl : ∀ q, Place q → RtMem σc c.T lines m.dmem q ∨
      ∃ q', ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q')
    {cl : Claim} {m0 : MachineData} {i : Nat} {σ : RtState} {m1 : MachineData} {b : Nat} {st : MachineState}
    {s : DataMem × (Claim → x.Loc)} (hi : cl.start ≤ i) (hi' : i < cl.stop) (hb : b < (w.segs cl i).length)
    (hc : (c.hoOwn Sd σc lines m kH x Q).Call cl m0 i σ m1) (hat : w.At cl i σ m1 b st s)
    (hkf : (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i m1 st.data.dmem s)
    (he : (c.hoOwn Sd σc lines m kH x Q).E st.data.dmem s) :
    let s' := runSteps (((w.segs cl i).getD b []).map (liftStep cl)) s
    let P := fun st₂ : MachineState ↦ w.At cl i σ m1 (b + 1) st₂ s' ∧
      (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i m1 st₂.data.dmem s' ∧
      (c.hoOwn Sd σc lines m kH x Q).E st₂.data.dmem s' ∧
      ∀ cl' m0' q, (c.hoOwn Sd σc lines m kH x Q).Priv cl' m0' q → ¬ scratchRet m0 Sd q →
        st₂.data.dmem.get? q = st.data.dmem.get? q
    Eventually (SegStepIn Host.exe c.rt (w.Rd cl i σ m1 b s) (w.Wr cl i σ m1 b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < (w.segs cl i).length ∧ AtomicAt Host.exe (x.L st₁.data.dmem) st₁ ∧ step1 Host.exe st₁ P) ∨
        P st₁) st := by
  obtain ⟨⟨σ₀, lines', he⟩, hq⟩ := he
  obtain ⟨hkf, hready⟩ := hkf
  obtain ⟨hw, hF, hcl, -, hrsp, hrdx⟩ := c.hoCall_facts hnf hc
  have hcall := c.hoOwn_callAtM sk.toSinkCodeStepsOff hnf hSs hcomp hreads hg hJrs hD hRs hJoff hc he
    (sk.rep _ _ _ _ _ _ _ hat) hready.2
  have hmem := fun f hf ↦ mem_steps_of_seg sk.toSinkCodeStepsOff (b := b) hi hi' (f := f) hf
  obtain ⟨hp1, hp2, hp3⟩ := placed_run (J := c.J) (Place := Place) (H := c.H) (c := cl) ((w.segs cl i).getD b [])
    (fun f hf ↦ sk.placed cl f (hmem f hf).2) s
  obtain ⟨hq', hready'⟩ := Call.hoReady_runSteps hQ.2.2.1 hQO sk.split hcl.1.2.1 hi hi' ((w.segs cl i).getD b [])
    (fun f hf ↦ (hmem f hf).1) s hq hready
  have hsc : ∀ q, scratchRet m1 c.Ss q → scratch m (Sd + drainFrame) q := fun q h ↦
    (hcl.2.1 q (c.sink_stack hSs hw hrsp h).1).2.1
  -- the segment's post gives the trampoline's
  have key : ∀ st₂ : MachineState, (w.At cl i σ m1 (b + 1) st₂
        (runSteps (((w.segs cl i).getD b []).map (liftStep cl)) s) ∧
      ∃ σ₁, RtLink c.rt c.Ss c.J c.H m1 σ₀ σ₁ st.data.dmem st₂.data.dmem) →
      w.At cl i σ m1 (b + 1) st₂ (runSteps (((w.segs cl i).getD b []).map (liftStep cl)) s) ∧
        (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i m1 st₂.data.dmem
          (runSteps (((w.segs cl i).getD b []).map (liftStep cl)) s) ∧
        (c.hoOwn Sd σc lines m kH x Q).E st₂.data.dmem
          (runSteps (((w.segs cl i).getD b []).map (liftStep cl)) s) ∧
        ∀ cl' m0' q, (c.hoOwn Sd σc lines m kH x Q).Priv cl' m0' q → ¬ scratchRet m0 Sd q →
          st₂.data.dmem.get? q = st.data.dmem.get? q := by
    rintro st₂ ⟨hat₂, σ₁, hl⟩
    have he₂ := he.link hl hJoff hD.off hsc hp1 hp3 hp2 hPl
    -- a byte of `drain`'s scratch stack off the call's stack is kept
    have hkeep : ∀ q, scratch m (Sd + drainFrame) q → ¬ scratchRet m1 c.Ss q →
        st₂.data.dmem.get? q = st.data.dmem.get? q := fun q hs hn ↦ hl.same q fun h ↦ by
      have ho := hD.off q (.inl hs)
      rcases h with h | h | h | h | h
      · exact he.pool q (.inl h) (.inl hs)
      · exact hn h
      · exact he₂.pool q (.inr h) (.inl hs)
      · exact he.not_own ho.1 ho.2 h
      · have := he.kept q ho.2
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    refine ⟨hat₂, ⟨fun k h8 hk ↦ ?_, hready'⟩, ⟨⟨σ₁, lines', he₂⟩, hq'⟩, fun _ _ q hpv hn ↦
      hkeep q hpv.2.1 fun h ↦ hn (c.sink_stack hSs hw hrsp h).1⟩
    -- the closure's frame above the call's return slot
    refine (hkeep _ (hF _ (HandOver.inRange_add' hk)).1 fun h ↦ ?_).trans (hkf k h8 hk)
    have h2 := (c.sink_stack hSs hw hrsp h).2.2
    have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
    have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
    have hs32 : 32 ≤ (rspOf m0).toNat := Nat.le_trans hw.s32 hw.S_le
    rw [toNat_add_ofNat _ _ (by omega), hF32] at h2
    omega
  exact (sk.segRt cl i σ m1 b st s σ₀ hcl.1 hi hi' hb hat hcall).monoR fun st₁ h ↦
    h.imp_right fun h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, all_mono key h3⟩) (key st₁)

/-- **`stableCall`**: a call's boundary and the closure's frame survive another claim's step
(`SinkCodeStepsIn.stableAt`), the envelope holding at the new memory. -/
theorem Call.hoOwn_stableCall
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hx : c.HoLinOk x) (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd) (hQ : c.HoQ x Q)
    (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H) (hg : c.HoGuard)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hD : c.HoDrainAt Sd σc lines m) (hRs : c.HoRsOff Sd σc lines m)
    (hJoff : ∀ q, c.J q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome)
    {cl : Claim} {m0 : MachineData} {i : Nat} {σ : RtState} {m1 : MachineData} {b : Nat} {st : MachineState}
    {s s' : DataMem × (Claim → x.Loc)} {M' : DataMem} (hi : cl.start ≤ i)
    (hc : (c.hoOwn Sd σc lines m kH x Q).Call cl m0 i σ m1) (hat : w.At cl i σ m1 b st s)
    (hkf : (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i m1 st.data.dmem s)
    (he : (c.hoOwn Sd σc lines m kH x Q).E st.data.dmem s) (hos : OtherStep c.T c.hoJob.tasks x.steps cl s s')
    (hR' : Rep w (c.hoOwn Sd σc lines m kH x Q) M' s') (hk : Kept st.data.dmem M')
    (hpv : ∀ q, (c.hoOwn Sd σc lines m kH x Q).Priv cl m0 q → M'.get? q = st.data.dmem.get? q) :
    (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i m1 M' s' ∧
      w.At cl i σ m1 b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  obtain ⟨hkf, hready⟩ := hkf
  obtain ⟨hw, hF, hcl, hi', hrsp, hrdx⟩ := c.hoCall_facts hnf hc
  obtain ⟨-, hready'⟩ := c.hoReady_other hQ hcl.1.2.1 hi hos he.2 hready
  -- the job's regions are the model's, which the other claim's step keeps
  have hstep : ∀ q, InRegions c.hoArgs.rs q → s'.1.get? q = s.1.get? q := fun q hq ↦ by
    rcases hos with rfl | ⟨c', -, -, f, hf, rfl⟩
    · rfl
    · exact hx.stepW c' f hf (s.1, s.2 c') q fun h ↦ h.elim (fun hW ↦ hJrs q hq (hx.hWJ c' q hW))
        fun hB ↦ hFrs q hq (hx.hB _ q hB)
  have hrs : ∀ q, InRegions c.hoArgs.rs q → M'.get? q = st.data.dmem.get? q := fun q hq ↦
    (c.rs_agree sk.toSinkCodeStepsOff hcomp hreads hg hJrs hRs hR'.2.1 hR'.1 hready'.2 hq).trans
      ((hstep q hq).trans (c.rs_agree sk.toSinkCodeStepsOff hcomp hreads hg hJrs hRs he.1
        (sk.rep _ _ _ _ _ _ _ hat) hready.2 hq).symm)
  refine ⟨⟨fun k h8 hk' ↦ (hpv _ (c.frame_priv hw hF (HandOver.inRange_add' hk'))).trans (hkf k h8 hk'), hready'⟩, ?_⟩
  obtain ⟨σ₁, lines', he'⟩ := hR'.2.1
  refine sk.stableAt cl i σ m1 b st s s' M' σ₁ hat hos hR'.1 hk (fun q hq ↦ ?_)
    (c.hoOwn_callAtM sk.toSinkCodeStepsOff hnf hSs hcomp hreads hg hJrs hD hRs hJoff hc he' hR'.1 hready'.2)
  rcases hq with h | h
  · have h0 := (c.sink_stack hSs hw hrsp h).1
    have h1 := hcl.2.1 q h0
    exact hpv q ⟨h0, h1.2.1, h1.2.2.1⟩
  · exact hrs q (c.sink_rows hnf hw hi' hrdx h)

/-! ## The run invariant -/

/-- **A run invariant for the trampoline from the sink's** (`SinkCodeStepsIn.later`): with `Call.ho_readyStepsG`'s
invariant it is one of the sink's witnesses' steps (`Call.HoQ`) whose states keep a claim's later blocks ready across
the claim's own steps (`Call.HoQOwn`). -/
theorem Call.hoQ_of_later
    (sk : SinkCodeStepsIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hx : c.HoLinOk x) (hnf : c.plan.fusesRows = false) (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) : ∃ Q, c.HoQ x Q ∧ c.HoQOwn Q w.bsteps := by
  obtain ⟨Q₁, ⟨h0, hI, hs, hr⟩, hG⟩ := c.ho_readyStepsG hnf hx hJrs hFrs
  obtain ⟨Q₂, k0, ks, kr⟩ := sk.later
  refine ⟨fun s ↦ Q₁ s ∧ Q₂ s, ⟨fun d hd ↦ ⟨h0 d hd, k0 d hd.1⟩, fun s hq ↦ hI s hq.1,
    fun cl hcl f hf s hq ↦ ⟨hs cl hcl f hf s hq.1, ks cl hcl f hf s hq.2⟩,
    fun cl c' h1 h2 h3 f hf s hq ↦ hr cl c' h1 h2 h3 f hf s hq.1⟩, fun cl i hcl hi hi' f hf s hq hrdy ↦ ?_⟩
  have hst : f ∈ x.steps cl := by
    rw [sk.split cl]
    exact List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hi, by omega⟩, hf⟩
  refine ⟨fun i' h1 h2 ↦ ?_, hG _ (hs cl hcl f hst s hq.1)⟩
  obtain ⟨r1, r2, r3⟩ := hrdy.1 i' h1 h2
  have h := kr cl i i' hcl hi h1 h2 f hf s hq.2 ⟨r1, by rw [length_blockRows]; exact r2, r3⟩
  exact ⟨h.1, by have := h.2.1; rwa [length_blockRows] at this, h.2.2⟩

end

#guard_axioms EnvAt.link
#guard_axioms Call.hoQ_of_later
#guard_axioms Call.hoOwn_exclCall
#guard_axioms Call.hoOwn_accCall
#guard_axioms Call.hoOwn_carry
#guard_axioms Call.hoOwn_stableCall

end

end ProverX64V3Clmul.Ntt.Transform
