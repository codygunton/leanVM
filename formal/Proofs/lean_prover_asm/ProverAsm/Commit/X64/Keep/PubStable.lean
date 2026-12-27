module

public import ProverAsm.Commit.X64.Keep.PubBound
import ProverAsm.Heavy

/-!
# Another claim's steps keep the first two boundaries of a sink call

The field `stable` of `SinkCodeSteps` for the boundaries of `Keep/PubBound.lean`: a call waits at a boundary, another
claim makes steps of the model, and the call is at the same boundary in the memory `M'` there. The steps are any list of
steps of that one claim (`OtherSteps`). The pool has a state only at the end of a segment, and a segment can have more
than one step. So all premises on memory are on `M'`, after the last step, and only the model's facts go step by step.
One step (`OtherStep`, which `SinkCodeSteps` has) is a list of one (`otherSteps_one`).

- `otherSteps_loc`: the steps do not change this claim's local state.
- `mqP_step`: a step of a claim of the window keeps the run invariant.
- `mqP_other`: a step of a claim on other blocks keeps this block's `MerklePreP`, not done, and its fit.
- `pSteps_once`, `pSteps_onces`, `samePRep_once`: the steps keep the flags allocated in the model, and the machine's
  memory has them allocated exactly when the model has. `sinkOnce_stable`: so the machine's memory keeps them allocated.
- `sinkAt0_stable`: `stable` at boundary `0`.
- `SinkAt0.here`: the facts of boundary `0`, with the call's entry taken in the memory now.
- `sinkAt1_stable`: `stable` at boundary `1`, for a warm call and for a call at `SinkCut`.

Not here: the later boundaries.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The other claim's steps -/

/-- **Another claim's steps**: a list of steps of one claim that is concurrent with `c`, or none. A segment of that
claim is such a list. -/
def OtherSteps {Loc : Type} (T n : Nat) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (c : Claim)
    (s s' : DataMem × (Claim → Loc)) : Prop :=
  s' = s ∨ ∃ (c' : Claim) (l : List (DataMem × Loc → DataMem × Loc)), ClaimOf T n c' ∧ Concurrent c c' ∧
    (∀ g ∈ l, g ∈ steps c') ∧ s' = runSteps (l.map (liftStep c')) s

/-- One step is a list of one. -/
theorem otherSteps_one {Loc : Type} {T n : Nat} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {c : Claim}
    {s s' : DataMem × (Claim → Loc)} (h : OtherStep T n steps c s s') : OtherSteps T n steps c s s' :=
  h.imp_right fun ⟨c', h1, h2, f, hf, e⟩ ↦
    ⟨c', [f], h1, h2, fun g hg ↦ by rw [List.mem_singleton.mp hg]; exact hf, e⟩

/-- **Another claim's steps keep this claim's local state.** -/
theorem otherSteps_loc {Loc : Type} {T n : Nat} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {c : Claim}
    {s s' : DataMem × (Claim → Loc)} (h : OtherSteps T n steps c s s') : s'.2 c = s.2 c := by
  rcases h with rfl | ⟨c', l, -, hcc, -, rfl⟩
  · rfl
  have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    refine (ih (s := liftStep c' f s)).trans ?_
    simp only [liftStep, hne, ↓reduceIte]

/-! ## The model -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {M : DataMem} {s : DataMem × (Claim → MLoc)}

/-- **A step of a claim of the window keeps the run invariant.** -/
theorem mqP_step (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c' : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c') (hcw : c'.stop ≤ wt)
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    MQP cx p base units uptr N cut lh tabs Arena Free first0 wt (liftStep c' f s) := by
  obtain ⟨hi', t', ht', d0, x, x', -, hout, hR', h1', hx⟩ := mqP_next hL hF hfa hf hQ
  obtain ⟨j, -, hj2, rfl⟩ := mem_claimBlocks ht'
  have hin : (first0 + j) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
  refine ⟨hi', d0, x', hR', fun β hβ ↦ ?_, h1'⟩
  rw [hx β fun e ↦ hβ (by rw [e]; exact hin)]
  exact hout β hβ

/-- **A step of a claim keeps the readiness of a block that is not its own**: block `i` of the window of `wt` tasks from
`first0`, its first row `fr`. After the step the block has its precondition, is not done, and fits as before. `hQ'` is
the run invariant after the step. -/
theorem mqP_other (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {c' : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c')
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s)
    (hQ' : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt (liftStep c' f s)) {i fr : Nat} (hi : i < wt)
    (hd : i < c'.start ∨ c'.stop ≤ i) (hfr : fr / 2 ^ cx.sh.b = first0 + i) {blk : Nat → List K} {xs : List K}
    (hP : MerklePreP cx p base uptr N cut Arena Free wt blk fr xs s.1) :
    MerklePreP cx p base uptr N cut Arena Free wt blk fr xs (liftStep c' f s).1 ∧
      ¬ MerkleDone p (liftStep c' f s).1 fr ∧
      ∀ n, MerkleFits p cx.sh.b fr n s.1 → MerkleFits p cx.sh.b fr n (liftStep c' f s).1 := by
  obtain ⟨-, t, ht, d0, x, x', hR, -, hR', -, hx⟩ := mqP_next hL hF hfa hf hQ
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_claimBlocks ht
  obtain ⟨hxs, d1, y, hRy, hy, -⟩ := hP
  -- the step leaves the block at its first step
  have hne : fr / 2 ^ cx.sh.b ≠ first0 + j := by rw [hfr]; omega
  have hst : AtStart (x'.2 (fr / 2 ^ cx.sh.b)) := by
    rw [hx _ hne]
    exact (atStart_detP (d := s.1) (ls' := s.2) hL hRy hR (lt_of_atStartP hRy hy)).mp hy
  exact mqP_ready hL hN hw0 hw hQ.1 hQ' hi hfr hxs hR' hst

/-- **A step of a claim keeps the flags allocated** in the model. -/
theorem pSteps_once (hL : Layout p base uptr N cut Arena Free) {fa : DataMem → BitVec 64} {c : Claim}
    {f : DataMem × MLoc → DataMem × MLoc} (hf : f ∈ pSteps cx p base uptr N cut Arena fa first0 c)
    (ho : OnceDone p s.1) : OnceDone p (liftStep c f s).1 := by
  obtain ⟨t, -, rfl | rfl⟩ := mem_pSteps hf
  · show OnceDone p (pstep cx p Arena fa t (s.1, s.2 c)).1
    unfold pstep preClaim
    dsimp only
    rw [ite_eq_left ho, ite_self]
    exact ho
  · exact cstep_once hL fa c t (s.1, s.2 c) ho

/-- **The steps of a claim keep the flags allocated** in the model. -/
theorem pSteps_onces (hL : Layout p base uptr N cut Arena Free) {fa : DataMem → BitVec 64} {c : Claim} :
    ∀ (l : List (DataMem × MLoc → DataMem × MLoc)) (s : DataMem × (Claim → MLoc)),
      (∀ f ∈ l, f ∈ pSteps cx p base uptr N cut Arena fa first0 c) → OnceDone p s.1 →
      OnceDone p (runSteps (l.map (liftStep c)) s).1
  | [], _, _, ho => ho
  | f :: l, s, hl, ho => pSteps_onces hL l (liftStep c f s) (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg))
      (pSteps_once hL (hl f List.mem_cons_self) ho)

/-- **The machine's memory has the flags allocated exactly when the model has.** -/
theorem samePRep_once (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M s) :
    OnceDone p M ↔ OnceDone p s.1 := by
  obtain ⟨-, d, hd, -, ha⟩ := h
  exact (hdr_words (cx := cx) (p := p) (Arena := Arena) (d := d) (d' := M) fun i hi ↦
    ha _ (.inl (hJ i hi))).1.trans hd.once_iff

end

/-! ## The fields -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The model's part of boundary `0` after another claim's steps**: the claim is still at the start of block `i`, and
the job's clauses for the block hold at the model's new memory. The other claim has another worker, so the steps do not
change this claim's state. Its range is apart, so each step is of another block (`mqP_other`). -/
theorem sinkAt0_model (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s s' : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (hstep : OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s') :
    mBl (winTask cx pin w) c i (s'.2 c) ∧
      (readJobP cx σ0 T sc lanes m0 msg pin a).Pre (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) s'.1 ∧
      ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s'.1 (callRow cx m0 msg pin w i) ∧
      (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b (callRow cx m0 msg pin w i)
        (callRows cx m0 msg pin w i).length s'.1 := by
  refine ⟨by rw [otherSteps_loc hstep]; exact h0.bl, ?_⟩
  rcases hstep with rfl | ⟨c', l, hc', hcc, hl, rfl⟩
  · exact ⟨h0.pre, h0.notDone, h0.fits⟩
  have hlo := h0.lo
  have hhi := h0.hi
  have hstop : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := h0.claim.2.1
  have hap := hcc.2
  obtain ⟨hQ, -⟩ := id h0.rep
  have hL := layout_of_pin h hS hps
  have hP := h0.pre
  have hD := h0.notDone
  have hF := h0.fits
  clear h0
  induction l generalizing s with
  | nil => exact ⟨hP, hD, hF⟩
  | cons f l ih =>
    have hf := hl f List.mem_cons_self
    have hQ' := mqP_step hL (free_of_inv hQ.1) hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hf hc'.2.1 hQ
    obtain ⟨h1, h2, h3⟩ := mqP_other hL (free_of_inv hQ.1) hfa (by rw [hcx.hh]) (Nat.two_pow_pos _)
      (Nat.dvd_mul_right _ _) hf hQ hQ' (i := i) (by omega) (by omega) (callRow_task h hps hcx w i) hP
    exact ih (s := liftStep c' f s) (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) hQ' h1 h2 (h3 _ hF)

/-- **The field `stable` of `SinkCodeSteps`** at boundary `0`, for the heap `readHeap`, the steps `pSteps` and the
representation `readPRep`. Each clause of `SinkAt0` in the memory `M'` comes from:

- `pc`, `claim`, `lo`, `hi`: the boundary before. `data`: only memory changes.
- `stack`: the call's stack and rows are the same in `M'`. `kept`: `M'` keeps each byte off `Fresh` mapped.
- `call`: the runtime clause, at the runtime state of the boundary before (`sinkCallAt_change`).
- `rep`: `M'` represents `s'`.
- `bl`, `pre`, `notDone`, `fits`: the other claim's steps (`sinkAt0_model`). -/
theorem sinkAt0_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    ∀ (c : Claim) (i : Nat) (_ : RtState) (m : MachineData) (st : MachineState) (s s' : DataMem × (Claim → MLoc))
      (M' : DataMem), SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s →
    OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRep cx σ0 T sc lanes m0 pin w M' s' →
    KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap lanes m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap lanes m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap lanes m0 pin M', b ∈ readHeap lanes m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro c i _ m st s s' M' h0 hstep hM hkept hk hrt
  obtain ⟨hbl, hpre, hnd, hfit⟩ := sinkAt0_model h hS hps hcx hfa h0 hstep
  -- the call's registers are the entry's
  have hsr : ∀ q, scratchRet st.data Ss q = scratchRet m Ss q :=
    fun q ↦ (congrArg (fun x ↦ scratchRet x Ss q) h0.data).trans rfl
  have hrd : reg st.data .rdx = reg m .rdx := (congrArg (fun x ↦ reg x .rdx) h0.data).trans rfl
  obtain ⟨σ, hc, -⟩ := h0.call
  obtain ⟨⟨hst, hinv, hla, hso, hgs, -⟩, -, -, -, -, -, -, -, hJo, hHl, -, hrown, -⟩ := id hc
  have hown : ∀ q, scratchRet st.data Ss q ∨ InRange (reg st.data .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      readJ m0 lanes pin q → ¬ σ.own q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact hso q hq
    · have := hrown _ hq
      unfold off at this
      rwa [← eq_add_of_inRange hq] at this
    · exact (hJo q hq).1
  obtain ⟨σ₁, hrt1, hl1, ho1, hf1, hb1⟩ := hrt σ ⟨hinv, hla, hgs⟩ hHl
  have hk' : ∀ q, scratchRet st.data Ss q ∨
      InRange (reg st.data .rdx) (8 * (callRows cx m0 msg pin w i).length) q → M'.get? q = st.data.dmem.get? q :=
    fun q hq ↦ hk q (by rwa [hsr, hrd] at hq)
  have hc1 := sinkCallAt_change hc
    (fun q hq ↦ by rw [hk' q (Or.inl hq)]; exact mapped_of_scratchRet hst hq) (fun q hq ↦ hk' q (Or.inr hq)) hrt1 hl1
    (fun q hq ho ↦ (ho1 q ho).elim (hown q hq) fun hn ↦ hn (by
      rw [hsr, hrd] at hq
      exact hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ Or.inl hq))
    (fun b hb ↦ (hb1 b hb).imp_right fun hn q hq hq' ↦ hn q hq (by rwa [hsr, hrd] at hq'))
  exact
    { pc := h0.pc
      data := (congrArg (fun x : MachineData ↦ { x with dmem := M' }) h0.data).trans rfl
      stack := fun q hq ↦ (hk q hq).trans (h0.stack q hq)
      kept := fun q hq hs ↦ hkept q hq (h0.kept q hq hs)
      claim := h0.claim
      lo := h0.lo
      hi := h0.hi
      call := ⟨σ₁, hc1, hf1⟩
      rep := hM
      bl := hbl
      pre := hpre
      notDone := hnd
      fits := hfit }

/-- **The facts of boundary `0`, with the call's entry taken in the memory now**: `stack` and `kept` then compare that
memory with itself. -/
theorem SinkAt0.here {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s) :
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
      ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s := by
  have hc := h0.call
  rw [h0.data] at hc
  exact
    { pc := rfl
      data := rfl
      stack := fun _ _ ↦ rfl
      kept := fun _ _ hq ↦ hq
      claim := h0.claim
      lo := h0.lo
      hi := h0.hi
      call := hc
      rep := h0.rep
      bl := h0.bl
      pre := h0.pre
      notDone := h0.notDone
      fits := h0.fits }

/-- **Another claim's steps keep the flags allocated in the machine's memory.** The model has them allocated
(`samePRep_once`), the steps keep them (`pSteps_onces`), and `M'` represents the model's state after them. -/
theorem sinkOnce_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {c : Claim}
    {n : Nat} {s s' : DataMem × (Claim → MLoc)} {M M' : DataMem} (hM : readPRep cx σ0 T sc lanes m0 pin w M s)
    (ho : OnceDone (frameAt m0 1344) M)
    (hstep : OtherSteps T n
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s')
    (hM' : readPRep cx σ0 T sc lanes m0 pin w M' s') : OnceDone (frameAt m0 1344) M' := by
  have hos := (samePRep_once (J := readJ m0 lanes pin) readJ_header hM).mp ho
  refine (samePRep_once (J := readJ m0 lanes pin) readJ_header hM').mpr ?_
  rcases hstep with rfl | ⟨c', l, -, -, hl, rfl⟩
  · exact hos
  · exact pSteps_onces (layout_of_pin h hS hps) l _ hl hos

/-- **The field `stable` of `SinkCodeSteps`** at boundary `1`. For a warm call it is `sinkAt0_stable`, and the flags
stay allocated (`sinkOnce_stable`). A call at `SinkCut` is the same, for its entry taken in the memory now. Its stack
and its return address are as before, so what `Once::call` left there stays (`back`). -/
theorem sinkAt1_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    ∀ {Sc ka ki : Nat} (c : Claim) (i : Nat) (_ : RtState) (m : MachineData) (st : MachineState)
      (s s' : DataMem × (Claim → MLoc)) (M' : DataMem),
    SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s →
    OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRep cx σ0 T sc lanes m0 pin w M' s' →
    KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap lanes m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap lanes m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap lanes m0 pin M', b ∈ readHeap lanes m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro Sc ka ki c i σ m st s s' M' h1 hstep hM hkept hk hrt
  rcases h1 with ⟨h0, ho⟩ | hs
  · exact Or.inl ⟨sinkAt0_stable h hS hps hcx hfa c i σ m st s s' M' h0 hstep hM hkept hk hrt,
      sinkOnce_stable h hS hps h0.rep ho hstep hM⟩
  have h0 := sinkAt0_stable h hS hps hcx hfa c i σ _ _ s s' M' hs.entry hstep hM hkept hk hrt
  obtain ⟨d, dc, σ₀, b, fp, done, hb, hw, hc, ha⟩ := hs.back
  exact Or.inr
    { entry := h0.here
      once := sinkOnce_stable h hS hps hs.entry.rep hs.once hstep hM
      kept := fun q hq hm ↦ hkept q hq (hs.kept q hq hm)
      ret := (word_same fun _ hi ↦
        hk _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi)))).trans hs.ret
      back := ⟨d, dc, σ₀, b, fp, done, hb, hw, hc, fun q hq ↦ (hk q (Or.inl hq)).trans (ha q hq)⟩ }

end

end

#guard_axioms otherSteps_loc
#guard_axioms mqP_step
#guard_axioms mqP_other
#guard_axioms pSteps_once
#guard_axioms samePRep_once
#guard_axioms sinkAt0_model
#guard_axioms sinkAt0_stable
#guard_axioms SinkAt0.here
#guard_axioms sinkOnce_stable
#guard_axioms sinkAt1_stable

end ProverAsm.Commit.X64.Keep
