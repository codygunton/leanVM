module

public import ProverAsm.Commit.X64.Keep.PubBound
import ProverAsm.Heavy

/-!
# Another claim's step keeps the first two boundaries of a sink call

The field `stable` of `SinkCodeSteps` for the boundaries of `Keep/PubBound.lean`: a call waits at a boundary, another
claim makes one step of the model (`OtherStep`), and the call is at the same boundary in the memory `M'` there.

- `mqP_other`: a step of a claim on other blocks keeps this block's `MerklePreP`, not done, and its fit.
- `pSteps_once`, `samePRep_once`, `samePRep_len`: a step keeps the flags allocated in the model. The machine's memory
  has them allocated exactly when the model has, and then it holds `G0` of them.
- `sinkCallAt_stable`: the machine's part of a call's precondition in a changed memory, from the runtime clause of
  `stable`.
- `sinkAt0_stable`: `stable` at boundary `0`. `sinkAt1_warm_stable`: `stable` at boundary `1` for a warm call.
- `sinkCut_quiet`: at the cut after a cold call's `Once::call` (`SinkCut`), no block of the tree is begun in the model.
  Another claim can begin its block while the call waits there, so `SinkCut` does not have the field `stable`.

Not here: a cut that another claim's step keeps, and the later boundaries.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The model -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {M : DataMem} {s : DataMem × (Claim → MLoc)}

/-- **A step of a claim keeps the readiness of a block that is not its own**: block `i` of the window of `wt` tasks from
`first0`, its first row `fr`. After the step the block has its precondition, is not done, and fits as before. -/
theorem mqP_other (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {c' : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c') (hc' : c'.stop ≤ wt)
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) {i fr : Nat} (hi : i < wt)
    (hd : i < c'.start ∨ c'.stop ≤ i) (hfr : fr / 2 ^ cx.sh.b = first0 + i) {blk : Nat → List K} {xs : List K}
    (hP : MerklePreP cx p base uptr N cut Arena Free wt blk fr xs s.1) :
    MerklePreP cx p base uptr N cut Arena Free wt blk fr xs (liftStep c' f s).1 ∧
      ¬ MerkleDone p (liftStep c' f s).1 fr ∧
      ∀ n, MerkleFits p cx.sh.b fr n s.1 → MerkleFits p cx.sh.b fr n (liftStep c' f s).1 := by
  obtain ⟨hI', t, ht, d0, x, x', hR, hout, hR', -, hx⟩ := mqP_next hL hF hfa hf hQ
  have hI := hQ.1
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_claimBlocks ht
  have hjw : (first0 + j) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
  have hiw : (first0 + i) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
  have hne : first0 + i ≠ first0 + j := by omega
  obtain ⟨hxs, d1, y, hRy, hy, -⟩ := hP
  rw [hfr] at hy
  -- the block is at its first step after the step too
  have hRs : RepP cx p base uptr N cut d0 Arena Free first0 (s.1, s.2) x := hR
  have hx2 : AtStart (x'.2 (first0 + i)) := by
    rw [hx _ hne]; exact (atStart_detP hL hRy hRs (lt_of_atStartP hRy hy)).mp hy
  have hlv := (inv_leaves hI').trans hN
  have hRs' : RepP cx p base uptr N cut d0 Arena Free first0 ((liftStep c' f s).1, (liftStep c' f s).2) x' := hR'
  refine ⟨⟨hxs, d0, x', repP_canon hRs', by rw [hfr]; exact hx2, fun t' ht' ↦ ?_⟩, fun hdn ↦ ?_, fun n hfit ↦ ?_⟩
  · rw [hfr, hiw] at ht'
    rw [hx t' fun e ↦ ht' (by rw [e]; exact hjw)]
    exact hout t' ht'
  · have h2 := ((merkleDoneP_iff_at hL hR' hlv fr).mp hdn).2
    rw [hfr] at h2
    exact h2 hx2
  · obtain ⟨a1, a2, a3, -, a5⟩ := hfit
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hI']; rwa [inv_rows hI] at a1
    · rw [inv_leaves hI']; rwa [inv_leaves hI] at a3
    · rw [(len_of_onceP hL hR' ho).2, hlv, ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hI']; rwa [inv_cut hI] at a5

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

/-- **The machine's memory has the flags allocated exactly when the model has.** -/
theorem samePRep_once (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M s) :
    OnceDone p M ↔ OnceDone p s.1 := by
  obtain ⟨-, d, hd, -, ha⟩ := h
  exact (hdr_words (cx := cx) (p := p) (Arena := Arena) (d := d) (d' := M) fun i hi ↦
    ha _ (.inl (hJ i hi))).1.trans hd.once_iff

/-- The flags allocated in the machine's memory are `G0`. -/
theorem samePRep_len (hL : Layout p base uptr N cut Arena Free) (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M s) (ho : OnceDone p M)
    {d0 : DataMem} {f0 : Nat} {x : MerkleConf} (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) :
    flagsLen p M = cx.G0 := by
  have hos := (samePRep_once hJ h).mp ho
  obtain ⟨-, d, hd, -, ha⟩ := h
  obtain ⟨-, -, le, -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := d) (d' := M) fun i hi ↦
    ha _ (.inl (hJ i hi))
  exact le.trans (hd.len_eq.trans (len_of_onceP hL hR hos).2)

end

/-! ## The machine's part of the precondition -/

/-- **The machine's part of a call's precondition in a changed memory `M'`**, for the runtime state `σ₁` there. `M'`
keeps the call's stack and rows (`hk`). `σ₁` has the heap's blocks live (`hl`) and owns no byte of the stack, the rows
or the job that `σ` did not own (`ho`). A block that the heap gained is off the stack and the rows (`hb`). -/
theorem sinkCallAt_stable [Kraken.Labels] {rt : Runtime} {S : Nat} {sink : Sink} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ₁ : RtState} {first : Nat} {xs : List K} {m : MachineData}
    {M' : DataMem} (hc : SinkCallAt rt S sink J H σ first xs m)
    (hk : ∀ q, scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q → M'.get? q = m.dmem.get? q)
    (hrt : RtAt rt σ₁ M') (hl : ∀ b ∈ H M', b ∈ σ₁.live)
    (ho : ∀ q, σ₁.own q → σ.own q ∨
      ¬ (scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q ∨ JobByte J H m.dmem q))
    (hb : ∀ b ∈ H M', b ∈ H m.dmem ∨
      ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q)) :
    SinkCallAt rt S sink J H σ₁ first xs { m with dmem := M' } := by
  obtain ⟨⟨hst, -, -, hso, -, hgo⟩, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, -, hoff, hrown, hrgot, hrJ, hrH, hHS⟩ :=
    hc
  obtain ⟨hinv, hla, hgs⟩ := hrt
  have hrow : ∀ i < 8 * xs.length, InRange (reg m .rdx) (8 * xs.length) (off (reg m .rdx) i) :=
    fun _ hi ↦ ProverAsm.Runtime.inRange_add hi
  have hst' : StackOk { m with dmem := M' } S := by
    obtain ⟨h1, h2, h3⟩ := hst
    refine ⟨h1, h2, fun i hi ↦ ?_⟩
    have hq : scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    show (M'.get? (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i)).isSome
    rw [hk _ (.inl hq)]
    exact h3 i hi
  have hks' : KsAt M' (reg m .rdx) xs := ⟨hks.1, ProverAsm.Runtime.bytesAt_congr hks.2 fun i hi ↦
    hk _ (.inr (hrow i (by rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hi)))⟩
  exact ⟨⟨hst', hinv, hla, fun q hq h ↦ (ho q h).elim (hso q hq) fun hn ↦ hn (.inl hq), hgs, hgo⟩, hrdi, hrsi, hrcx,
    hks', hdf, hal, hsJ,
    fun q hq ↦ ⟨fun h ↦ (ho q h).elim (hJo q hq).1 fun hn ↦ hn (.inr (.inr (.inl hq))), (hJo q hq).2⟩, hl, hoff,
    fun i hi h ↦ (ho _ h).elim (hrown i hi) fun hn ↦ hn (.inr (.inl (hrow i hi))), hrgot, hrJ,
    fun i hi b hbm hq ↦ (hb b hbm).elim (fun h ↦ hrH i hi b h hq) fun hn ↦ hn _ hq (.inr (hrow i hi)),
    fun b hbm q hq hs ↦ (hb b hbm).elim (fun h ↦ hHS b h q hq hs) fun hn ↦ hn q hq (.inl hs)⟩

/-! ## The fields -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The model's part of boundary `0` after another claim's step**: the claim is still at the start of block `i`, and
the job's clauses for the block hold at the model's new memory. The other claim has another worker, so the step does not
change this claim's state. Its range is apart, so the step is of another block (`mqP_other`). -/
theorem sinkAt0_model (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s s' : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (hstep : OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s') :
    mBl (winTask cx pin w) c i (s'.2 c) ∧
      (readJobP cx σ0 T sc lanes m0 msg pin a).Pre (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) s'.1 ∧
      ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s'.1 (callRow cx m0 msg pin w i) ∧
      (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b (callRow cx m0 msg pin w i)
        (callRows cx m0 msg pin w i).length s'.1 := by
  rcases hstep with rfl | ⟨c', hc', hcc, f, hf, rfl⟩
  · exact ⟨h0.bl, h0.pre, h0.notDone, h0.fits⟩
  have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
  have hloc : (liftStep c' f s).2 c = s.2 c := by simp only [liftStep, hne, ↓reduceIte]
  have hlo := h0.lo
  have hhi := h0.hi
  have hstop : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := h0.claim.2.1
  have hap := hcc.2
  obtain ⟨hQ, -⟩ := h0.rep
  obtain ⟨h1, h2, h3⟩ := mqP_other (layout_of_pin h hS hps) (free_of_inv hQ.1) hfa (by rw [hcx.hh])
    (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hf hc'.2.1 hQ (i := i) (by omega) (by omega)
    (callRow_task h hps hcx w i) h0.pre
  exact ⟨by rw [hloc]; exact h0.bl, h1, h2, h3 _ h0.fits⟩

/-- **The field `stable` of `SinkCodeSteps`** at boundary `0`, for the heap `readHeap`, the steps `pSteps` and the
representation `readPRep`. Each clause of `SinkAt0` in the memory `M'` comes from:

- `pc`, `claim`, `lo`, `hi`: the boundary before. `data`: only memory changes.
- `stack`: the call's stack and rows are the same in `M'`. `kept`: `M'` keeps each byte off `Fresh` mapped.
- `call`: the runtime clause, at the runtime state of the boundary before (`sinkCallAt_stable`).
- `rep`: `M'` represents `s'`.
- `bl`, `pre`, `notDone`, `fits`: the other claim's step (`sinkAt0_model`). -/
theorem sinkAt0_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    ∀ (c : Claim) (i : Nat) (_ : RtState) (m : MachineData) (st : MachineState) (s s' : DataMem × (Claim → MLoc))
      (M' : DataMem), SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s →
    OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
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
  obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := id hc
  obtain ⟨σ₁, hrt1, hl1, ho1, hf1, hb1⟩ := hrt σ ⟨hinv, hla, hgs⟩ hHl
  have hc1 := sinkCallAt_stable hc (fun q hq ↦ hk q (by rwa [hsr, hrd] at hq)) hrt1 hl1
    (fun q hq ↦ (ho1 q hq).imp_right fun hn hq' ↦ hn (by rwa [hsr, hrd] at hq'))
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

/-- **The field `stable`** at boundary `1` for a warm call, the first case of `SinkAt1`: `sinkAt0_stable`, and the flags
stay allocated in the machine's memory. The model has them allocated (`samePRep_once`), the other claim's step keeps
them (`pSteps_once`), and `M'` represents the model's state after it. -/
theorem sinkAt1_warm_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    ∀ (c : Claim) (i : Nat) (_ : RtState) (m : MachineData) (st : MachineState) (s s' : DataMem × (Claim → MLoc))
      (M' : DataMem),
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s ∧ OnceDone (frameAt m0 1344) st.data.dmem →
    OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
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
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' ∧
      OnceDone (frameAt m0 1344) M' := by
  intro c i σ m st s s' M' ⟨h0, ho⟩ hstep hM hkept hk hrt
  refine ⟨sinkAt0_stable h hS hps hcx hfa c i σ m st s s' M' h0 hstep hM hkept hk hrt, ?_⟩
  have hos := (samePRep_once (J := readJ m0 lanes pin) readJ_header h0.rep).mp ho
  refine (samePRep_once (J := readJ m0 lanes pin) readJ_header hM).mpr ?_
  rcases hstep with rfl | ⟨c', -, -, f, hf, rfl⟩
  · exact hos
  · exact pSteps_once (layout_of_pin h hS hps) hf hos

/-! ## The cut of a cold call -/

/-- **At `SinkCut` no block of the tree is begun in the model.** `ClaimCut` holds `OnceInitPost` of the memory now, and
that says that each flag is clear. So `SinkCut` does not hold after another claim's `xchg` of its own flag, which
`OtherStep` permits: this disjunct of `SinkAt1` does not have the field `stable`. -/
theorem sinkCut_quiet (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {Sc ka ki : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hs : SinkCut rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s) {d0 : DataMem} {f0 : Nat}
    {x : MerkleConf}
    (hR : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) f0 s x) :
    ∀ t < cx.G0, AtStart (x.2 t) := by
  intro t ht
  have hrep := hs.rep
  obtain ⟨e, s0, σ₀, d1, y, h0, hsees, -, -, hcut, -⟩ := hs.cut
  -- the builder's address, from the closure's environment word
  obtain ⟨σ, hpre⟩ := h0.callPre h hS hps hfa
  have hpre := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) (sinkCallPre_sees hpre hsees)
  have hI := claimImage_of_readP h hRI hpre (live_of_sees hsees)
  have hrdi : reg e.data .rdi = frameAt m0 296 := hpre.2.1
  have hword : word e.data.dmem (reg e.data .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  -- the flags are clear
  obtain ⟨m1, htl, hb⟩ := hcut
  obtain ⟨σ', f, n, -, -, -, -, -, hol, -, -, hfl⟩ := hb.runtime
  rw [htl.2.2.1, hword] at hol
  have hmem : (f, n) ∈ merkleHeap (frameAt m0 1344) st.data.dmem := by
    rw [heap_of_onceLock hol]; exact List.mem_singleton_self _
  obtain ⟨ho, hfn⟩ := mem_merkleHeap_iff.mp hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfn
  have hL := layout_of_pin h hS hps
  have hlt : t < flagsLen (frameAt m0 1344) st.data.dmem := by
    rw [samePRep_len (J := readJ m0 lanes pin) hL readJ_header hrep ho hR]; exact ht
  have hflag := (hfl t hlt).1.symm.trans (samePRep_flag (J := readJ m0 lanes pin) hL readJ_header hrep ho hlt hR)
  exact Classical.byContradiction fun hn ↦ by simp [OutFlags, hn] at hflag

end

end

#guard_axioms mqP_other
#guard_axioms pSteps_once
#guard_axioms samePRep_once
#guard_axioms samePRep_len
#guard_axioms sinkCallAt_stable
#guard_axioms sinkAt0_model
#guard_axioms sinkAt0_stable
#guard_axioms sinkAt1_warm_stable
#guard_axioms sinkCut_quiet

end ProverAsm.Commit.X64.Keep
