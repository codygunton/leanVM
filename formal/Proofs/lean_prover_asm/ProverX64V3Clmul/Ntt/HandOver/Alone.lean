module

public import ProverX64V3Clmul.Ntt.HandOver.Seq
public import ProverAsm.Contract.Commit.SinkPool
import ProverAsm.Heavy

/-!
# One whole call of the sink, by a claim that runs alone

The pool's machine splits a call of the sink into segments. A claim that runs alone does not need the split: the sink's
contract (`SinkSpecR`) gives the whole call. These are its effects in the terms of the pool's ghost state, so that the
claim's own segments can go on after it.

- `sinkGhost`: the ghost state after the call. `sink_ghost`: the worker's step to it.
- `sink_ready`: the effect keeps the sink's invariant and the other blocks ready.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

/-- **The ghost state after a call of the sink**, the runtime at `σ`: a freed byte that a new block holds is no longer
one. -/
@[expose] public def sinkGhost (γ : Ghost) (σ : RtState) : Ghost :=
  ⟨σ, γ.tok, fun q => γ.gone q ∧ ¬ InWords σ.live q⟩

/-- **What the call does** to the ghost state and to memory, from `M` to `M'`, for worker `w`. -/
public structure SinkGhost [Kraken.Labels] (rt : Runtime) (T w S : Nat) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (γ : Ghost) (σ : RtState) (m : MachineData) (M' : DataMem) : Prop where
  ghost : GhostOk rt T (sinkGhost γ σ) M'
  step : GhostStep w γ (sinkGhost γ σ) m.dmem M'
  held : ∀ b ∈ H M', HeldBlock T (sinkGhost γ σ) b
  known : ∀ b, HeldBlock T (sinkGhost γ σ) b → HeldBlock T γ b ∨ b ∈ H M'
  off : ∀ q, RtFrame S γ.rt σ 0 noLines noLines m q → ¬ JobByte J H M' q
  heap : ∀ b ∈ H M', b ∈ H m.dmem ∨
    b ∉ γ.rt.live ∧ ∀ q, InRange b.1 b.2 q → γ.rt.own q ∨ (m.dmem.get? q).isNone
  same : SameOutside m.dmem M' fun q => JobByte J H m.dmem q ∨ scratchRet m S q ∨ γ.rt.own q ∨ (m.dmem.get? q).isNone

public section

theorem rtMem_none {σ : RtState} {d : DataMem} {q : BitVec 64} (h : RtMem σ 0 noLines d q) :
    σ.own q ∨ (d.get? q).isNone :=
  h.imp id fun h => h.resolve_right fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)

/-- **The step of the worker**, from the sink's post. `job`, `stk`: the job's bytes and the call's stack are data memory
that the runtime does not own, and they are apart. -/
theorem sink_ghost [Kraken.Labels] {rt : Runtime} {T w S : Nat} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {γ : Ghost} {σ : RtState} {m : MachineData} {M' : DataMem}
    (hG : GhostOk rt T γ m.dmem) (hheld : ∀ b ∈ H m.dmem, HeldBlock T γ b)
    (job : ∀ q, JobByte J H m.dmem q → (m.dmem.get? q).isSome ∧ ¬ γ.rt.own q)
    (stk : ∀ q, scratchRet m S q → ((m.dmem.get? q).isSome ∧ ¬ γ.rt.own q) ∧ ¬ JobByte J H m.dmem q)
    (hp : SinkPost rt H γ.rt σ m.dmem M') (hk : KeptOff (RtMem γ.rt 0 noLines m.dmem) m.dmem M')
    (hs : SameOutside m.dmem M' fun q => J q ∨ HeapAt H m.dmem q ∨ HeapAt H M' q ∨
      RtFrame S γ.rt σ 0 noLines noLines m q) : SinkGhost rt T w S J H γ σ m M' := by
  have none_of : ∀ {q}, (m.dmem.get? q).isSome ∧ ¬ γ.rt.own q → ¬ (γ.rt.own q ∨ (m.dmem.get? q).isNone) :=
    fun ⟨h1, h2⟩ h => h.elim h2 fun h => by
      rw [← Option.not_isSome, h1] at h
      cases h
  have ret : ∀ {q}, scratch m S q → scratchRet m S q := fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  -- a block of the heap after the call is one of the heap before it, or new
  have hb : ∀ b ∈ H M', b ∈ H m.dmem ∨ b ∉ γ.rt.live ∧ ∀ q, InRange b.1 b.2 q →
      γ.rt.own q ∨ (m.dmem.get? q).isNone := fun b h => (hp.heapOld b h).imp id fun hn =>
    ⟨hn, hp.newMem b (hp.heapLive b h) hn⟩
  refine ⟨⟨hp.rtAt, fun v hv b h => hp.keeps b (hG.2.1 v hv b h), hG.2.2.1, fun q hq => hq.2⟩,
    ⟨fun q hq hm => hk q (fun h => none_of ⟨hm, fun h' => hq (.inl h')⟩ (rtMem_none h)) hm, fun _ _ => rfl,
      fun b h => .inl (hp.keeps b h), fun q h => (hp.own q h).imp id .inl,
      fun b h hn q hq => (hp.newMem b h hn q hq).imp id .inl, fun _ h => .inl h, fun q hq => ?_, hp.threads⟩,
    fun b h => ⟨hp.heapLive b h, fun v hv ht => ?_⟩, fun b h => ?_, fun q hq hj => ?_, hb,
    fun q hq => hs q fun h => hq ?_⟩
  · by_cases h : InWords σ.live q
    · obtain ⟨b, h1, h2⟩ := h
      exact .inr ⟨b, h1, fun h3 => hG.2.2.2 q hq ⟨b, h3, h2⟩, h2⟩
    · exact .inl ⟨hq, h⟩
  · have hl := hG.2.1 v hv b ht
    exact (hb b h).elim (fun h => (hheld b h).2 v hv ht) fun h => h.1 hl
  · by_cases hl : b ∈ γ.rt.live
    · exact .inl ⟨hl, h.2⟩
    · exact .inr (hp.newHeap b h.1 hl)
  · rcases hq with hq | ⟨hq, hn⟩
    · obtain ⟨h1, h2⟩ := stk q (ret hq)
      rcases hj with hj | ⟨b, h, hin⟩
      · exact h2 (.inl hj)
      · exact (hb b h).elim (fun h => h2 (.inr ⟨b, h, hin⟩)) fun h => none_of h1 (h.2 q hin)
    · have hq := rtMem_none hq
      rcases hj with hj | ⟨b, h, hin⟩
      · exact none_of (job q (.inl hj)) hq
      · exact (hb b h).elim (fun h => none_of (job q (.inr ⟨b, h, hin⟩)) hq) fun h' =>
          hn ⟨b, hp.heapLive b h, .inl h'.1, fun _ hi => absurd hi (Nat.not_lt_zero _), hin⟩
  · rcases h with h | h | ⟨b, h, hin⟩ | h | ⟨h, -⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact (hb b h).elim (fun h => .inl (.inr ⟨b, h, hin⟩)) fun h => .inr (.inr (h.2 q hin))
    · exact .inr (.inl (ret h))
    · exact .inr (.inr (rtMem_none h))

/-- **After the effect of a call** on the block from `f`, but for `F`, which is none of the job's bytes: the sink's
invariant holds, and the other blocks are ready. -/
theorem sink_ready {j : SinkJob} {J F : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {k f : Nat}
    {xs : List K} {M M' : DataMem} (hc : j.Composes J H) (hr : HeapReads J H) (hst : j.Steps) (hd : 2 ^ k ∣ f)
    (hi : j.Inv M) (hp : j.Pre f xs M) (hn : ¬ j.Done M f) (hf : j.Fits k f xs.length M)
    (hF : ∀ q, F q → ¬ J q ∧ ¬ HeapAt H M' q) (hrel : SinkRel j F M' (j.eff f xs M)) :
    j.Inv M' ∧ ∀ g ys, 2 ^ k ∣ g → g ≠ f → j.Pre g ys M ∧ ¬ j.Done M g ∧ j.Fits k g ys.length M →
      j.Pre g ys M' ∧ ¬ j.Done M' g ∧ j.Fits k g ys.length M' := by
  obtain ⟨a1, -, a3⟩ := hst k f xs M hd hi hp hn hf
  have hq : SinkSeq j J H fun _ => False := .of_composes hc hr (fun _ h => h.elim) fun _ h => h.elim
  obtain ⟨b1, b2, b3, b4⟩ := hq.transfer F M' _ hF hrel
  refine ⟨b1 a1, fun g ys hg hne ⟨c1, c2, c3⟩ => ?_⟩
  obtain ⟨d1, d2, d3⟩ := a3 g ys hg hne
  exact ⟨b4 g ys (d3 c1), b2 g (d1 c2), b3 k g _ (d2 _ c3)⟩

end

#guard_axioms sink_ghost
#guard_axioms sink_ready

end ProverX64V3Clmul.Ntt.HandOver
