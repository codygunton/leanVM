module

public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# The runtime and the pool across code that dispatches nothing

`QuietStep` is what code that only writes its own memory and calls the allocator does to the runtime, from the state
`σ` in the memory `d` to `σ'` in `d'`: it may hand blocks out, and give the blocks `freed` back. `QuietStep.dispatchRt`:
the pool stays ready and the workers keep their scratches, so such a step is one of `DispatchRt`, and joins those of the
code that dispatches (`DispatchRt.trans_live`).
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- **The bytes of the pool, of the workers' scratch cells and of their `WORKER_ID` words.** -/
def PoolByte (T : Nat) (p wp cell : BitVec 64) (sc : Scratches) (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem p wp T d q ∨ PoolFixed T wp cell q ∨ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) ∨
    IdMem T sc.tbs q

/-- **A step without a dispatch.** -/
structure QuietStep (rt : Runtime) (T : Nat) (p wp cell : BitVec 64) (sc : Scratches) (freed : List (BitVec 64 × Nat))
    (σ σ' : RtState) (d d' : DataMem) : Prop where
  rt : RtAt rt σ' d'
  threads : SameThreads σ σ'
  live : ∀ b ∈ σ.live, b ∉ freed → b ∈ σ'.live
  fresh : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions freed q
  kept : KeptOff (fun q ↦ σ.own q ∨ InRegions freed q) d d'
  same : ∀ q, PoolByte T p wp cell sc d q → d'.get? q = d.get? q
  freedLive : ∀ b ∈ freed, b ∈ σ.live
  freedPool : ∀ b ∈ freed, ∀ q, InRange b.1 b.2 q → ¬ PoolMem p wp T d q
  freedLine : ∀ i < T, lineBlock (sc.lines i) ∉ freed
  freedThr : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∉ freed

end

public section

variable [Kraken.Labels] {rt : Runtime} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches}
  {freed : List (BitVec 64 × Nat)} {σ σ' : RtState} {m m' : MachineData}

omit [Kraken.Labels] in
theorem some_none {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) : ¬ (d.get? q).isNone := not_none_of_some h

/-- **The workers' scratches** after such a step. -/
theorem QuietStep.scratch {d d' : DataMem} (h : QuietStep rt T p wp cell sc freed σ σ' d d')
    (ht : TlsScratch σ T sc.tbs sc.off sc.lines d) : TlsScratch σ' T sc.tbs sc.off sc.lines d' := by
  intro w hw
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := ht w hw
  -- a byte of a cell or of a thread's words is in no freed block
  have nf : ∀ q, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs w q →
      ¬ InRegions freed q := fun q hq ⟨b, hb, hx⟩ ↦ k7 q hq b (h.freedLive b hb) hx
  have cm : ∀ q, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q → (d.get? q).isSome := fun q hq ↦
    LocalJob.mapped_at k1.2.2.2.2.2.2.2.2.1 hq
  have no : ∀ q, ¬ σ.own q → (d.get? q).isSome → ¬ InRegions freed q → ¬ σ'.own q := fun q h1 h2 h3 ho ↦
    (h.own q ho).elim h1 fun hx ↦ hx.elim (some_none h2) h3
  have nl : ∀ q, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs w q → ¬ σ.own q →
      (d.get? q).isSome → ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun q hq h1 h2 b hb hx ↦ by
    by_cases hl : b ∈ σ.live
    · exact k7 q hq b hl hx
    · exact (h.fresh b hb hl q hx).elim h1 (some_none h2)
  refine ⟨LocalJob.scratchAt_congr k1 (fun q hq ↦ h.same q (.inr (.inr (.inl ⟨w, hw, hq⟩)))) fun i hi ↦ ?_,
    fun hp ↦ h.live _ (k2 hp) (h.freedLine w hw), k3, fun q hq ↦ ⟨no q (k4 q hq).1 (cm q hq) (nf q (.inl hq)), (k4 q hq).2⟩,
    (congrFun h.threads.1 w).trans k5, fun q hq ↦ ⟨h.kept q (fun hx ↦ hx.elim (k6 q hq).2.1 (nf q (.inr hq))) (k6 q hq).1,
      no q (k6 q hq).2.1 (k6 q hq).1 (nf q (.inr hq)), (k6 q hq).2.2⟩, fun q hq ↦ ?_⟩
  · have hpos : 0 < (sc.lines w).2 := by unfold lineBytes at hi; omega
    exact (h.rt.2.1.2.2 _ (h.live _ (k2 hpos) (h.freedLine w hw))).1 i hi
  · rcases id hq with h1 | h1
    · exact nl q hq (k4 q h1).1 (cm q h1)
    · exact nl q hq (k6 q h1).2.1 (k6 q h1).1

/-- **The pool stays ready.** -/
theorem QuietStep.ready {d d' : DataMem} (h : QuietStep rt T p wp cell sc freed σ σ' d d')
    (hP : PoolReady σ T p wp cell sc d) : PoolReady σ' T p wp cell sc d' := by
  refine PoolReady.carry (sc := sc) (lines' := sc.lines) hP h.threads h.rt.2.1 h.rt.2.2 (h.scratch hP.1.2.2.2.1)
    (fun b hb ⟨q, hq, hm⟩ ↦ h.live b hb fun hf ↦ h.freedPool b hf q hq hm)
    (fun i h0 hi ↦ h.live _ ((hP.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1 (h.freedThr i h0 hi))
    (fun hT ↦ (hP.1.2.1 hT).words.keep fun q hq ↦ h.same q (.inl ⟨hT, .inl hq⟩))
    (fun q hq ↦ h.same q (.inr (.inl hq)))
    (fun hT ↦ Woken.of_kept fun q hq ↦ h.same q (.inl ⟨hT, .inr (.inl hq)⟩))
    fun hw ↦ hw.of_same (fun hT q hq ↦ h.same q (.inl ⟨hT, .inr (.inl hq)⟩)) fun q hq ↦ h.same q (.inr (.inr (.inr hq)))

/-- **Such a step is one of `DispatchRt`.** -/
theorem QuietStep.dispatchRt (h : QuietStep rt T p wp cell sc freed σ σ' m.dmem m'.dmem)
    (hP : PoolReady σ T p wp cell sc m.dmem) : DispatchRt rt σ σ' p wp cell T sc freed sc.lines m m' := by
  refine ⟨h.rt, fun b hb _ hf ↦ h.live b hb hf, h.ready hP, fun q hq ↦ .inl ?_, fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)),
    fun b hb hn q hq ↦ .inl ((h.fresh b hb hn q hq).imp_right .inl), fun q ho ↦ ?_, h.threads⟩
  · by_cases hT : 2 ≤ T
    · exact (ProverX64V3Clmul.Runtime.poolMem_congr (fun q hq ↦ h.same q (.inl ⟨hT, .inr (.inl hq)⟩)) q).mp hq
    · exact absurd hq.1 hT
  · rcases h.own q ho with hx | hx | ⟨b, hb, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨b, List.mem_append_left _ hb, hx⟩)

#guard_axioms QuietStep.dispatchRt

end

end ProverAsm.Witness.X64.FromCommitted
