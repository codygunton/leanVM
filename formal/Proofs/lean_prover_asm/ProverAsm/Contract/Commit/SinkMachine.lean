module

public import ProverAsm.Contract.Commit.SinkRealized
public import ProverAsm.Runtime.Realize

/-!
# The sink condition on the pool's machine: `SinkCodeStepsAt`

What `transform`'s proof takes of the sink's code when its claims run on the machine of `DrainSpecMachine`: the sink's
part of the machine's `CodeSteps` (`Runtime/Realize.lean`), call by call. It replaces `SinkCodeStepsIn` in
`TransformEntry` when the pool's contract is that machine.

A call of `Once::call` is split there: it begins (the word RUNNING), the initializer's `calloc` ends a segment, and the
publication ends another. Three things make this fit a model that knows nothing of it:

- `Hand`: the runtime's state, and the block a worker has allocated and not yet published (`Ghost.tok` of that worker);
- `ps c i b`: claim `c` is at boundary `b` of block `i`'s call. The representation `Rep` may read it, so it can name the
  claim that holds a RUNNING word. A claim that finds the word RUNNING learns that this one runs (`seg`'s last premise);
- a block in hand counts as a block of the job's heap (`handHeap`), so that the publication changes no list of blocks.

The other differences from `SinkCodeStepsIn`: the realization is for the run's start (`σc`, `dc`); a segment ends as
`SegEnd` says; memory is said to stay mapped only once the block was handed out (`Hand.Al`: before, the runtime may unmap
its own); no call writes a byte of the `Once` word at `wd` but by its synchronization, and none reads it plainly before
it is complete (`Hand.Dn`); no set holds the GOT slot of `__tls_get_addr`; a call's sets may depend on the block in the
claim's own hand, `θ.ext c.worker` (only the claim that allocated writes the box).
-/

namespace ProverAsm.Contract.Commit.SinkRealized

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The runtime's state, and the block that a worker has in hand: allocated and not yet published. -/
structure Hand where
  rt : RtState
  hold : Option (Nat × (BitVec 64 × Nat))

/-- The block in worker `w`'s hand, if any. -/
def Hand.ext (θ : Hand) (w : Nat) : List (BitVec 64 × Nat) :=
  match θ.hold with
  | some (v, b) => if v = w then [b] else []
  | none => []

/-- The machine's ghost state: each worker holds its scratch's line and the block in its hand; nothing was freed. -/
def Hand.ghost (lines : Nat → BitVec 64 × Nat) (θ : Hand) : Ghost :=
  ⟨θ.rt, fun w ↦ lineTok (lines w) ++ θ.ext w, fun _ ↦ False⟩

/-- **The block is handed out**: the `Once` word at `wd` was complete at the run's start (`σc`, `dc`), or a block is live that
was not live then. The sink allocates at most once, so from then on no segment changes a byte of the runtime's, and all
memory stays mapped. -/
def Hand.Al (σc : RtState) (dc : DataMem) (wd : BitVec 64) (θ : Hand) : Prop :=
  WordAt dc wd 4 0 ∨ ∃ b ∈ θ.rt.live, b ∉ σc.live

/-- **The `Once` word is complete**: the block is handed out and in no hand. -/
def Hand.Dn (σc : RtState) (dc : DataMem) (wd : BitVec 64) (θ : Hand) : Prop := θ.hold = none ∧ θ.Al σc dc wd

/-- A byte of the runtime's or of the block in hand. -/
def Hand.Kd (θ : Hand) (q : BitVec 64) : Prop := θ.rt.own q ∨ InWords ((θ.hold.map (·.2)).toList) q

/-- **The job's heap with the block in hand.** -/
def handHeap (H : DataMem → List (BitVec 64 × Nat)) (θ : Hand) (M : DataMem) : List (BitVec 64 × Nat) :=
  H M ++ (θ.hold.map (·.2)).toList

theorem Hand.ext_none {θ : Hand} (h : θ.hold = none) (w : Nat) : θ.ext w = [] := by unfold ext; rw [h]

theorem Hand.ext_self {θ : Hand} {w : Nat} {b : BitVec 64 × Nat} (h : θ.hold = some (w, b)) : θ.ext w = [b] := by
  unfold ext; rw [h]; exact ite_eq_left rfl

theorem Hand.mem_ext {θ : Hand} {w : Nat} {b : BitVec 64 × Nat} : b ∈ θ.ext w ↔ θ.hold = some (w, b) := by
  unfold ext
  rcases h : θ.hold with _ | ⟨v, b'⟩
  · simp
  · by_cases hv : v = w
    · subst hv; simp [eq_comm]
    · simp [hv]

/-- The hands determine the block in hand. -/
theorem Hand.hold_eq {θ θ' : Hand} (h : ∀ w, θ.ext w = θ'.ext w) : θ.hold = θ'.hold := by
  rcases e : θ.hold with _ | ⟨v, b⟩
  · rcases e' : θ'.hold with _ | ⟨v', b'⟩
    · rfl
    · have := h v'; rw [ext_none e, ext_self e'] at this; cases this
  · have := h v
    rw [ext_self e] at this
    exact (mem_ext.mp (this ▸ List.mem_singleton_self b)).symm

theorem Hand.ghost_inj {lines : Nat → BitVec 64 × Nat} {θ θ' : Hand} (h : θ.ghost lines = θ'.ghost lines) : θ = θ' := by
  have h1 : θ.rt = θ'.rt := congrArg Ghost.rt h
  have h2 : θ.hold = θ'.hold := hold_eq fun w ↦ List.append_cancel_left (congrFun (congrArg Ghost.tok h) w)
  cases θ; cases θ'; cases h1; cases h2; rfl

variable [Kraken.Labels]

/-- **What a segment of worker `w` does to the runtime and to memory** (`RtLink`), the job's heap with the block in hand:
memory stays mapped off the runtime's own bytes, the other hands and the workers' records are as they were, and what the
worker newly holds was not live. -/
structure RtLinkAt (rt : Runtime) (S : Nat) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (m0 : MachineData) (w : Nat) (θ θ' : Hand) (M M' : DataMem) : Prop where
  rtAt : RtAt rt θ'.rt M'
  live : ∀ b ∈ handHeap H θ' M', b ∈ θ'.rt.live
  kept : KeptOff θ.rt.own M M'
  keeps : KeepsLive θ.rt θ'.rt
  own : ∀ p, θ'.rt.own p → θ.rt.own p ∨ (M.get? p).isNone
  born : ∀ b ∈ θ'.rt.live, b ∉ θ.rt.live → b ∈ handHeap H θ' M' ∧
    ∀ p, InRange b.1 b.2 p → θ.rt.own p ∨ (M.get? p).isNone
  old : ∀ b ∈ handHeap H θ' M', b ∈ handHeap H θ M ∨ b ∉ θ.rt.live
  mono : ∀ b ∈ handHeap H θ M, b ∈ handHeap H θ' M'
  same : SameOutside M M' fun p ↦ J p ∨ scratchRet m0 S p ∨ InWords (handHeap H θ' M') p ∨ θ.rt.own p ∨
    (M.get? p).isNone
  threads : SameThreads θ.rt θ'.rt
  others : ∀ v, v ≠ w → θ'.ext v = θ.ext v
  taken : ∀ b ∈ θ'.ext w, b ∈ θ.ext w ∨ b ∉ θ.rt.live
  /-- The hole is left alone (`HoleKept`), off the job's own bytes, which are mapped. -/
  hole : ∀ p, ¬ J p → InHole p → (M.get? p).isNone → (M'.get? p).isNone

/-- A segment that allocates nothing and unmaps nothing. -/
theorem RtLink.toAt {rt : Runtime} {S : Nat} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {m0 : MachineData} {σ₀ σ₁ : RtState} {M M' : DataMem} (h : RtLink rt S J H m0 σ₀ σ₁ M M')
    (ht : SameThreads σ₀ σ₁) (hh : ∀ p, ¬ J p → InHole p → (M.get? p).isNone → (M'.get? p).isNone) (w : Nat) : RtLinkAt rt S J H m0 w ⟨σ₀, none⟩ ⟨σ₁, none⟩ M M' where
  rtAt := h.rtAt
  live b hb := h.live b (by simpa [handHeap] using hb)
  kept := fun q _ hq ↦ h.kept q hq
  keeps := h.keeps
  own := h.own
  born b hb hn := (h.born b hb hn).imp_left fun h ↦ by simpa [handHeap] using h
  old b hb := (h.old b (by simpa [handHeap] using hb)).imp_left fun h ↦ by simpa [handHeap] using h
  mono b hb := by simpa [handHeap] using h.mono b (by simpa [handHeap] using hb)
  same q hq := h.same q fun h' ↦ hq (h'.imp_right (·.imp_right (·.imp_left fun ⟨b, hb, hin⟩ ↦
    ⟨b, by simpa [handHeap] using hb, hin⟩)))
  threads := ht
  others _ _ := rfl
  taken _ hb := .inl hb
  hole := hh

/-- **A segment is a step of the machine's ghost state.** -/
theorem RtLinkAt.ghostStep {rt : Runtime} {S : Nat} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {m0 : MachineData} {w : Nat} {θ θ' : Hand} {M M' : DataMem} (h : RtLinkAt rt S J H m0 w θ θ' M M')
    (lines : Nat → BitVec 64 × Nat) : GhostStep w (θ.ghost lines) (θ'.ghost lines) M M' :=
  ⟨fun q hq hm ↦ h.kept q (fun ho ↦ hq (.inl ho)) hm,
    fun v hv ↦ congrArg (lineTok (lines v) ++ ·) (h.others v hv), fun b hb ↦ .inl (h.keeps b hb),
    fun q hq ↦ (h.own q hq).imp_right .inl, fun b hb hn q hq ↦ ((h.born b hb hn).2 q hq).imp_right .inl,
    fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ .inl (List.mem_append_left _ hb)) fun hb ↦
      (h.taken b hb).imp_left (List.mem_append_right _),
    fun _ hq ↦ .inl hq, h.threads⟩

/-- **What a claim that waits learns of the hands** from another worker's step: its own hand is as it was, live blocks stay
live but for one that was in a hand, and what is newly in a hand was not live. -/
structure HandMove (w : Nat) (θ θ' : Hand) : Prop where
  self : θ'.ext w = θ.ext w
  live : ∀ b ∈ θ.rt.live, b ∈ θ'.rt.live ∨ ∃ v, θ.hold = some (v, b)
  taken : ∀ v b, θ'.hold = some (v, b) → θ.hold = some (v, b) ∨ b ∉ θ.rt.live

/-- **Another claim's segment on the model**: nothing, or one segment of the sink's call for one of its blocks. -/
def OtherSinkSeg {Loc : Type} (T n : Nat) (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (c : Claim) (s s' : DataMem × (Claim → Loc)) : Prop :=
  s' = s ∨ ∃ c', ClaimOf T n c' ∧ Concurrent c c' ∧ ∃ i b, c'.start ≤ i ∧ i < c'.stop ∧ b < (segs c' i).length ∧
    s' = runSteps (((segs c' i).getD b []).map (liftStep c')) s

/-- The boundaries after claim `c` ran segment `b` of the `len` segments of block `i`'s call. -/
def stepPs (ps : Claim → Nat → Nat → Prop) (c : Claim) (i b len : Nat) : Claim → Nat → Nat → Prop :=
  fun c' i' b' ↦ if c' = c then i' = i ∧ b' = b + 1 ∧ b + 1 < len else ps c' i' b'

/-- **Another claim's segment, with its place**: the claim `c'` that moved was between two calls or at the end of one (`ps` has
no place for it) and at most entered a call, or it was at boundary `b` of block `i`'s call and ran that segment. The places of
the other claims are as before. -/
def OtherSinkMove {Loc : Type} (T n : Nat) (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (c : Claim) (s s' : DataMem × (Claim → Loc)) (ps ps' : Claim → Nat → Nat → Prop) : Prop :=
  ∃ c', ClaimOf T n c' ∧ Concurrent c c' ∧ (∀ c'', c'' ≠ c' → ∀ i b, ps' c'' i b ↔ ps c'' i b) ∧
    ((s' = s ∧ (∀ i b, ¬ ps c' i b) ∧ ∀ i b, ps' c' i b → b = 0) ∨
      ∃ i b, c'.start ≤ i ∧ i < c'.stop ∧ b < (segs c' i).length ∧ (∀ i' b', ps c' i' b' ↔ i' = i ∧ b' = b) ∧
        s' = runSteps (((segs c' i).getD b []).map (liftStep c')) s ∧
        ∀ i' b', ps' c' i' b' ↔ i' = i ∧ b' = b + 1 ∧ b + 1 < (segs c' i).length)

/-- **The sink's code realizes its claims' steps on the pool's machine**, for a run that starts with the runtime at `σc`
and memory `dc` (see the module doc). -/
structure SinkCodeStepsAt (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (wd : BitVec 64) (Place Wj : BitVec 64 → Prop)
    {Loc : Type} (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Same : DataMem → DataMem → Prop) (σc : RtState) (dc : DataMem)
    (Rep : DataMem → Hand → DataMem × (Claim → Loc) → (Claim → Nat → Nat → Prop) → Prop)
    (Bl : Claim → Nat → Loc → Prop)
    (Rd Wr : Claim → Nat → MachineData → Nat → List (BitVec 64 × Nat) → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → Nat → MachineData → Nat → Hand → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop) :
    Prop where
  init : Rep dc ⟨σc, none⟩ (dc, l0) fun _ _ _ ↦ False
  reads : ∀ M M' θ s ps, Rep M θ s ps → (∀ q, JobByte J (handHeap H θ) M q → M'.get? q = M.get? q) →
    Rep M' θ s ps
  /-- A claim at a call's entry is as one between two calls. -/
  entry : ∀ M θ s ps ps', Rep M θ s ps → (∀ c i b, 0 < b → (ps' c i b ↔ ps c i b)) → Rep M θ s ps'
  final : ∀ M θ s ps, Rep M θ s ps → (∀ c i b, ¬ ps c i b) → ∃ d, Same d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q
  split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bsteps c)
  bl0 : ∀ c, Bl c c.start (l0 c)
  flat : ∀ c i, (segs c i).flatten = bsteps c i
  start : ∀ c i θ m0 s ps, ClaimOf T n c → c.start ≤ i → i < c.stop → θ.ext c.worker = [] →
    CallAtM rt S sink j J (handHeap H θ) (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 θ.rt m0.dmem →
    Rep m0.dmem θ s ps → Bl c i (s.2 c) → j.Inv s.1 → j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 →
    ¬ j.Done s.1 (first + i * 2 ^ k) → j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1 →
    At c i m0 0 θ none ⟨m0, sink.entry⟩ s
  seg : ∀ c i m0 b θ on st s ps, ClaimOf T n c → c.start ≤ i → i < c.stop → b < (segs c i).length →
    (∀ i' b', ps c i' b' ↔ i' = i ∧ b' = b) → At c i m0 b θ on st s → Rep st.data.dmem θ s ps →
    CallAtM rt S sink j J (handHeap H θ) (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 θ.rt st.data.dmem →
    let s' := runSteps (((segs c i).getD b []).map (liftStep c)) s
    ∀ (tb : BitVec 64) (oR oW held Sh : BitVec 64 → Prop),
      (∀ q, InWords (L st.data.dmem) q → Sh q ∧ ¬ oR q ∧ ¬ oW q) →
      (∀ q, InRange wd 4 q → Sh q ∧ ¬ oW q ∧ (¬ θ.Dn σc dc wd → ¬ oR q)) → (∀ a, held a → a = wd) →
      (∀ c' i' b', ps c' i' b' → 0 < b' → c' = c ∨ Concurrent c c' ∧ ∃ m0' on' st', At c' i' m0' b' θ on' st' s ∧
        ∀ o, on' = some o → held (reg o.m .rdi)) →
      Eventually (RunStepIn exe rt (Rd c i m0 b (θ.ext c.worker) s) (Wr c i m0 b (θ.ext c.worker) s))
        (fun st₁ ↦ AtStop st₁ ∨ SegEnd exe (rt.at θ.rt) tb on (Rd c i m0 b (θ.ext c.worker) s) (Wr c i m0 b (θ.ext c.worker) s) oR oW held Sh st₁
          fun fr on' st' ↦ (∀ q, ¬ fr q) ∧ ∃ θ', At c i m0 (b + 1) θ' on' st' s' ∧
            Rep st'.data.dmem θ' s' (stepPs ps c i b (segs c i).length) ∧
            RtLinkAt rt S J H m0 c.worker θ θ' st.data.dmem st'.data.dmem ∧
            (θ.Al σc dc wd → ∀ q, θ.Kd q → st'.data.dmem.get? q = st.data.dmem.get? q)) st
  stable : ∀ c i m0 b θ θ' on st s s' ps ps' M', b < (segs c i).length → At c i m0 b θ on st s →
    OtherSinkSeg T n segs c s s' → (∀ i' b', ps c i' b' ↔ i' = i ∧ b' = b) → OtherSinkMove T n segs c s s' ps ps' →
    Rep st.data.dmem θ s ps → Rep M' θ' s' ps' → HandMove c.worker θ θ' →
    (θ.Al σc dc wd → Kept st.data.dmem M') →
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
      M'.get? q = st.data.dmem.get? q) →
    CallAtM rt S sink j J (handHeap H θ') (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 θ'.rt M' →
    At c i m0 b θ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c i m0 θ on st s, At c i m0 (segs c i).length θ on st s → on = none ∧ θ.ext c.worker = [] ∧
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧ Bl c (i + 1) (s.2 c)
  openAt : ∀ c i m0 b θ o st s, At c i m0 b θ (some o) st s → reg o.m .rdi = wd ∧ ¬ θ.Dn σc dc wd
  rdIn : ∀ c i m0 b hd s q, Rd c i m0 b hd s q → J q ∨ scratchRet m0 S q ∨
    InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨
      ∃ l ∈ runtimeSyms, l ≠ "__tls_get_addr" ∧ InRange (gotAddr l) 8 q
  wrIn : ∀ c i m0 b hd s q, Wr c i m0 b hd s q → Wj q ∨ scratchRet m0 S q
  setsAt : ∀ c i m0 m0', rspOf m0 = rspOf m0' → reg m0 .rdx = reg m0' .rdx → ∀ b hd s q,
    (Rd c i m0 b hd s q → Rd c i m0' b hd s q) ∧ (Wr c i m0 b hd s q → Wr c i m0' b hd s q)
  keep : ∀ c i m0 b hd s s' q, s'.2 c = s.2 c →
    (Rd c i m0 b hd s q → Rd c i m0 b hd s' q) ∧ (Wr c i m0 b hd s q → Wr c i m0 b hd s' q)
  excl : ∀ c c' i i' m0 m0' b b' θ on on' st st' s q, Concurrent c c' → At c i m0 b θ on st s →
    At c' i' m0' b' θ on' st' s → Wr c i m0 b (θ.ext c.worker) s q → J q → ¬ Rd c' i' m0' b' (θ.ext c'.worker) s q ∧ ¬ Wr c' i' m0' b' (θ.ext c'.worker) s q
  words : ∀ c i m0 b θ on st s ps M q, At c i m0 b θ on st s → Rep M θ s ps → InWords (L M) q →
    ¬ Rd c i m0 b (θ.ext c.worker) s q ∧ ¬ Wr c i m0 b (θ.ext c.worker) s q
  once : ∀ c i m0 b θ on st s q, At c i m0 b θ on st s → InRange wd 4 q →
    ¬ Wr c i m0 b (θ.ext c.worker) s q ∧ (¬ θ.Dn σc dc wd → ¬ Rd c i m0 b (θ.ext c.worker) s q)
  wdIn : ∀ q, InRange wd 4 q → Wj q
  placed : ∀ c, ∀ f ∈ steps c, ∀ s : DataMem × Loc,
    SameOutside s.1 (f s).1 (fun p ↦ J p ∨ HeapAt H (f s).1 p) ∧ (∀ p, HeapAt H s.1 p → HeapAt H (f s).1 p) ∧
      ∀ p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ (Place p ∧ ∀ p', ¬ HeapAt H s.1 p')
  later : ∃ Q : DataMem × (Claim → Loc) → Prop, Q (dc, l0) ∧
    (∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s)) ∧
    ∀ c i i', c.stop ≤ n → c.start ≤ i → i < i' → i' < c.stop → ∀ f ∈ bsteps c i, ∀ s, Q s →
      BlockReady j k (first + i' * 2 ^ k) (blk (first + i' * 2 ^ k)) s.1 →
        BlockReady j k (first + i' * 2 ^ k) (blk (first + i' * 2 ^ k)) (liftStep c f s).1

/-- **The sink's code realizes its claims' steps on the pool's machine**, for each run's start: the runtime at `σc` holds in
`dc`, with the job's heap live, and can hand out only the job's `Fresh`, and `dc` meets the run's precondition. -/
def SinkStepsRealizedAt (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (wd : BitVec 64) (Place Wj : BitVec 64 → Prop)
    {Loc : Type} (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Pre : DataMem → Prop)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∀ σc dc, Pre dc → RtAt rt σc dc → (∀ b ∈ H dc, b ∈ σc.live) → RtFresh j σc dc →
    ∃ bsteps Rep Bl Rd Wr segs At, SinkCodeStepsAt exe rt S sink j J H T n first k blk L wd Place Wj steps bsteps l0
      Same σc dc Rep Bl Rd Wr segs At

end

#guard_axioms Hand.ghost_inj
#guard_axioms RtLink.toAt
#guard_axioms RtLinkAt.ghostStep

end ProverAsm.Contract.Commit.SinkRealized
