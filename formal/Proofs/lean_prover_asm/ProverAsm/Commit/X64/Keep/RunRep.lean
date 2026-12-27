module

public import ProverAsm.Commit.X64.Keep.PubOff
public import ProverAsm.Commit.X64.Keep.PubStable
public import ProverAsm.Contract.Commit.MerklePublishLin
public import ProverAsm.Runtime.Realize
public import ProverAsm.Runtime.OncePhase
import ProverAsm.Heavy

/-!
# The Merkle sink's representation while a claim allocates the flags

`readPRepAt` relates memory to the published model's state. The model has the builder's `Once` word INCOMPLETE or
COMPLETE. On the pool's machine one claim, the opener, sets the word RUNNING, allocates the flags and then publishes
them, and other claims move in between. This module has the representation for that time too.

- `RLoc`: the model's claim state with a flag: the claim has the call of `Once::call` open. The flag is proof data.
  `RunStep`: the model's step (`run`), the begin of the call (`opens`), the model's allocation, which ends the call
  (`publishes`). `ranTo_drop`: a run of these steps, the flags dropped, is a run of the published model's (`pSteps`).
- `FlagsHeld`: the flags' block is live and in no worker's own list. So no worker can free it (`FlagsHeld.step`).
- `RunRep`: memory and the ghost state represent a state. Closed: no claim has the call open, and `readPRepAt`. Open:
  one claim has it open, the word is RUNNING, and the other bytes of the job are those of a memory with the word
  INCOMPLETE, which has `readPRepAt`.
- `RunRep.init`: it holds at the start. `RunRep.begin`, `RunRep.silent`, `RunRep.queued`, `RunRep.publish`,
  `RunRep.late`, `RunRep.step`: the moves keep it.
- `RunRep.one`, `RunRep.opener`, `RunRep.cold`: at most one claim has the call open, a RUNNING word has an opener, and
  the model's flags are not allocated then. `OnceOwn` (`Runtime/OnceOwner.lean`) says of the machine's own record of
  open calls what `one` says of the model's flags.

**How the fields of `SinkCodeStepsOff` change for this**, with `K` the `Once` words whose calls are split:

- `seg`: `At` also takes the open call (`Option OnceRun`). A segment's steps are those of `SegStepIn`, but
  `Once::call` is one step only on a word that is not in `K`. A segment may also end in `SegEnd`'s begin, end, return at
  once or wait on a word of `K`, or in its `calloc`. The field takes the words `held` on which another claim has a call
  open, and for each of them that claim's boundary, as `CodeSteps.seg` does.
- `excl`: no exception for the words of `K`: their bytes are in no write set. A further field says that no access set of
  any claim has a byte of a word on which a call is open, as `CodeSteps.held` does.
- `stable`: `At` keeps the open call. The other claim's step can be a begin or a publication, so `Rep` also reads the
  ghost state, and the field takes the ghost state's step.

For `K` empty the steps and the ends are the trusted ones, so the trusted `SinkCodeSteps` give this form, as
`SinkStepsRealizedOff.of_all` does for the stacks.

Not here: that form of the contract, the boundaries, and that their segments make these moves.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The model with the opener -/

/-- **A claim's state in the model, with the flag of its open call.** -/
abbrev RLoc := MLoc × Bool

/-- Every claim's first state: no task held, no call open. -/
def runL0 : Claim → RLoc := fun c ↦ (MerkleInst.l0 c, false)

/-- The state without the flags. -/
def dropRun (s : DataMem × (Claim → RLoc)) : DataMem × (Claim → MLoc) := (s.1, fun c ↦ (s.2 c).1)

/-- Claim `c` has the call open. -/
def Opens (s : DataMem × (Claim → RLoc)) (c : Claim) : Prop := (s.2 c).2 = true

/-- **A step of a claim**: a step of the published model, the begin of the call, or the model's allocation, which ends
the claim's call. -/
inductive RunStep
  | run (f : DataMem × MLoc → DataMem × MLoc)
  | opens
  | publishes (f : DataMem × MLoc → DataMem × MLoc)

/-- The step, for the builder at `p`. The begin does nothing if the flags are allocated. -/
def RunStep.fn (p : BitVec 64) : RunStep → DataMem × RLoc → DataMem × RLoc
  | .run f, x => ((f (x.1, x.2.1)).1, ((f (x.1, x.2.1)).2, x.2.2))
  | .opens, x => if wordOf x.1 (p + BitVec.ofNat 64 mbOnce) 4 = 0 then x else (x.1, (x.2.1, true))
  | .publishes f, x => ((f (x.1, x.2.1)).1, ((f (x.1, x.2.1)).2, false))

/-- The published model's step: none for the begin. -/
def RunStep.model : RunStep → Option (DataMem × MLoc → DataMem × MLoc)
  | .run f => some f
  | .opens => none
  | .publishes f => some f

/-- The steps of a claim: each task's begin, allocation and `131` steps. -/
noncomputable def runLabels (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first : Nat) (c : Claim) : List RunStep :=
  (claimTasks c).flatMap fun i ↦ .opens :: .publishes (pstep cx p Arena fa (first + i)) ::
    List.replicate 131 (.run (cstep cx p base uptr N cut Arena fa c (first + i)))

section
variable {p : BitVec 64} {c : Claim} {s : DataMem × (Claim → RLoc)}

theorem dropRun_run (f : DataMem × MLoc → DataMem × MLoc) :
    dropRun (liftStep c (RunStep.fn p (.run f)) s) = liftStep c f (dropRun s) := by
  refine Prod.ext rfl (funext fun c' ↦ ?_)
  by_cases h : c' = c <;> simp only [liftStep, dropRun, RunStep.fn, h, ↓reduceIte]

theorem dropRun_publishes (f : DataMem × MLoc → DataMem × MLoc) :
    dropRun (liftStep c (RunStep.fn p (.publishes f)) s) = liftStep c f (dropRun s) := by
  refine Prod.ext rfl (funext fun c' ↦ ?_)
  by_cases h : c' = c <;> simp only [liftStep, dropRun, RunStep.fn, h, ↓reduceIte]

/-- The begin, with the flags allocated, does nothing. -/
theorem opens_done (ho : OnceDone p s.1) : liftStep c (RunStep.fn p .opens) s = s := by
  have ho' : wordOf s.1 (p + BitVec.ofNat 64 mbOnce) 4 = 0 := ho
  have e : RunStep.fn p .opens (s.1, s.2 c) = (s.1, s.2 c) := by
    show (if wordOf s.1 (p + BitVec.ofNat 64 mbOnce) 4 = 0 then (s.1, s.2 c) else (s.1, ((s.2 c).1, true))) = _
    exact ite_eq_left ho'
  simp only [liftStep, e]
  refine Prod.ext rfl (funext fun c' ↦ ?_)
  by_cases h : c' = c <;> simp only [h, ↓reduceIte]

/-- The begin, with no flags allocated, sets the claim's flag alone. -/
theorem opens_cold (ho : ¬OnceDone p s.1) : liftStep c (RunStep.fn p .opens) s =
    (s.1, fun c' ↦ if c' = c then ((s.2 c).1, true) else s.2 c') := by
  have ho' : ¬wordOf s.1 (p + BitVec.ofNat 64 mbOnce) 4 = 0 := ho
  have e : RunStep.fn p .opens (s.1, s.2 c) = (s.1, ((s.2 c).1, true)) := by
    show (if wordOf s.1 (p + BitVec.ofNat 64 mbOnce) 4 = 0 then (s.1, s.2 c) else (s.1, ((s.2 c).1, true))) = _
    exact ite_eq_right ho'
  simp only [liftStep, e]

theorem dropRun_opens : dropRun (liftStep c (RunStep.fn p .opens) s) = dropRun s := by
  by_cases ho : OnceDone p s.1
  · rw [opens_done ho]
  · rw [opens_cold ho]
    refine Prod.ext rfl (funext fun c' ↦ ?_)
    by_cases h : c' = c <;> simp only [dropRun, h, ↓reduceIte]

theorem runSteps_cons {σ : Type} (f : σ → σ) (fs : List (σ → σ)) (d : σ) : runSteps (f :: fs) d = runSteps fs (f d) :=
  rfl

/-- **A run with the flags dropped is the run of the model's steps.** -/
theorem dropRun_steps (ι : List (Claim × RunStep)) (s : DataMem × (Claim → RLoc)) :
    dropRun (runSteps (ι.map fun x ↦ liftStep x.1 (x.2.fn p)) s) =
      runSteps (ι.filterMap fun x ↦ x.2.model.map (liftStep x.1)) (dropRun s) := by
  induction ι generalizing s with
  | nil => rfl
  | cons x ι ih =>
    obtain ⟨c, x⟩ := x
    rw [List.map_cons, runSteps_cons, ih]
    dsimp only
    cases x with
    | run f =>
      have e : ((c, RunStep.run f) :: ι).filterMap (fun x ↦ x.2.model.map (liftStep x.1)) =
          liftStep c f :: ι.filterMap fun x ↦ x.2.model.map (liftStep x.1) := rfl
      rw [e, runSteps_cons, dropRun_run]
    | opens =>
      have e : ((c, RunStep.opens) :: ι).filterMap (fun x ↦ x.2.model.map (liftStep x.1)) =
          ι.filterMap fun x ↦ x.2.model.map (liftStep x.1) := rfl
      rw [e, dropRun_opens]
    | publishes f =>
      have e : ((c, RunStep.publishes f) :: ι).filterMap (fun x ↦ x.2.model.map (liftStep x.1)) =
          liftStep c f :: ι.filterMap fun x ↦ x.2.model.map (liftStep x.1) := rfl
      rw [e, runSteps_cons, dropRun_publishes]

end

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64} {first : Nat}

/-- **A claim's steps without the begins are the published model's.** -/
theorem runLabels_model (c : Claim) : (runLabels cx p base uptr N cut Arena fa first c).filterMap RunStep.model =
    pSteps cx p base uptr N cut Arena fa first c := by
  have hn : ∀ (f : DataMem × MLoc → DataMem × MLoc) (n : Nat),
      (List.replicate n (RunStep.run f)).filterMap RunStep.model = List.replicate n f := fun f n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.replicate_succ, ← ih]; rfl
  unfold runLabels pSteps
  induction claimTasks c with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih, ← hn _ 131, List.filterMap_append]
    rfl

/-- **The erasure**: a state that the claims `cs` reach by the steps with the opener is, without the flags, one that
they reach by the published model's steps (`pSteps`), from the same memory. So what is proved of the published model's
runs holds of these. -/
theorem ranTo_drop {T : Nat} {d : DataMem} {cs : List Claim} {s : DataMem × (Claim → RLoc)}
    (h : RanTo T (fun c ↦ (runLabels cx p base uptr N cut Arena fa first c).map (RunStep.fn p)) runL0 d cs s) :
    RanTo T (pSteps cx p base uptr N cut Arena fa first) MerkleInst.l0 d cs (dropRun s) := by
  obtain ⟨ι, hι, rfl⟩ := h
  have e1 : workerSteps (fun c ↦ (runLabels cx p base uptr N cut Arena fa first c).map (RunStep.fn p)) T cs =
      ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap fun c ↦
        (runLabels cx p base uptr N cut Arena fa first c).map fun x ↦ (c, x)).map
          (List.map fun x ↦ liftStep x.1 (x.2.fn p)) := by
    simp only [workerSteps, List.map_map, Function.comp_def, List.map_flatMap]
  rw [e1] at hι
  obtain ⟨ι', h1, rfl⟩ := Interleaving.of_map _ hι
  have h2 := interleaving_filterMap (f := fun x : Claim × RunStep ↦ x.2.model.map (liftStep x.1)) h1
  have ec : ∀ c, ((runLabels cx p base uptr N cut Arena fa first c).map fun x ↦ (c, x)).filterMap
      (fun x : Claim × RunStep ↦ x.2.model.map (liftStep x.1)) =
        (pSteps cx p base uptr N cut Arena fa first c).map (liftStep c) := fun c ↦ by
    rw [← runLabels_model, List.map_filterMap, List.filterMap_map]
    rfl
  have el : ∀ l : List Claim, (l.flatMap fun c ↦ (runLabels cx p base uptr N cut Arena fa first c).map
      fun x ↦ (c, x)).filterMap (fun x : Claim × RunStep ↦ x.2.model.map (liftStep x.1)) =
        l.flatMap fun c ↦ (pSteps cx p base uptr N cut Arena fa first c).map (liftStep c) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, ih, ec]
  simp only [List.map_map, Function.comp_def, el] at h2
  exact ⟨_, h2, dropRun_steps ι' (d, runL0)⟩

end

/-! ## The flags' block and the ghost state -/

/-- **A block that no worker can free**: live, and in none of the `T` workers' own lists. -/
def FlagsHeld (T : Nat) (γ : Ghost) (b : BitVec 64 × Nat) : Prop := b ∈ γ.rt.live ∧ ∀ v < T, b ∉ γ.tok v

section
variable {T w : Nat} {γ γ' : Ghost} {d d' : DataMem} {b : BitVec 64 × Nat}

/-- **Each move keeps such a block**, whichever worker makes it. -/
theorem FlagsHeld.step (h : FlagsHeld T γ b) (hs : GhostStep w γ γ' d d') (hw : w < T) : FlagsHeld T γ' b := by
  obtain ⟨-, s2, s3, -, -, s6, -, -⟩ := hs
  refine ⟨(s3 b h.1).resolve_right (h.2 w hw), fun v hv hb ↦ ?_⟩
  by_cases e : v = w
  · rw [e] at hb
    exact (s6 b hb).elim (h.2 w hw) fun hn ↦ hn h.1
  · rw [s2 v e] at hb
    exact h.2 v hv hb

/-- **A new block is such a block**, if the move puts it in no worker's list: a block in a list was live. -/
theorem FlagsHeld.new [Kraken.Labels] {rt : Runtime} (hG : GhostOk rt T γ d) (hn : b ∉ γ.rt.live)
    (hl : b ∈ γ'.rt.live) (ht : ∀ v, γ'.tok v = γ.tok v) : FlagsHeld T γ' b :=
  ⟨hl, fun v hv hb ↦ hn (hG.2.1 v hv b (by rwa [ht v] at hb))⟩

/-- Its bytes are data memory, not the runtime's and not freed. -/
theorem FlagsHeld.bytes [Kraken.Labels] {rt : Runtime} (h : FlagsHeld T γ b) (hG : GhostOk rt T γ d) {i : Nat}
    (hi : i < b.2) : (d.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧ ¬γ.rt.own (b.1 + BitVec.ofNat 64 i) ∧
      ¬γ.gone (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, hla, -⟩, -, -, hg⟩ := hG
  exact ⟨(hla.2.2 b h.1).1 i hi, hla.1 b h.1 i hi,
    fun hq ↦ hg _ hq ⟨b, h.1, ProverAsm.Runtime.inRange_add hi⟩⟩

/-- **The ghost state holds of memory that changed off the runtime**, in bytes `W` that it does not own and that are no
byte of its GOT slots, each mapped byte still mapped. -/
theorem ghostOk_frame [Kraken.Labels] {rt : Runtime} {W : BitVec 64 → Prop} (hG : GhostOk rt T γ d)
    (hk : Kept d d') (hs : SameOutside d d' W) (hW : ∀ q, W q → ¬γ.rt.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) : GhostOk rt T γ d' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hG
  exact ⟨⟨rt.inv_frame _ _ _ h1 fun q hq ↦ hs q fun hw ↦ hW q hw hq,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h2 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h3 hs hgot⟩, h4⟩

end

/-! ## The representation -/

/-- The `Once` word's bytes are among the 20 bytes of the `OnceLock`'s words. -/
theorem word_in_lock {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 mbOnce) 4 q) :
    InRange (p + BitVec.ofNat 64 mbFlagsPtr) 20 q := by
  simp only [InRange, mbOnce, mbFlagsPtr] at h ⊢
  have := p.isLt
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

section
variable [Host]

/-- The builder's `Once` word. -/
abbrev lockWord (m0 : MachineData) : BitVec 64 := frameAt m0 1344 + BitVec.ofNat 64 mbOnce

/-- **Closed**: no claim has the call open; the word is INCOMPLETE or COMPLETE; memory represents the model's state, and
its flags' block, if there is one, is held. -/
structure RunClosed (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w : Nat) (M : DataMem) (γ : Ghost) (s : DataMem × (Claim → RLoc)) : Prop where
  idle : ∀ c, ¬Opens s c
  word : WordAt M (lockWord m0) 4 3 ∨ WordAt M (lockWord m0) 4 0
  rep : readPRepAt cx σ0 T sc lanes m0 pin a w M (dropRun s)
  held : ∀ b ∈ merkleHeap (frameAt m0 1344) M, FlagsHeld T γ b

/-- **Open**: claim `c`, and no other, has the call open; the word is RUNNING. The job's other bytes are those of a
memory `M0` with the word INCOMPLETE that represents the model's state. -/
structure RunOpen (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w : Nat) (M : DataMem) (s : DataMem × (Claim → RLoc)) (c : Claim) (M0 : DataMem) :
    Prop where
  one : ∀ c', Opens s c' ↔ c' = c
  run : OnceRunning M (lockWord m0)
  cold : WordAt M0 (lockWord m0) 4 3
  rep : readPRepAt cx σ0 T sc lanes m0 pin a w M0 (dropRun s)
  same : ∀ q, readJ m0 lanes pin q → ¬InRange (lockWord m0) 4 q → M.get? q = M0.get? q

/-- **Memory `M` and the ghost state `γ` represent the state `s`** of the model with the opener. -/
def RunRep (rt : Runtime) (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w : Nat) (M : DataMem) (γ : Ghost) (s : DataMem × (Claim → RLoc)) : Prop :=
  GhostOk rt T γ M ∧ (RunClosed cx σ0 T sc lanes m0 pin a w M γ s ∨
    ∃ c M0, RunOpen cx σ0 T sc lanes m0 pin a w M s c M0)

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}
  {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {M M' : DataMem} {γ γ' : Ghost}
  {s : DataMem × (Claim → RLoc)} {c : Claim}

/-! ### What it says -/

/-- An open representation has the model's flags not allocated. -/
theorem RunOpen.not_done {M0 : DataMem} (h : RunOpen cx σ0 T sc lanes m0 pin a w M s c M0) :
    ¬OnceDone (frameAt m0 1344) s.1 := fun ho ↦ by
  have h0 : OnceDone (frameAt m0 1344) M0 := (samePRep_once (J := readJ m0 lanes pin) readJ_header h.rep.1).mpr ho
  exact absurd (h.cold.2.symm.trans h0) (by decide)

/-- **At most one claim has the call open.** -/
theorem RunRep.one (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) {c' : Claim} (hc : Opens s c) (hc' : Opens s c') :
    c = c' := by
  rcases h.2 with h | ⟨c₀, M0, h⟩
  · exact absurd hc (h.idle c)
  · exact ((h.one c).mp hc).trans ((h.one c').mp hc').symm

/-- While a claim has the call open, the word is RUNNING and the model's flags are not allocated. -/
theorem RunRep.cold (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hc : Opens s c) :
    OnceRunning M (lockWord m0) ∧ ¬OnceDone (frameAt m0 1344) s.1 := by
  rcases h.2 with h | ⟨c₀, M0, h⟩
  · exact absurd hc (h.idle c)
  · exact ⟨h.run, h.not_done⟩

/-- **A RUNNING word has its opener.** -/
theorem RunRep.opener (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hr : OnceRunning M (lockWord m0)) :
    ∃ c, Opens s c := by
  rcases h.2 with h | ⟨c₀, M0, h⟩
  · rcases h.word with hw | hw
    · exact absurd (hr.val hw) (by decide)
    · exact absurd (hr.val hw) (by decide)
  · exact ⟨c₀, (h.one c₀).mpr rfl⟩

/-- With the word INCOMPLETE or COMPLETE no call is open. -/
theorem RunRep.closed (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s)
    (hw : WordAt M (lockWord m0) 4 3 ∨ WordAt M (lockWord m0) 4 0) :
    RunClosed cx σ0 T sc lanes m0 pin a w M γ s := by
  rcases h.2 with h | ⟨c₀, M0, h⟩
  · exact h
  · rcases hw with hw | hw
    · exact absurd (h.run.val hw) (by decide)
    · exact absurd (h.run.val hw) (by decide)

/-! ### The start and the moves -/

/-- **It holds at the start of a window**, no call open: memory represents the model's first state (`readPRepAt_init`),
the word is INCOMPLETE or COMPLETE, and the flags of an earlier window are held. -/
theorem RunRep.init (hG : GhostOk rt T γ M) (hw : WordAt M (lockWord m0) 4 3 ∨ WordAt M (lockWord m0) 4 0)
    (hR : readPRepAt cx σ0 T sc lanes m0 pin a w M (M, MerkleInst.l0))
    (hF : ∀ b ∈ merkleHeap (frameAt m0 1344) M, FlagsHeld T γ b) :
    RunRep rt cx σ0 T sc lanes m0 pin a w M γ (M, runL0) :=
  ⟨hG, .inl ⟨fun _ h ↦ (by cases h), hw, hR, hF⟩⟩

/-- **The begin**: claim `c` finds the word INCOMPLETE, and the move sets it RUNNING and changes no other byte of the
job. The model's step is `opens`. -/
theorem RunRep.begin (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hw : WordAt M (lockWord m0) 4 3)
    (hG : GhostOk rt T γ' M') (hr : OnceRunning M' (lockWord m0))
    (hk : ∀ q, readJ m0 lanes pin q → ¬InRange (lockWord m0) 4 q → M'.get? q = M.get? q) (c : Claim) :
    RunRep rt cx σ0 T sc lanes m0 pin a w M' γ' (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s) := by
  have hc := h.closed (.inl hw)
  have ho : ¬OnceDone (frameAt m0 1344) s.1 := fun ho ↦ by
    have h0 : OnceDone (frameAt m0 1344) M := (samePRep_once (J := readJ m0 lanes pin) readJ_header hc.rep.1).mpr ho
    exact absurd (hw.2.symm.trans h0) (by decide)
  refine ⟨hG, .inr ⟨c, M, fun c' ↦ ?_, hr, hw, by rw [dropRun_opens]; exact hc.rep, hk⟩⟩
  rw [opens_cold ho]
  unfold Opens
  by_cases e : c' = c
  · simp only [e, ↓reduceIte]
  · simp only [e, ↓reduceIte, iff_false]
    exact hc.idle c'

/-- **A move that changes no byte of the job**, the flags' block included: a claim's load of the word, its call that
returns at once, the opener's `calloc`, or its own stack. `hF` comes from the ghost state's step (`FlagsHeld.step`). -/
theorem RunRep.silent (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hG : GhostOk rt T γ' M')
    (hF : ∀ b, FlagsHeld T γ b → FlagsHeld T γ' b)
    (hk : ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q) :
    RunRep rt cx σ0 T sc lanes m0 pin a w M' γ' s := by
  have hhdr : ∀ q, Hdr (frameAt m0 1344) q → M'.get? q = M.get? q := fun q hq ↦ hk q (.inl (readJ_hdr hq))
  have hword : WordKept (lockWord m0) M M' := fun q hq ↦ hhdr q (hdr_of_sub (o := mbOnce) (n := 4) (by decide) hq)
  refine ⟨hG, h.2.imp (fun h ↦ ⟨h.idle, h.word.imp (·.kept hword) (·.kept hword),
    readPRepAt_reads w M M' (dropRun s) h.rep hk, fun b hb ↦ hF b (h.held b ?_)⟩) fun ⟨c, M0, h⟩ ↦
      ⟨c, M0, h.one, h.run.kept hword, h.cold, h.rep, fun q hq hn ↦ (hk q (.inl hq)).trans (h.same q hq hn)⟩⟩
  rwa [merkleHeap_hdr M M' hhdr] at hb

/-- **A change of the RUNNING word alone**, to its other value: a caller that waits sets a bit of it. -/
theorem RunRep.queued (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hc : Opens s c) (hG : GhostOk rt T γ' M')
    (hr : OnceRunning M' (lockWord m0))
    (hk : ∀ q, readJ m0 lanes pin q → ¬InRange (lockWord m0) 4 q → M'.get? q = M.get? q) :
    RunRep rt cx σ0 T sc lanes m0 pin a w M' γ' s := by
  rcases h.2 with h | ⟨c₀, M0, h⟩
  · exact absurd hc (h.idle c)
  · exact ⟨hG, .inr ⟨c₀, M0, h.one, hr, h.cold, h.rep, fun q hq hn ↦ (hk q hq hn).trans (h.same q hq hn)⟩⟩

/-- **The publication**: the opener has written the box, `G0` clear bytes at `f` in the job's arena, a held block, and
the move sets the word COMPLETE. No other byte of the job changed. The model's step is its allocation, for any task `t`
of the tree. After it memory represents the model's state with the flags allocated. -/
theorem RunRep.publish (hC : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hc : Opens s c) (hG : GhostOk rt T γ' M') {f : BitVec 64}
    (hf : NoWrap f cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (f + BitVec.ofNat 64 i))
    (hw : WordAt M' (lockWord m0) 4 0) (hp : WordAt M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 f.toNat)
    (hn : WordAt M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen) 8 cx.G0)
    (hz : ∀ i < cx.G0, M'.get? (f + BitVec.ofNat 64 i) = some 0) (hF : FlagsHeld T γ' (f, cx.G0))
    (hk : ∀ q, readJ m0 lanes pin q → ¬InRange (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 20 q →
      M'.get? q = M.get? q) {t : Nat} (ht : t < cx.G0) :
    RunRep rt cx σ0 T sc lanes m0 pin a w M' γ' (liftStep c (RunStep.fn (frameAt m0 1344)
      (.publishes (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t))) s) := by
  rcases h.2 with h | ⟨c₀, M0, h⟩
  · exact absurd hc (h.idle c)
  have hcold : ¬OnceDone (frameAt m0 1344) M0 := fun ho ↦ absurd (h.cold.2.symm.trans ho) (by decide)
  obtain ⟨-, hrep⟩ := samePRep_publish (layout_of_pin hC hS hps) hfa h.rep.1 hcold hf hw hp hn hz
    (fun q hq hn' ↦ (hk q hq hn').trans (h.same q hq fun hq' ↦ hn' (word_in_lock hq'))) c ht
  refine ⟨hG, .inl ⟨fun c' ho ↦ ?_, .inr hw, ?_, fun b hb ↦ ?_⟩⟩
  · unfold Opens liftStep at ho
    by_cases e : c' = c
    · simp only [e, ↓reduceIte, RunStep.fn, Bool.false_eq_true] at ho
    · simp only [e, ↓reduceIte] at ho
      exact e (((h.one c').mp ho).trans ((h.one c).mp hc).symm)
  · rw [dropRun_publishes]
    refine ⟨hrep, fun b hb ↦ ?_⟩
    refine .inl ((pstep_heap t ((dropRun s).1, (dropRun s).2 c) b hb).resolve_right fun hb' ↦ ?_)
    exact h.not_done (mem_merkleHeap_iff.mp hb').1
  · obtain ⟨-, rfl⟩ := mem_merkleHeap_iff.mp hb
    have e : flagsPtr (frameAt m0 1344) M' = f := by
      unfold flagsPtr; rw [hp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e' : flagsLen (frameAt m0 1344) M' = cx.G0 := hn.2
    rw [e, e']
    exact hF

/-- **The begin and the allocation of a claim that comes late do nothing**: with the flags allocated, both steps leave
the state. -/
theorem RunRep.late (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hw : WordAt M (lockWord m0) 4 0) (c : Claim)
    (t : Nat) : liftStep c (RunStep.fn (frameAt m0 1344) .opens) s = s ∧
      liftStep c (RunStep.fn (frameAt m0 1344)
        (.publishes (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t))) s = s := by
  have hc := h.closed (.inr hw)
  have ho : OnceDone (frameAt m0 1344) s.1 := (samePRep_once (J := readJ m0 lanes pin) readJ_header hc.rep.1).mp hw.2
  refine ⟨opens_done ho, ?_⟩
  have e : pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t (s.1, (s.2 c).1) =
      (s.1, (s.2 c).1) := by
    unfold pstep preClaim
    dsimp only
    rw [ite_eq_left ho, ite_self]
  have hfl : (s.2 c).2 = false := Bool.eq_false_iff.mpr (hc.idle c)
  have e2 : RunStep.fn (frameAt m0 1344)
      (.publishes (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t)) (s.1, s.2 c) =
        (s.1, s.2 c) :=
    Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg Prod.snd e :) hfl.symm)
  simp only [liftStep, e2]
  refine Prod.ext rfl (funext fun c' ↦ ?_)
  by_cases h' : c' = c <;> simp only [h', ↓reduceIte]

/-- **A step of the published model**, with no call open: the new memory represents the model's new state (`hR`), it has
the word as before, and its flags' block is held. -/
theorem RunRep.step (h : RunClosed cx σ0 T sc lanes m0 pin a w M γ s) (hG : GhostOk rt T γ' M')
    (hw : WordKept (lockWord m0) M M') {f : DataMem × MLoc → DataMem × MLoc}
    (hR : readPRepAt cx σ0 T sc lanes m0 pin a w M' (liftStep c f (dropRun s)))
    (hF : ∀ b ∈ merkleHeap (frameAt m0 1344) M', FlagsHeld T γ' b) :
    RunRep rt cx σ0 T sc lanes m0 pin a w M' γ' (liftStep c (RunStep.fn (frameAt m0 1344) (.run f)) s) := by
  refine ⟨hG, .inl ⟨fun c' ho ↦ ?_, h.word.imp (·.kept hw) (·.kept hw), by rw [dropRun_run]; exact hR, hF⟩⟩
  unfold Opens liftStep at ho
  by_cases e : c' = c
  · simp only [e, ↓reduceIte, RunStep.fn] at ho
    exact h.idle c ho
  · simp only [e, ↓reduceIte] at ho
    exact h.idle c' ho

end

end

#guard_axioms ranTo_drop
#guard_axioms FlagsHeld.step
#guard_axioms ghostOk_frame
#guard_axioms RunRep.init
#guard_axioms RunRep.begin
#guard_axioms RunRep.silent
#guard_axioms RunRep.queued
#guard_axioms RunRep.publish
#guard_axioms RunRep.late
#guard_axioms RunRep.step

end ProverAsm.Commit.X64.Keep
