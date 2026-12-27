module

public import ProverAsm.Commit.X64.Keep.RunRep
import ProverAsm.Heavy

/-!
# The model's opener is the machine's open call

`RunRep` records in the model's state which claim has the call of `Once::call` open. The machine records it too:
`Running.once`, the argument `Option OnceRun` of `CodeSteps.At`. This module links the two.

- `OnLink`: a claim's record and its flag say the same, and the open call is on the builder's word. Each boundary of a
  sink call has it.
- `RunRep.idle_other`: if one claim's record has an open call, another claim's record has none.
- `RunRep.held_of_running`: a claim that finds the word RUNNING, its own call not open, is told by `CodeSteps.seg` that
  the word is held. So it can wait (`OnceInit.once_wait`). `RunRep.not_held`: an INCOMPLETE or COMPLETE word is not
  held.
- `Linked`, `RunRep.phase`: at a state of the machine whose claims have `OnLink`, the word has the phase of
  `Runtime/OncePhase.lean`: `1` if and only if a claim is the opener.
- `RunRep.other`: while a claim has the call open, a segment of another claim is the identity on the model. Such a
  segment has no step, or it is the begin alone, or it is after the claim found the flags allocated. The first is the
  identity. The other two cannot be: the new state would have two openers, or the flags are not allocated yet.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **Claim `c`'s open call `on` on the machine is its flag in the model**, and the call is on the builder's word. -/
structure OnLink (m0 : MachineData) (s : DataMem × (Claim → RLoc)) (c : Claim) (on : Option OnceRun) : Prop where
  flag : Opens s c ↔ on ≠ none
  word : ∀ o, on = some o → reg o.m .rdi = lockWord m0

/-- **The machine's open calls are the model's openers**: each running claim has `OnLink`, and each opener runs. -/
structure Linked (m0 : MachineData) (C : Conf) (s : DataMem × (Claim → RLoc)) : Prop where
  run : ∀ w r, C.thr w = some r → r.c.worker = w ∧ OnLink m0 s r.c r.once
  open_ : ∀ c, Opens s c → ∃ w r, C.thr w = some r ∧ r.c = c

section
variable {m0 : MachineData} {s : DataMem × (Claim → RLoc)} {c c' : Claim} {on on' : Option OnceRun} {o : OnceRun}

theorem OnLink.idle (h : ¬Opens s c) : OnLink m0 s c none :=
  ⟨⟨fun h' ↦ absurd h' h, fun h' ↦ absurd rfl h'⟩, fun _ h ↦ by cases h⟩

theorem OnLink.opener (h : Opens s c) (hw : reg o.m .rdi = lockWord m0) : OnLink m0 s c (some o) :=
  ⟨⟨fun _ h ↦ (by cases h), fun _ ↦ h⟩, fun _ h ↦ by cases h; exact hw⟩

theorem OnLink.opens (h : OnLink m0 s c (some o)) : Opens s c :=
  h.flag.mpr fun h ↦ by cases h

theorem OnLink.none_of (h : OnLink m0 s c on) (hc : ¬Opens s c) : on = none := by
  cases on with
  | none => rfl
  | some _ => exact absurd h.opens hc

end

section
variable [Host] {rt : Runtime} {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {lanes : Nat} {pin : JPins}
  {cx : Ctx} {a : BitVec 64} {w : Nat} {M M' : DataMem} {γ γ' : Ghost} {s : DataMem × (Claim → RLoc)} {c c' : Claim}

/-- **Two claims do not have the call open at once**, in the machine's records. -/
theorem RunRep.idle_other (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hne : c ≠ c') {o : OnceRun}
    {on' : Option OnceRun} (hc : OnLink m0 s c (some o)) (hc' : OnLink m0 s c' on') : on' = none :=
  hc'.none_of fun h' ↦ hne (h.one hc.opens h')

/-- **A RUNNING word that is not the claim's own is held by another claim**. The premise `hh` is what `CodeSteps.seg`
says of each other claim that has taken a step: it has returned, and its call is not open, or it is at a boundary, and
the word of its open call is held. -/
theorem RunRep.held_of_running (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s)
    (hr : OnceRunning M (lockWord m0)) (hc : ¬Opens s c) {held : BitVec 64 → Prop}
    (hh : ∀ c', s.2 c' ≠ runL0 c' → c' = c ∨ ¬Opens s c' ∨
      ∃ on', OnLink m0 s c' on' ∧ ∀ o, on' = some o → held (reg o.m .rdi)) : held (lockWord m0) := by
  obtain ⟨c', hc'⟩ := h.opener hr
  have hs : s.2 c' ≠ runL0 c' := fun e ↦ by
    unfold Opens at hc'
    rw [e] at hc'
    cases hc'
  rcases hh c' hs with rfl | h' | ⟨on', hl, ho⟩
  · exact absurd hc' hc
  · exact absurd hc' h'
  · cases on' with
    | none => exact absurd rfl (hl.flag.mp hc')
    | some o =>
      have hw := ho o rfl
      rwa [hl.word o rfl] at hw

/-- **An INCOMPLETE or COMPLETE word is not held**, nor is any other word. The premise `hh` is what `CodeSteps.seg` says
of a held word: another claim has a call open on it. -/
theorem RunRep.not_held (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s)
    (hw : WordAt M (lockWord m0) 4 3 ∨ WordAt M (lockWord m0) 4 0) {held : BitVec 64 → Prop}
    (hh : ∀ b, held b → ∃ c' o, OnLink m0 s c' (some o) ∧ reg o.m .rdi = b) (b : BitVec 64) : ¬held b := fun hb ↦ by
  obtain ⟨c', o, hl, -⟩ := hh b hb
  exact (h.closed hw).idle c' hl.opens

/-- **The word's phase on the machine is the model's**: `1` if and only if a claim is the opener. -/
theorem RunRep.phase {C : Conf} (h : RunRep rt cx σ0 T sc lanes m0 pin a w C.mem γ s) (hl : Linked m0 C s) :
    ∃ n, OncePhase (lockWord m0) C n ∧ (n = 1 ↔ ∃ c, Opens s c) := by
  have hopen : ∀ v, CallOpen C (lockWord m0) v → ∃ c, Opens s c ∧ c.worker = v := by
    rintro v ⟨r, o, hr, ho, -⟩
    obtain ⟨hv, hlr⟩ := hl.run v r hr
    rw [ho] at hlr
    exact ⟨r.c, hlr.opens, hv⟩
  rcases h.2 with hC | ⟨c, M0, hO⟩
  · have no : ∀ v, ¬CallOpen C (lockWord m0) v := fun v hv ↦ by
      obtain ⟨c, hc, -⟩ := hopen v hv
      exact hC.idle c hc
    have hno : ¬∃ c, Opens s c := fun ⟨c, hc⟩ ↦ hC.idle c hc
    rcases hC.word with hw | hw
    · exact ⟨0, .fresh hw no, fun e ↦ absurd e (by decide), fun e ↦ absurd e hno⟩
    · exact ⟨2, .done hw no, fun e ↦ absurd e (by decide), fun e ↦ absurd e hno⟩
  · have hc : Opens s c := (hO.one c).mpr rfl
    obtain ⟨v, r, hr, rfl⟩ := hl.open_ c hc
    obtain ⟨hv, hlr⟩ := hl.run v r hr
    refine ⟨1, .run hO.run ⟨v, fun u ↦ ⟨fun hu ↦ ?_, fun e ↦ ?_⟩⟩, fun _ ↦ ⟨r.c, hc⟩, fun _ ↦ rfl⟩
    · obtain ⟨c', hc', rfl⟩ := hopen u hu
      rw [(hO.one c').mp hc', hv]
    · subst e
      cases ho : r.once with
      | none => exact absurd ho (hlr.flag.mp hc)
      | some o => exact ⟨r, o, hr, ho, hlr.word o ho⟩

/-! ## The other claims' steps while a call is open -/

/-- **Another claim cannot begin while the call is open**: no memory represents the state after its begin. -/
theorem RunRep.not_begin (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hc : Opens s c) (hne : c' ≠ c)
    (h' : RunRep rt cx σ0 T sc lanes m0 pin a w M' γ'
      (liftStep c' (RunStep.fn (frameAt m0 1344) .opens) s)) : False := by
  rw [opens_cold (h.cold hc).2] at h'
  refine hne (h'.one (c := c') (c' := c) ?_ ?_)
  · unfold Opens
    simp only [↓reduceIte]
  · unfold Opens
    simp only [Ne.symm hne, ↓reduceIte]
    exact hc

/-- **While claim `c` has the call open, a segment of another claim is the identity on the model.** The segment `l` has
no step, or it is the begin alone, or the claim is past the call (`OnceDone`). `h'` is what the field `stable` gives:
memory represents the state after the segment. -/
theorem RunRep.other (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hc : Opens s c) (hne : c' ≠ c)
    {l : List RunStep} (hl : l = [] ∨ l = [.opens] ∨ OnceDone (frameAt m0 1344) s.1)
    (h' : RunRep rt cx σ0 T sc lanes m0 pin a w M' γ'
      (runSteps ((l.map (RunStep.fn (frameAt m0 1344))).map (liftStep c')) s)) :
    runSteps ((l.map (RunStep.fn (frameAt m0 1344))).map (liftStep c')) s = s := by
  rcases hl with rfl | rfl | hl
  · rfl
  · exact (h.not_begin hc hne h').elim
  · exact absurd hl (h.cold hc).2

end

end

#guard_axioms RunRep.idle_other
#guard_axioms RunRep.held_of_running
#guard_axioms RunRep.not_held
#guard_axioms RunRep.phase
#guard_axioms RunRep.other

end ProverAsm.Commit.X64.Keep
