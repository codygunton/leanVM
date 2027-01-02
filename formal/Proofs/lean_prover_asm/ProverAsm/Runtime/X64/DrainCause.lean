module

public import Bridge.ProverAsm.Statement.Runtime.Machine
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# The stops of a dispatch, with their cause

`DrainSpecMachine` asks that a job is safe for each truth value `short` of "a claim's request for memory got none", with the stops `stop short`, and says of a stop that it is a `DrainStop`. A function that dispatches names its stops once, by a
set `Cs`, which holds each failure with `Host.refuses`.

- `orCause N Cs`: the stops of the claims: `N`, a failure that names `Host.refuses` (`AllocAbort`, `ClaimNull`), here with `short` in its place, or one of `Cs`.
- `orCause_ok`: they are stops that the contract takes. **`DrainStop.stop`**: a stop of the dispatch is then one of `Cs`.

So the function's own statement stays as it is, and its claims are shown at `Host.because short` for each `short`.
-/

namespace ProverAsm.Runtime

open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **The stops of a job's claims, for the cause `short`**: a failure `N` with this cause, or one of `Cs`. -/
def orCause [Host] (N : Host → MachineState → Prop) (Cs : MachineState → Prop) (short : Prop) (st : MachineState) : Prop := N (Host.because short) st ∨ Cs st

/-- A failed allocation, as a predicate of the host. -/
abbrev allocN (H : Host) (st : MachineState) : Prop := @AllocAbort H st

/-- A failed call among `calls`, as a predicate of the host. -/
abbrev nullN (calls : Host → List LibSite) (H : Host) (st : MachineState) : Prop := @ClaimNull H (calls H) st

end

public section

variable [H : Host] {N : Host → MachineState → Prop} {Cs : MachineState → Prop}

/-- The contract takes these stops. -/
theorem orCause_ok (hN : ∀ short st, N (Host.because short) st → AtStop st ∧ AbortStop st) (h : StopsOk Cs) (short : Prop) : StopsOk (orCause N Cs short) :=
  ⟨fun st hs ↦ hs.elim (fun h ↦ (hN _ _ h).1) (h.1 st), h.2.imp (fun h st hs ↦ hs.elim (fun h ↦ (hN _ _ h).2) (h st)) fun h st hs ↦ .inr (h st hs)⟩

/-- **A stop of the dispatch is one of the function's stops.** -/
theorem DrainStop.stop {st : MachineState} (h : DrainStop (orCause N Cs) st) (hN : ∀ short, (short → Host.refuses) → N (Host.because short) st → N H st) (hc : N H st → Cs st) : Cs st :=
  have ⟨short, h1, h2⟩ := h
  h2.elim (fun h ↦ hc (hN short h1 h)) id

/-- A stop of a dispatch whose claims name no cause. -/
theorem DrainStop.plain {st : MachineState} (h : DrainStop (fun _ ↦ Cs) st) : Cs st := have ⟨_, _, h⟩ := h; h

theorem allocN_ok (short : Prop) (st : MachineState) (h : allocN (Host.because short) st) : AtStop st ∧ AbortStop st := ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1, h.2.1⟩

/-- A failed allocation with the cause `short` is one with `Host.refuses`. -/
theorem allocN_here {st : MachineState} (short : Prop) (hs : short → Host.refuses) (h : allocN (Host.because short) st) : allocN H st := ⟨h.1, h.2.1, hs h.2.2⟩

/-- The contract takes the stops at a failed call, where each call's exit is the allocator's failure. -/
theorem nullN_ok {calls : Host → List LibSite} (hex : ∀ H, @AllocExits H (calls H)) (short : Prop) (st : MachineState) (h : nullN calls (Host.because short) st) : AtStop st ∧ AbortStop st := by
  have h1 := @ClaimNull.alloc (Host.because short) _ _ (hex _) h
  exact ⟨@AllocStop.atStop (Host.because short) _ h1, @AllocStop.abortStop (Host.because short) _ h1⟩

/-- The runs do not name the cause of a refusal. -/
theorem Reaches.here {short : Prop} {a b : MachineState} (h : @Reaches (Host.because short) a b) : Reaches a b := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ ih => exact .step h1 h2 ih

/-- The call `s'` is the call `s`, and its exit holds where that of `s` does. -/
structure LibSite.To (s s' : LibSite) : Prop where
  ret : s'.ret = s.ret
  fails : ∀ v, s.fails v → s'.fails v
  exit : ∀ st, s.exit st → s'.exit st

/-- The two lists have the same calls, in their order (`LibSite.To`). -/
inductive SameCalls : List LibSite → List LibSite → Prop where
  | nil : SameCalls [] []
  | cons {s s' : LibSite} {l l' : List LibSite} : LibSite.To s s' → SameCalls l l' → SameCalls (s :: l) (s' :: l')

/-- A call whose exit is a failed `Vec` allocation. -/
theorem LibSite.vecTo {l : Label} {r : Int64} (short : Prop) (hs : short → Host.refuses) : LibSite.To (.c l r (@VecExit (Host.because short))) (.c l r VecExit) :=
  ⟨rfl, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.1, hs h.2.2⟩⟩

/-- A failed call among `calls` with the cause `short` is one with `Host.refuses`. -/
theorem nullN_here {calls : Host → List LibSite} (hc : ∀ short, (short → Host.refuses) → SameCalls (calls (Host.because short)) (calls H)) {st : MachineState} (short : Prop)
    (hs : short → Host.refuses) (h : nullN calls (Host.because short) st) : nullN calls H st := by
  have go : ∀ {l l' : List LibSite}, SameCalls l l' → ∀ s ∈ l, ∃ s' ∈ l', LibSite.To s s' := by
    intro l l' h
    induction h with
    | nil => exact fun _ h ↦ nomatch h
    | cons h1 _ ih =>
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨_, List.mem_cons_self, h1⟩
      · obtain ⟨s', h2, h3⟩ := ih s hs
        exact ⟨s', List.mem_cons_of_mem _ h2, h3⟩
  obtain ⟨s, h1, r, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨s', h7, h8⟩ := go (hc short hs) s h1
  exact ⟨s', h7, r, h2.trans h8.ret.symm, h8.fails _ h3, h4.here, h8.exit _ h5, hs h6⟩

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.orCause_ok
#guard_axioms ProverAsm.Runtime.DrainStop.stop
