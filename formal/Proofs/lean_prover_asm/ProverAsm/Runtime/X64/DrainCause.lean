module

public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.LocalJob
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

- **`CauseStops`**, `EachCause`: a family of stops names the set `Cs`; a premise on claims for each cause. `because_of h`: a structure at the host with another cause.
- **`Safe.because`**: a job that is safe at the host is safe for each cause `short` that has the host's.

So the function's own statement stays as it is, and its claims are shown at `Host.because short` for each `short`.
-/

namespace ProverAsm.Runtime

open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **The facts `h`, a structure at the host, at the host with another cause**: for a structure whose fields do not name the cause. -/
macro "because_of " h:ident : tactic => `(tactic| (cases $h:ident; constructor <;> assumption))

/-- `because_of h at short`: at the host with the cause `short`. -/
macro "because_of " h:ident " at " short:term : tactic => `(tactic| (cases $h:ident; letI : Host := Host.because $short; constructor <;> assumption))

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

/-! ## A premise on claims, for each cause -/

/-- **The family `stop` names the stops `Cs`**: with a cause that the host has, each is in `Cs`; with any cause it is in `Cs`, or a stop that ends the process. -/
structure CauseStops (stop : Prop → MachineState → Prop) (Cs : MachineState → Prop) : Prop where
  here : ∀ short : Prop, (short → Host.refuses) → ∀ st, stop short st → Cs st
  ends : ∀ short st, stop short st → Cs st ∨ AtStop st ∧ AbortStop st

section
variable {stop stop' : Prop → MachineState → Prop} {Cs' : MachineState → Prop}

/-- Stops with no cause in them. -/
theorem CauseStops.plain : CauseStops (fun _ ↦ Cs) Cs := ⟨fun _ _ _ ↦ id, fun _ _ ↦ .inl⟩

theorem CauseStops.none : CauseStops (fun _ _ ↦ False) Cs := ⟨fun _ _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

theorem CauseStops.mono (h : CauseStops stop Cs) (hs : ∀ st, Cs st → Cs' st) : CauseStops stop Cs' :=
  ⟨fun short h1 st h2 ↦ hs st (h.here short h1 st h2), fun short st h1 ↦ (h.ends short st h1).imp_left (hs st)⟩

theorem CauseStops.or (h : CauseStops stop Cs) (h' : CauseStops stop' Cs) : CauseStops (fun short st ↦ stop short st ∨ stop' short st) Cs :=
  ⟨fun short h1 st h2 ↦ h2.elim (h.here short h1 st) (h'.here short h1 st), fun short st h2 ↦ h2.elim (h.ends short st) (h'.ends short st)⟩

/-- The contract of the pool takes the stops `stop`, with `Cs` beside them. -/
theorem CauseStops.ok (h : CauseStops stop Cs) (hs : StopsOk Cs) (short : Prop) : StopsOk fun st ↦ stop short st ∨ Cs st :=
  ⟨fun st h1 ↦ h1.elim (fun h1 ↦ (h.ends _ _ h1).elim (hs.1 st) (·.1)) (hs.1 st),
    hs.2.imp (fun h2 st h1 ↦ h1.elim (fun h1 ↦ (h.ends _ _ h1).elim (h2 st) (·.2)) (h2 st)) fun h2 st h1 ↦ .inr (h2 st h1)⟩

/-- **A stop of the dispatch is in `Cs`.** -/
theorem CauseStops.drain (h : CauseStops stop Cs) {st : MachineState} (hs : DrainStop (fun short st ↦ stop short st ∨ Cs st) st) : Cs st :=
  have ⟨short, h1, h2⟩ := hs
  h2.elim (h.here short h1 st) id

theorem CauseStops.alloc : CauseStops (fun short ↦ allocN (Host.because short)) (allocN H) := ⟨fun short hs _ ↦ allocN_here short hs, fun short st h ↦ .inr (allocN_ok short st h)⟩

/-- The failed calls `calls`. -/
theorem CauseStops.null {calls : Host → List LibSite} (hex : ∀ H, @AllocExits H (calls H)) (hc : ∀ short, (short → Host.refuses) → SameCalls (calls (Host.because short)) (calls H)) :
    CauseStops (fun short ↦ nullN calls (Host.because short)) (ClaimNull (calls H)) := ⟨fun short hs _ ↦ nullN_here hc short hs, fun short st h ↦ .inr (nullN_ok hex short st h)⟩

/-- The failed calls `calls`, and the end of the process in the C library. -/
theorem CauseStops.claim {calls : Host → List LibSite} (hex : ∀ H, @AllocExits H (calls H)) (hc : ∀ short, (short → Host.refuses) → SameCalls (calls (Host.because short)) (calls H)) :
    CauseStops (fun short ↦ @ClaimStop (Host.because short) (calls (Host.because short))) (ClaimStop (calls H)) :=
  ⟨fun short hs st h ↦ h.imp ((CauseStops.null hex hc).here short hs st) (.imp_right hs), fun short st h ↦ .inr (h.elim (nullN_ok hex short st) fun h ↦ ⟨⟨"abort", List.mem_cons_self, h.1⟩, .inl ⟨_, by simp [abortEntries], h.1⟩⟩)⟩

/-- **A premise `C` on claims, with the stops `Cs`, for each cause.** A premise that files pass on keeps its form if its definition is changed to this. -/
@[expose] def EachCause (C : Host → (MachineState → Prop) → Prop) (Cs : MachineState → Prop) : Prop := ∃ stop : Prop → MachineState → Prop, CauseStops stop Cs ∧ ∀ short : Prop, C (Host.because short) (stop short)

/-- On the caller's own thread: the premise at the host. -/
theorem EachCause.here {C : Host → (MachineState → Prop) → Prop} (h : EachCause C Cs) (mono : ∀ s s' : MachineState → Prop, (∀ st, s st → s' st) → C H s → C H s') : C H Cs :=
  have ⟨_, h1, h2⟩ := h
  mono _ _ (h1.here Host.refuses id) (h2 Host.refuses)

theorem EachCause.mono {C : Host → (MachineState → Prop) → Prop} (h : EachCause C Cs) (hs : ∀ st, Cs st → Cs' st) : EachCause C Cs' := have ⟨stop, h1, h2⟩ := h; ⟨stop, h1.mono hs, h2⟩

end

/-! ## A job that is safe for the host's own cause -/

/-- What the library may answer with the cause `short` it may answer at the host, where `short` has the host's cause. So a claim's call that is safe at the host is safe with `short`. -/
theorem RtCallIn.because {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {stop : MachineState → Prop} {st : MachineState} {post : MachineState → Prop} (short : Prop) (hs : short → Host.refuses)
    (h : RtCallIn rt tb Rd Wr stop st post) : @RtCallIn (Host.because short) rt tb Rd Wr stop st post := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · obtain ⟨S, σ, h1, h2, h3, h4, hd, h5, h6, h7⟩ := h
    exact .inr (.inl ⟨S, σ, h1, h2, h3, h4, hd, h5, h6, fun st' h' hr ↦ h7 st' h' (hs hr)⟩)
  · obtain ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact .inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' ⟨a, b, ⟨σ', g1, g3⟩, d⟩ ↦
      h7 st' ⟨a, b, ⟨σ', g1.imp_right fun g ↦ ⟨g.1, g.2.1, g.2.2.1, hs g.2.2.2⟩, g3⟩, d⟩⟩))
  · obtain ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact .inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' ⟨a, b, ⟨σ', g1, g2, g3⟩, d⟩ ↦
      h7 st' ⟨a, b, ⟨σ', g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, hs g.2.2⟩, g3⟩, d⟩⟩)))
  · obtain ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact .inr (.inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' ⟨a, b, ⟨σ', ⟨g1, g2, g3⟩, g5⟩, d⟩ ↦
      h7 st' ⟨a, b, ⟨σ', ⟨g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, hs g.2.2⟩, g3⟩, g5⟩, d⟩⟩)))

/-- The same for `realloc`. -/
theorem ReallocIn.because {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : (BitVec 64 → Prop) → MachineState → Prop} (short : Prop) (hs : short → Host.refuses)
    (h : ReallocIn rt Rd Wr st post) : @ReallocIn (Host.because short) rt Rd Wr st post := by
  obtain ⟨S, σ, n0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨S, σ, n0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun st' ⟨a, b, ⟨σ', g1, g3⟩, d⟩ ↦
    h11 st' ⟨a, b, ⟨σ', g1.imp_left fun g ↦ ⟨g.1, g.2.1, g.2.2.1, hs g.2.2.2⟩, g3⟩, d⟩⟩

/-- The same for the end of a segment. -/
theorem SegEnd.because {exe : Executable} {stop : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {on : Option OnceRun} {Rd Wr oR oW held Sh : BitVec 64 → Prop} {st : MachineState}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (short : Prop) (hs : short → Host.refuses) (h : SegEnd exe rt tb on Rd Wr oR oW held Sh stop st G) :
    @SegEnd (Host.because short) exe rt tb on Rd Wr oR oW held Sh stop st G :=
  .imp_right (.imp_right (.imp_right (.imp (ReallocIn.because short hs) (.imp_left (RtCallIn.because short hs))))) h

/-- **A job that is safe at the host is safe for each cause `short` that has the host's**: fewer answers are possible. Its stops do not name the cause. -/
theorem Safe.because {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot} (short : Prop) (hs : short → Host.refuses) (h : Safe D Post Inv fp) :
    @Safe (Host.because short) D Post X Inv fp :=
  @Safe.mk (Host.because short) D Post X Inv fp h.init h.good h.start
    (fun x C w r k h1 h2 h3 ↦ Eventually.monoR (h.move x C w r k h1 h2 h3) fun _ h ↦ h.imp_right (SegEnd.because short hs)) h.ret h.fin

end

public section

/-! ## The entry's facts with other stops -/

theorem LocalJob.EntryOk.toStop [Kraken.Labels] {D : Disp} (h : LocalJob.EntryOk D) (stop : MachineState → Prop) : LocalJob.EntryOk { D with stop } := by
  because_of h

theorem BarFix.toStop [Kraken.Labels] {D : Disp} (h : BarFix D) (stop : MachineState → Prop) : BarFix { D with stop } := by
  because_of h

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.orCause_ok
#guard_axioms ProverAsm.Runtime.DrainStop.stop
#guard_axioms ProverAsm.Runtime.Safe.because
