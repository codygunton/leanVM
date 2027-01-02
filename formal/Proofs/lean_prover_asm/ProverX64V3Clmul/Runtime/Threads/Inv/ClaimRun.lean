import ProverX64V3Clmul.Runtime.Threads.Inv.Window

/-!
# `WinInst.claims`: a claim's state as a run of steps within a rely

The claims' sequential facts (`SitePrem.claimsRun`, `SeqOffLib.Claims`) speak of the claim's run in isolation. Their
end is of the whole memory, so a claim's state in the invariant cannot be "a state of that run": the other threads
change bytes outside the claim's footprint meanwhile. The frame-stable form is the window route's: the run as
`Eventually (StepA .. Rel Lg) Q` (`Site.eventually_runStepIn`, `Lift.eventually_rel`), for a rely `Rel` of agreement
on the claim's bytes and the claimer's private bytes. A thread stands in it when its state is a state `s` of such
a run, but for memory, its view related to `s`'s memory by `Rel` (`Lift.At`): `ClaimProg`.

- `moves_end`: a move of a thread standing where a step within `Rel` stands (`StepAt`) is an end of the step, and
  the view after it is that end's memory;
- `prog_frame`: `ClaimProg` stays when the view changes within `Rel` (`Gen.Claims.frame`);
- `prog_step`: a move from `ClaimProg` not at the run's end stays in `ClaimProg` (`Gen.Claims.step`); `prog_done`: a
  move out of the claim, which lands at the run's end, gives the claim's post (`Gen.Claims.done`);
- `claims_of`: `Gen.Claims` with `Prog := ClaimProg`, from one-step facts of the instance: the rely holds across
  agreement on the claim's and the claimer's private bytes, the claim's first step starts its run (`hstart`), a
  thread in the claim is not at the run's end (`hnq`) and leaves it only there (`hend`), and the end gives `Post`.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt StepA At EndIn)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

local notation "A" => arch lib Call Spawn

/-- **A move of a thread standing where a step within `R` stands is an end of the step**: from a view `d` that the
step's memory relates to by `R`, the library's state in `Lg`, every successor is an end within `R` (`EndIn`), and the
view after it, `d` with the move's entries, is the end's memory. -/
theorem moves_end {tb : BitVec 64} {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}
    {s : MachineState} {mid : MachineState → Prop} (hs : StepAt lib Call Spawn tb F R Lg s mid)
    {l0 : MachineState} {d : DataMem} (hv : view l0 d = view s d) (hR : R s.data.dmem d)
    {g g' : G} {l : MachineState} {es : List Ent} (hLg : Lg g) (hm : Moves A tb g (l0, d) g' (l, es)) :
    (A).view d es = l.data.dmem ∧ EndIn R mid l := by
  have hpc : l0.pc = s.pc := congrArg (·.pc) hv
  refine hm.2 (fun _ x ↦ (A).view d x.2 = x.1.data.dmem ∧ EndIn R mid x.1) ?_
  rcases hs with ⟨hl, hs⟩ | ⟨hl, -, hs⟩
  · refine .inr ⟨fun h ↦ hl (hpc ▸ h), ?_⟩
    show stepS Host.exe (view l0 d) fun st _ ws ↦ ∀ cs, Changed (ntAt l0.pc) d st.data.dmem ws cs →
      (A).view d ((if sfAt l0.pc then [fenceEnt] else []) ++ entriesOf (ntAt l0.pc) ws st.data.dmem ++ cs) =
        st.data.dmem ∧ EndIn R mid st
    rw [hv, hpc]
    exact stepS.mono (fun st _ ws h cs hcs ↦ ⟨view_entries hcs _, h.1.1⟩) (hs d hR)
  · refine .inl ⟨hpc ▸ hl, ?_⟩
    show Call.call tb g (view l0 d) fun g' st ↦
      ∀ es, LibEntries d st.data.dmem (fun q ↦ Call.wr tb g (view l0 d) q ∨ Call.own g q ∨ Call.own g' q)
        (Call.fenced tb g (view l0 d)) es → (A).view d es = st.data.dmem ∧ EndIn R mid st
    rw [hv]
    obtain ⟨-, -, -, -, -, -, hcall⟩ := hs g d hLg hR
    exact hcall _ fun g' st _ he _ es hes ↦ ⟨hes.1, he⟩

variable (lib Call Spawn) in
/-- **A claim's state in the invariant**: the thread, at `l` with the pointer `tb` and the view `m`, stands where a
state `s` of a run within the rely `Rel` to `Q` stands (`At`): its steps are `StepA` (within `Rel`, writing no byte of
`F`, its calls within `W`, reading only `Rd`), from the library's states in `Lg`. -/
def ClaimProg (tb : BitVec 64) (F W Rd : BitVec 64 → Prop) (Rel : DataMem → DataMem → Prop) (Lg : G → Prop)
    (Q : MachineState → Prop) (l : MachineState) (m : DataMem) : Prop :=
  ∃ s, At Rel ⟨l, tb, .run⟩ m s ∧ Eventually (StepA lib Call Spawn tb F W Rd Rel Lg) Q s

variable {tb : BitVec 64} {F W Rd : BitVec 64 → Prop} {Rel : DataMem → DataMem → Prop} {Lg : G → Prop}
  {Q : MachineState → Prop}

/-- **`ClaimProg` stays when the view changes within a transitive rely** (`Gen.Claims.frame`). -/
theorem prog_frame (htr : ∀ a b c, Rel a b → Rel b c → Rel a c) {l : MachineState} {m m' : DataMem}
    (h : ClaimProg lib Call Spawn tb F W Rd Rel Lg Q l m) (hm : Rel m m') :
    ClaimProg lib Call Spawn tb F W Rd Rel Lg Q l m' :=
  let ⟨s, hat, hev⟩ := h
  ⟨s, hat.move htr hm, hev⟩

/-- **A move from `ClaimProg`, not at the run's end, stays in `ClaimProg`** (`Gen.Claims.step`), on the view after
it, the library's state before it in `Lg`. -/
theorem prog_step {l0 l : MachineState} {m : DataMem} {g g' : G} {es : List Ent}
    (h : ClaimProg lib Call Spawn tb F W Rd Rel Lg Q l0 m)
    (hnq : ∀ s, At Rel ⟨l0, tb, .run⟩ m s → ¬ Q s) (hLg : Lg g) (hmv : Moves A tb g (l0, m) g' (l, es)) :
    ClaimProg lib Call Spawn tb F W Rd Rel Lg Q l ((A).view m es) := by
  obtain ⟨s, hat, hev⟩ := h
  cases hev with
  | done _ hq => exact absurd hq (hnq s hat)
  | step _ mid hs hrest =>
    obtain ⟨hv, ⟨m₁, hmid, hR₁, heq⟩⟩ := moves_end hs.1 hat.1 hat.2 hLg hmv
    refine ⟨⟨m₁, l.pc⟩, ⟨?_, by rw [hv]; exact hR₁⟩, hrest _ hmid⟩
    show (⟨{ l.data with dmem := (A).view m es }, l.pc⟩ : MachineState) = ⟨{ m₁ with dmem := (A).view m es }, l.pc⟩
    rw [hv, ← heq]

/-- **A move out of a claim gives its post** (`Gen.Claims.done`): when the move from `ClaimProg` lands where the run
has ended (`hend`: the claim is left only at the run's end), a post `Post` that the run's end gives of every view the
rely relates to it (`hpost`) holds of the view after it. -/
theorem prog_done {Post : DataMem → Prop} {l0 l : MachineState} {m : DataMem} {g g' : G} {es : List Ent}
    (h : ClaimProg lib Call Spawn tb F W Rd Rel Lg Q l0 m)
    (hnq : ∀ s, At Rel ⟨l0, tb, .run⟩ m s → ¬ Q s) (hLg : Lg g) (hmv : Moves A tb g (l0, m) g' (l, es))
    (hend : ∀ s, At Rel ⟨l, tb, .run⟩ ((A).view m es) s → Eventually (StepA lib Call Spawn tb F W Rd Rel Lg) Q s →
      Q s)
    (hpost : ∀ s d, At Rel ⟨l, tb, .run⟩ d s → Q s → Post d) : Post ((A).view m es) :=
  let ⟨s, hat, hev⟩ := prog_step h hnq hLg hmv
  hpost s _ hat (hend s hat hev)

/-- **The claims' sequential facts from the claims' runs within a rely** (`Gen.Claims`, `Prog := ClaimProg`): for
each claim `c` and claimer `tb` a rely `Rel c tb`, transitive and implied by agreement on the claim's bytes and the
claimer's private bytes, and the run's data (`Fc`, `Wc`, `Rdc`, its end `Qc`), from one-step facts: the library's
states `Lg` kept by each move at a phase (`hkeep`), the claim's first step starting its run (`hstart`), a thread in
claim `c` not at the run's end (`hnq`) and out of it only at the end (`hend`), the end giving `Post c` of every view
related to it (`hpost`), itself stable off the claim's bytes (`hpf`). -/
theorem claims_of {C : Gen.Cls MachineState} {P : Gen.Site} {V : DataMem}
    {Rel : Nat → BitVec 64 → DataMem → DataMem → Prop} {Fc Wc Rdc : Nat → BitVec 64 → BitVec 64 → Prop}
    {Qc : Nat → BitVec 64 → MachineState → Prop} {Post : Nat → DataMem → Prop}
    (htr : ∀ c tb a b d, Rel c tb a b → Rel c tb b d → Rel c tb a d)
    (hrel : ∀ c tb m m', Gen.Agree x64Rd (P.Xc c) m m' → Gen.Agree x64Rd (C.pv tb) m m' → Rel c tb m m')
    (hpf : ∀ c m m', Post c m → Gen.Agree x64Rd (P.Xc c) m m' → Post c m')
    (hkeep : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Lg g → Lg g')
    (hstart : ∀ c tb g s m g' l es, P.Cl c → C.ph s = some (.got c) → Moves A tb g (s, m) g' (l, es) →
      C.ph l = some (.claim c) → Gen.Agree x64Rd (P.Xc c) m V → Lg g →
      ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb) l ((A).view m es))
    (hnq : ∀ c tb l m s, C.ph l = some (.claim c) → At (Rel c tb) ⟨l, tb, .run⟩ m s → ¬ Qc c tb s)
    (hend : ∀ c tb l m s, C.ph l ≠ some (.claim c) → At (Rel c tb) ⟨l, tb, .run⟩ m s →
      Eventually (StepA lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg) (Qc c tb) s → Qc c tb s)
    (hpost : ∀ c tb l s d, At (Rel c tb) ⟨l, tb, .run⟩ d s → Qc c tb s → Post c d) :
    Gen.Claims A x64Rd C P V
      (fun c tb ↦ ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb)) Post Lg where
  frame c tb _ _ _ h hx hp := prog_frame (htr c tb) h (hrel c tb _ _ hx hp)
  postFrame := hpf
  keep := hkeep
  start := hstart
  step c tb _ s m _ _ _ h hs hmv _ hLg := prog_step h (fun s' ↦ hnq c tb s m s' hs) hLg hmv
  done c tb _ s m _ l _ h hs hmv hl hLg :=
    prog_done h (fun s' ↦ hnq c tb s m s' hs) hLg hmv (fun s' ↦ hend c tb l _ s' hl) (hpost c tb l)

end

end ProverAsm.Threads.Inv
