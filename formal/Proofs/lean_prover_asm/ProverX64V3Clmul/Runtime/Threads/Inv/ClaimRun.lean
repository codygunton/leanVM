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
- `prog_step`: a move from `ClaimProg` not at the run's end stays in `ClaimProg` (`Gen.Claims.step`);
- `claims_of`: `Gen.Claims` with `Prog c tb k := ClaimProg .. (Qc c tb k)`, from one-step facts of the instance: the
  rely holds across agreement on the claim's and the claimer's private bytes, the claim's call starts its run
  (`hstart`), a claimer not back in `drain` is not at the run's end (`hnq`) and is back only there (`hend`), and the
  end gives the call's generation and kind and `Post` (`hpost`); each step keeps the held bytes (`hhs`: runs of
    this form take no block);
- `claimsB_of`: the same over `ClaimGo`'s segments, the data and rely per held blocks, a call's move resetting the
  run's state to the thread's own.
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

/-- **The claims' sequential facts from the claims' runs within a rely** (`Gen.Claims`, `Prog c tb k := ClaimProg ..
(Qc c tb k)`, the run's end depending on the call `k`): for each claim `c` and claimer `tb` a rely `Rel c tb`,
transitive and implied by agreement on the claim's bytes and the claimer's private bytes, and the run's data (`Fc`,
`Wc`, `Rdc`, its end `Qc`), from one-step facts: the library's states `Lg` kept by each move at a phase (`hkeep`);
the claim's call, the move from `got c` to no phase, starting its run (`hstart`); each move of a claimer not back in
`drain` a claim's step keeping `Lg` (`hcs`), no spawn (`hsp`), no wait (`hwt`); a claim's states at no phase or at
`take` (`hph`); a claimer not back in `drain` not at the run's end (`hnq`), back only at the end (`hend`); the end
giving its call's generation and kind and `Post c` of every view related to it (`hpost`), itself stable off the
claim's bytes (`hpf`). -/
theorem claims_of {C : Gen.Cls MachineState} {P : Gen.Site} {V : DataMem}
    {Rel : Nat → BitVec 64 → DataMem → DataMem → Prop} {Fc Wc Rdc : Nat → BitVec 64 → BitVec 64 → Prop}
    {Qc : Nat → BitVec 64 → MachineState → MachineState → Prop} {Post : Nat → DataMem → Prop}
    (htr : ∀ c tb a b d, Rel c tb a b → Rel c tb b d → Rel c tb a d)
    (hrel : ∀ c tb m m', Gen.Agree x64Rd (P.Xc c) m m' → Gen.Agree x64Rd (C.pv tb) m m' → Rel c tb m m')
    (hpf : ∀ c m m', Post c m → Gen.Agree x64Rd (P.Xc c) m m' → Post c m')
    (hkeep : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Lg g → Lg g')
    (hstart : ∀ c tb g s m g' l es, P.Cl c → C.ph s = some (.got c) → Moves A tb g (s, m) g' (l, es) →
      C.ph l = none → Gen.Agree x64Rd (P.Xc c) m V → Lg g →
      ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb s) l ((A).view m es))
    (hcs : ∀ c tb k g s m g' l es, ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb k) s m →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → Gen.CStep A x64Rd C P c tb s g' es ∧ Lg g')
    (hsp : ∀ c tb k s m, ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb k) s m →
      C.ph s ≠ some .take → ∀ g d g' l m' o, ¬ (A).spawn tb g (s, d) g' (l, m') o)
    (hwt : ∀ c tb k s m, ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb k) s m →
      C.ph s ≠ some .take → (A).wait s = none)
    (hph : ∀ c tb k s m, ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb k) s m →
      C.ph s = none ∨ C.ph s = some .take)
    (hnq : ∀ c tb k l m s, C.ph l ≠ some .take → At (Rel c tb) ⟨l, tb, .run⟩ m s → ¬ Qc c tb k s)
    (hend : ∀ c tb k l m s, C.ph l = some .take → At (Rel c tb) ⟨l, tb, .run⟩ m s →
      Eventually (StepA lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg) (Qc c tb k) s → Qc c tb k s)
    (hpost : ∀ c tb k l s d, At (Rel c tb) ⟨l, tb, .run⟩ d s → Qc c tb k s → Gen.Keep C k l ∧ Post c d)
    (hhs : ∀ c tb k g s m g' l es H, ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb k) s m →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → Gen.HOk C P Call.own g H →
      Gen.HStep A x64Rd C P Call.own tb s g g' es H H) :
    Gen.Claims A x64Rd C P V
      (fun c tb k l m _ ↦ ClaimProg lib Call Spawn tb (Fc c tb) (Wc c tb) (Rdc c tb) (Rel c tb) Lg (Qc c tb k) l m)
      Post Lg Call.own where
  frame c tb _ _ _ _ _ h hx hp _ := prog_frame (htr c tb) h (hrel c tb _ _ hx hp)
  postFrame := hpf
  keep := hkeep
  start c tb g s m g' l es _ := hstart c tb g s m g' l es
  step c tb k _ s m _ _ _ H h hs hmv hLg :=
    let ⟨hc, hg⟩ := hcs c tb k _ s m _ _ _ h hs hmv hLg
    have hp' := prog_step h (fun s' ↦ hnq c tb k s m s' hs) hLg hmv
    ⟨hc, hg, hph c tb k _ _ hp', fun hok ↦ ⟨H, hp', hhs c tb k _ s m _ _ _ H h hs hmv hLg hok⟩⟩
  spawn c tb k s m _ h := hsp c tb k s m h
  done c tb k s m _ h hs :=
    let ⟨s', hat, hev⟩ := h
    hpost c tb k s s' m hat (hend c tb k s m s' hs hat hev)
  noPh c tb k s m _ h := hph c tb k s m h
  wait c tb k s m _ h := hwt c tb k s m h

/-- **The claims' sequential facts over `ClaimGo`'s segments** (`Gen.Claims`, `Prog c tb k l m H := ∃ bs, InWords bs ⊆
H ∧ ClaimProg .. bs`): as `claims_of`, the run's data and rely depending on the blocks `bs` the claim holds, a move
inside a segment by `prog_step` (the held bytes kept: `hseg`), a move at a segment's end (`Qc .. bs`, a call) resets
the run's state to the thread's own (`Rel` reflexive: a rely-related end would lose a new block's bytes), from which
the next segment runs with the blocks then held (`hcallRun`, from `moves_malloc`, `moves_tls`, `moves_dtor` and
`claimSteps_stepA`), and the held bytes follow
(`hcallH`). A claim starts holding no block; `hend`/`hpost` as `claims_of`'s, `hpost` at `take` only (a call's end is
an end of the segment's run too). -/
theorem claimsB_of {C : Gen.Cls MachineState} {P : Gen.Site} {V : DataMem}
    {Rel : Nat → BitVec 64 → List (BitVec 64 × Nat) → DataMem → DataMem → Prop}
    {Fc Wc Rdc : Nat → BitVec 64 → List (BitVec 64 × Nat) → BitVec 64 → Prop}
    {Qc : Nat → BitVec 64 → MachineState → List (BitVec 64 × Nat) → MachineState → Prop} {Post : Nat → DataMem → Prop}
    (htr : ∀ c tb bs a b d, Rel c tb bs a b → Rel c tb bs b d → Rel c tb bs a d) (hrefl : ∀ c tb bs d, Rel c tb bs d d)
    (hrel : ∀ c tb bs m m', Gen.Agree x64Rd (P.Xc c) m m' → Gen.Agree x64Rd (C.pv tb) m m' →
      Gen.Agree x64Rd (InWords bs) m m' → Rel c tb bs m m')
    (hpf : ∀ c m m', Post c m → Gen.Agree x64Rd (P.Xc c) m m' → Post c m')
    (hkeep : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Lg g → Lg g')
    (hstart : ∀ c tb g s m g' l es, P.Cl c → C.ph s = some (.got c) → Moves A tb g (s, m) g' (l, es) →
      C.ph l = none → Gen.Agree x64Rd (P.Xc c) m V → Lg g →
      ClaimProg lib Call Spawn tb (Fc c tb []) (Wc c tb []) (Rdc c tb []) (Rel c tb []) Lg (Qc c tb s []) l
        ((A).view m es))
    (hcs : ∀ c tb k bs g s m g' l es, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs)
      (Rel c tb bs) Lg (Qc c tb k bs) s m → C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g →
      Gen.CStep A x64Rd C P c tb s g' es ∧ Lg g')
    (hsp : ∀ c tb k bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg
      (Qc c tb k bs) s m → C.ph s ≠ some .take → ∀ g d g' l m' o, ¬ (A).spawn tb g (s, d) g' (l, m') o)
    (hwt : ∀ c tb k bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg
      (Qc c tb k bs) s m → C.ph s ≠ some .take → (A).wait s = none)
    (hph : ∀ c tb k bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg
      (Qc c tb k bs) s m → C.ph s = none ∨ C.ph s = some .take)
    (hseg : ∀ c tb k bs g s m g' l es H, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs)
      (Rel c tb bs) Lg (Qc c tb k bs) s m → (∀ s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → ¬ Qc c tb k bs s') →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → Gen.HOk C P Call.own g H →
      (∀ x, InWords bs x → H x) → Gen.HStep A x64Rd C P Call.own tb s g g' es H H)
    (hcallRun : ∀ c tb k bs g s m g' l es s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → Qc c tb k bs s' →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → (A).view m es = l.data.dmem ∧
        ∃ bs', Eventually (StepA lib Call Spawn tb (Fc c tb bs') (Wc c tb bs') (Rdc c tb bs') (Rel c tb bs') Lg)
          (Qc c tb k bs') l)
    (hcallH : ∀ c tb k bs g s m g' l es s' bs' H, At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → Qc c tb k bs s' →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g →
      Eventually (StepA lib Call Spawn tb (Fc c tb bs') (Wc c tb bs') (Rdc c tb bs') (Rel c tb bs') Lg)
        (Qc c tb k bs') l → Gen.HOk C P Call.own g H → (∀ x, InWords bs x → H x) →
      ∃ H', (∀ x, InWords bs' x → H' x) ∧ Gen.HStep A x64Rd C P Call.own tb s g g' es H H')
    (hend : ∀ c tb k bs l m s, C.ph l = some .take → At (Rel c tb bs) ⟨l, tb, .run⟩ m s →
      Eventually (StepA lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg) (Qc c tb k bs) s →
      Qc c tb k bs s)
    (hpost : ∀ c tb k bs l s d, C.ph l = some .take → At (Rel c tb bs) ⟨l, tb, .run⟩ d s → Qc c tb k bs s →
      Gen.Keep C k l ∧ Post c d) :
    Gen.Claims A x64Rd C P V
      (fun c tb k l m H ↦ ∃ bs, (∀ x, InWords bs x → H x) ∧ ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs)
        (Rdc c tb bs) (Rel c tb bs) Lg (Qc c tb k bs) l m)
      Post Lg Call.own where
  frame c tb _ _ _ _ _ h hx hp hH :=
    let ⟨bs, hbH, hprog⟩ := h
    ⟨bs, hbH, prog_frame (htr c tb bs) hprog (hrel c tb bs _ _ hx hp fun x hx ↦ hH x (hbH x hx))⟩
  postFrame := hpf
  keep := hkeep
  start c tb g s m g' l es _ hcl hg hmv hl hV hLg :=
    ⟨[], fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, hstart c tb g s m g' l es hcl hg hmv hl hV hLg⟩
  step c tb k g s m g' l es H h hs hmv hLg := by
    obtain ⟨bs, hbH, hprog⟩ := h
    obtain ⟨hc, hg⟩ := hcs c tb k bs g s m g' l es hprog hs hmv hLg
    rcases Classical.em (∀ s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → ¬ Qc c tb k bs s') with hnq | hq
    · -- inside a segment
      have hp' := prog_step hprog hnq hLg hmv
      exact ⟨hc, hg, hph c tb k bs _ _ hp', fun hok ↦
        ⟨H, ⟨bs, hbH, hp'⟩, hseg c tb k bs g s m g' l es H hprog hnq hs hmv hLg hok hbH⟩⟩
    · -- at a segment's end: the call
      obtain ⟨s', hs'⟩ := Classical.not_forall.mp hq
      have hat : At (Rel c tb bs) ⟨s, tb, .run⟩ m s' := Classical.byContradiction fun h ↦ hs' fun h' ↦ absurd h' h
      have hq' : Qc c tb k bs s' := Classical.byContradiction fun h ↦ hs' fun _ ↦ h
      obtain ⟨hv, bs', hgo⟩ := hcallRun c tb k bs g s m g' l es s' hat hq' hs hmv hLg
      refine ⟨hc, hg, hph c tb k bs' l l.data.dmem ⟨l, ⟨rfl, hrefl c tb bs' _⟩, hgo⟩, fun hok ↦ ?_⟩
      obtain ⟨H', hbH', hst⟩ := hcallH c tb k bs g s m g' l es s' bs' H hat hq' hs hmv hLg hgo hok hbH
      exact ⟨H', ⟨bs', hbH', l, ⟨by rw [hv], by rw [hv]; exact hrefl c tb bs' _⟩, hgo⟩, hst⟩
  spawn c tb k s m _ h hs := let ⟨bs, _, hprog⟩ := h; hsp c tb k bs s m hprog hs
  done c tb k s m _ h hs :=
    let ⟨bs, _, s', hat, hev⟩ := h
    hpost c tb k bs s s' m hs hat (hend c tb k bs s m s' hs hat hev)
  noPh c tb k s m _ h := let ⟨bs, _, hprog⟩ := h; hph c tb k bs s m hprog
  wait c tb k s m _ h hs := let ⟨bs, _, hprog⟩ := h; hwt c tb k bs s m hprog hs

end

end ProverAsm.Threads.Inv
