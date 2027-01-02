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
- `claimsB_of`: `Gen.Claims` with `Prog := ProgF`, from one-step facts of the instance, over `ClaimGo`'s segments:
  the data and rely per held blocks (`ProgS`), a call's move resetting the run's state to the thread's own; with the
  ghost flag, the run for `short` true and, while the flag is down, the one for `short` false (`ProgF`).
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
    show Call.call tb g (view l0 d) fun g' st ↦ st.data.fsBase = l0.data.fsBase →
      ∀ es, LibEntries d st.data.dmem (fun q ↦ Call.wr tb g (view l0 d) q ∨ Call.own g q ∨ Call.own g' q)
        (Call.fenced tb g (view l0 d)) es → (A).view d es = st.data.dmem ∧ EndIn R mid st
    rw [hv]
    obtain ⟨-, -, -, -, -, -, hcall⟩ := hs g d hLg hR
    exact hcall _ fun g' st _ he _ _ es hes ↦ ⟨hes.1, he⟩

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

/-- **A claimer in its run, running with an empty buffer, steps or stands at its segment's end** (`WinInst.safe` at
the claim phases, inside a segment: a step within the rely is enabled, `Lift.can_step_grp`). What is left of `safe`
there is the segment's end `Q`: a call's move (the call's contract), the claim's return and its way back to `take`,
or a stop (an end of the process, `SitePrem.noPanic`). -/
theorem prog_enabled (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S : Sys MachineState DataMem Ent G} {i : Nat}
    {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hb : S.buf i = []) (hg : Lg S.lib)
    (h : ClaimProg lib Call Spawn t.tb F W Rd Rel Lg Q t.st (S.view A i)) :
    (∃ s, At Rel t (S.view A i) s ∧ Q s) ∨ ∃ S', Step A i S S' := by
  obtain ⟨s, hat, hev⟩ := h
  cases hev with
  | done _ hq => exact .inl ⟨s, hat, hq⟩
  | step _ mid hs _ =>
    obtain ⟨_, _, _, hS'⟩ := (Lift.can_step_grp hsys hsp ht rfl hr hat hg hs.1 (R' := Rel)
      (Lg₂ := fun _ ↦ False) (fun _ _ h ↦ h) fun _ _ h ↦ h.elim).1 (.inl hb)
    exact .inr hS'

section
variable {Rel : Nat → BitVec 64 → List (BitVec 64 × Nat) → DataMem → DataMem → Prop}
  {Fc Wc Rdc : Nat → BitVec 64 → List (BitVec 64 × Nat) → BitVec 64 → Prop}
  {Qc : Nat → BitVec 64 → MachineState → Prop → List (BitVec 64 × Nat) → MachineState → Prop}
  {Ow : Nat → BitVec 64 → MachineState → Nat → Prop}

variable (lib Call Spawn Rel Fc Wc Rdc Lg Qc Ow) in
/-- **One `short`'s run of a claim** (`claimsB_of`): the claimer holds the blocks `bs`, their bytes in `H`, a guarded
byte of the word `j` in `H` only while its state runs `j` (`Ow c tb l j`: it began it and has not completed it), and
stands in a run within the rely and the data of `bs` to the segment end `Qc .. short bs`. -/
def ProgS (P : Gen.Site) (c : Nat) (tb : BitVec 64) (k : MachineState) (short : Prop) (l : MachineState)
    (m : DataMem) (H : BitVec 64 → Prop) : Prop :=
  ∃ bs, (∀ x, InWords bs x → H x) ∧ (∀ j < P.ns, ∀ x, (P.sh j).g x → H x → Ow c tb l j) ∧
    ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg (Qc c tb k short bs) l m

variable (lib Call Spawn Rel Fc Wc Rdc Lg Qc Ow) in
/-- **A claim's state with the ghost flag** (`claimsB_of`'s `Prog`): the run for `short` true, and while the flag `fl`
is down the run for `short` false too. A claim's stop then has its cause (`stop short` with `short → fl`), and a
refused request, which raises the flag (`Cls.nul`), is asked only of the first run, where its `short` holds. -/
def ProgF (P : Gen.Site) (c : Nat) (tb : BitVec 64) (k l : MachineState) (m : DataMem) (H : BitVec 64 → Prop)
    (fl : Prop) : Prop :=
  ProgS lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P c tb k True l m H ∧
    (¬ fl → ProgS lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P c tb k False l m H)

/-- `ProgS` stays when the view changes within the rely of the blocks held, which every agreement on the claim's,
the claimer's private and the held bytes, with the shared words moved within their rely, implies. -/
theorem progS_frame {P : Gen.Site} {C : Gen.Cls MachineState}
    (htr : ∀ c tb bs a b d, Rel c tb bs a b → Rel c tb bs b d → Rel c tb bs a d)
    (hrel : ∀ c tb bs m m', Gen.Agree x64Rd (P.Xc c) m m' → Gen.Agree x64Rd (C.pv tb) m m' →
      Gen.Agree x64Rd C.ro m m' → Gen.Agree x64Rd (InWords bs) m m' → Gen.ShR x64Rd P m m' → Rel c tb bs m m')
    {c : Nat} {tb : BitVec 64} {k l : MachineState} {short : Prop} {m m' : DataMem} {H : BitVec 64 → Prop}
    (h : ProgS lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P c tb k short l m H) (hx : Gen.Agree x64Rd (P.Xc c) m m')
    (hp : Gen.Agree x64Rd (C.pv tb) m m') (hr : Gen.Agree x64Rd C.ro m m') (hH : Gen.Agree x64Rd H m m')
    (hs : Gen.ShR x64Rd P m m') : ProgS lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P c tb k short l m' H :=
  let ⟨bs, hbH, hg, hprog⟩ := h
  ⟨bs, hbH, hg, prog_frame (htr c tb bs) hprog (hrel c tb bs _ _ hx hp hr (fun x hx ↦ hH x (hbH x hx)) hs)⟩

/-- **The claims' sequential facts over `ClaimGo`'s segments, with the flag** (`Gen.Claims`, `Prog := ProgF`): for
each `short`, the run's data and rely depending on the blocks `bs` the claim holds, a move inside a segment by
`prog_step` (the held bytes kept: `hseg`), a move at a segment's end (`Qc .. short bs`, a call) resets the run's state
to the thread's own (`Rel` reflexive: a rely-related end would lose a new block's bytes), from which the next segment
runs with the blocks then held (`hcallRun`, given `short` if the move was refused: `moves_malloc`, `moves_tls`,
`moves_dtor`, `claimSteps_stepA`), and the held bytes follow (`hcallH`). No `Qc` end is in `Once::call`'s code (on
x86 `ClaimSafe.ClaimEnd`, `NotOnce`): a `Once` end is many moves, which the run goes through (`claimSteps_stepA`'s
`honce`), so one move from it reaches no next segment. A claim starts holding no block, whatever the
flag; at a step the two runs' held bytes are joined (`HStep.union`); `hend`/`hpost` at `take` only (a call's end is an
end of the segment's run too). A guarded byte held is a word the claim's state runs (`Ow`): kept inside a segment
(`hOwSeg`), given by the call that begins a word (`hcallH`); a state that runs a word waits on no futex (`hOwW`) and
is not back in `drain` (`hOwT`), so `Claims.wait` and `Claims.fin` hold of every held set. -/
theorem claimsB_of {C : Gen.Cls MachineState} {P : Gen.Site} {V : DataMem} {Post : Nat → DataMem → Prop}
    (htr : ∀ c tb bs a b d, Rel c tb bs a b → Rel c tb bs b d → Rel c tb bs a d) (hrefl : ∀ c tb bs d, Rel c tb bs d d)
    (hrel : ∀ c tb bs m m', Gen.Agree x64Rd (P.Xc c) m m' → Gen.Agree x64Rd (C.pv tb) m m' →
      Gen.Agree x64Rd C.ro m m' → Gen.Agree x64Rd (InWords bs) m m' → Gen.ShR x64Rd P m m' → Rel c tb bs m m')
    (hpf : ∀ c m m', Post c m → Gen.Agree x64Rd (P.Xc c) m m' → Post c m')
    (hkeep : ∀ tb g s m g' l es p, C.ph s = some p → Gen.SmAg x64Rd C tb m s → Gen.RoAg x64Rd C (C.roOf p) m →
      Moves A tb g (s, m) g' (l, es) → Lg g → Lg g')
    (hstart : ∀ short c tb g s m g' l es, P.Cl c → C.ph s = some (.got c) → Moves A tb g (s, m) g' (l, es) →
      C.ph l = none → Gen.Agree x64Rd (P.Xc c) m V → Lg g →
      ClaimProg lib Call Spawn tb (Fc c tb []) (Wc c tb []) (Rdc c tb []) (Rel c tb []) Lg (Qc c tb s short []) l
        ((A).view m es))
    (hcs : ∀ c tb k short bs g s m g' l es, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs)
      (Rel c tb bs) Lg (Qc c tb k short bs) s m → C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g →
      Gen.CStep A x64Rd C P c tb s g' es ∧ Lg g')
    (hsp : ∀ c tb k short bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg
      (Qc c tb k short bs) s m → C.ph s ≠ some .take → ∀ g d g' l m' o, ¬ (A).spawn tb g (s, d) g' (l, m') o)
    (hwt : ∀ c tb k short bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs)
      Lg (Qc c tb k short bs) s m → C.ph s ≠ some .take → ∀ a v, (A).wait s = some (a, v) →
        (A).direct s ∧ (∃ j < P.ns, a = (P.sh j).fa ∧ (P.sh j).q v) ∧ ∀ a', ¬ C.pw s a')
    (hOwW : ∀ c tb s j, Ow c tb s j → (A).wait s = none)
    (hOwT : ∀ c tb s j, Ow c tb s j → C.ph s ≠ some .take)
    (hOwSeg : ∀ c tb k short bs g s m g' l es j, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs)
      (Rel c tb bs) Lg (Qc c tb k short bs) s m → (∀ s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → ¬ Qc c tb k short bs s') →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → Ow c tb s j → Ow c tb l j)
    (hword : ∀ j < P.ns, ∀ m, (A).word m (P.sh j).fa = (P.sh j).v (x64Rd.byte m))
    (hpw : ∀ c tb k g s m g' l es H fl, ProgF lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P c tb k s m H fl →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) →
      (∀ j < P.ns, (P.sh j).q ((P.sh j).v (x64Rd.byte m)) →
        (P.sh j).v (x64Rd.byte ((A).view m es)) ≠ (P.sh j).v (x64Rd.byte m) → C.pw l (P.sh j).fa) ∧
      ∀ a, C.pw s a → C.pw l a ∨ ∃ n, (A).wake s = some (a, n) ∧ P.T ≤ n)
    (hfin : ∀ c tb k short bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs)
      Lg (Qc c tb k short bs) s m → C.ph s = some .take → ∀ a, ¬ C.pw s a)
    (hpwPh : ∀ s p a, C.ph s = some p → ¬ C.pw s a)
    (hph : ∀ c tb k short bs s m, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg
      (Qc c tb k short bs) s m → C.ph s = none ∨ C.ph s = some .take)
    (hseg : ∀ c tb k short bs g s m g' l es H, ClaimProg lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs)
      (Rel c tb bs) Lg (Qc c tb k short bs) s m →
      (∀ s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → ¬ Qc c tb k short bs s') →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → Gen.HOk C P Call.own g H →
      (∀ x, InWords bs x → H x) → Gen.HStep A x64Rd C P Call.own tb s m g g' es H H)
    (hcallRun : ∀ c tb k short bs g s m g' l es s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → Qc c tb k short bs s' →
      C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g → (C.nul s l → short) →
      (A).view m es = l.data.dmem ∧
        ∃ bs', Eventually (StepA lib Call Spawn tb (Fc c tb bs') (Wc c tb bs') (Rdc c tb bs') (Rel c tb bs') Lg)
          (Qc c tb k short bs') l)
    (hcallH : ∀ c tb k short bs g s m g' l es s' bs' H, At (Rel c tb bs) ⟨s, tb, .run⟩ m s' →
      Qc c tb k short bs s' → C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) → Lg g →
      Eventually (StepA lib Call Spawn tb (Fc c tb bs') (Wc c tb bs') (Rdc c tb bs') (Rel c tb bs') Lg)
        (Qc c tb k short bs') l → Gen.HOk C P Call.own g H → (∀ x, InWords bs x → H x) →
      (∀ j < P.ns, ∀ x, (P.sh j).g x → H x → Ow c tb s j) →
      ∃ H', (∀ x, InWords bs' x → H' x) ∧ (∀ j < P.ns, ∀ x, (P.sh j).g x → H' x → Ow c tb l j) ∧
        Gen.HStep A x64Rd C P Call.own tb s m g g' es H H')
    (hend : ∀ c tb k short bs l m s, C.ph l = some .take → At (Rel c tb bs) ⟨l, tb, .run⟩ m s →
      Eventually (StepA lib Call Spawn tb (Fc c tb bs) (Wc c tb bs) (Rdc c tb bs) (Rel c tb bs) Lg)
        (Qc c tb k short bs) s → Qc c tb k short bs s)
    (hpost : ∀ c tb k short bs l s d, C.ph l = some .take → At (Rel c tb bs) ⟨l, tb, .run⟩ d s →
      Qc c tb k short bs s → Gen.Keep C k l ∧ Post c d)
    (hthT : ∀ c tb k short bs l s d, C.ph l = some .take → At (Rel c tb bs) ⟨l, tb, .run⟩ d s →
      Qc c tb k short bs s → C.th tb l) (hso : Gen.ShOk x64Rd C P) :
    Gen.Claims A x64Rd C P V (ProgF lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P) Post Lg Call.own where
  frame _ _ _ _ _ _ _ _ h hx hp hr hH hs :=
    ⟨progS_frame htr hrel h.1 hx hp hr hH hs, fun hn ↦ progS_frame htr hrel (h.2 hn) hx hp hr hH hs⟩
  mono _ _ _ _ _ _ _ _ h hfl := ⟨h.1, fun hn ↦ h.2 fun h ↦ hn (hfl h)⟩
  postFrame := hpf
  keep := hkeep
  start c tb g s m g' l es _ _ hcl hg hmv hl hV hLg hng :=
    ⟨⟨[], fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, fun j hj x hx hH ↦ absurd hH (hng j hj x hx),
        hstart True c tb g s m g' l es hcl hg hmv hl hV hLg⟩,
      fun _ ↦ ⟨[], fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, fun j hj x hx hH ↦ absurd hH (hng j hj x hx),
        hstart False c tb g s m g' l es hcl hg hmv hl hV hLg⟩⟩
  step c tb k g s m g' l es H fl h hs hmv hLg := by
    -- one `short`'s move: the next run, and the held bytes after it
    have hS : ∀ short, (C.nul s l → short) → ProgS lib Call Spawn Lg Rel Fc Wc Rdc Qc Ow P c tb k short s m H →
        ∃ bs', ClaimProg lib Call Spawn tb (Fc c tb bs') (Wc c tb bs') (Rdc c tb bs') (Rel c tb bs') Lg
            (Qc c tb k short bs') l ((A).view m es) ∧
          (Gen.HOk C P Call.own g H → ∃ H', (∀ x, InWords bs' x → H' x) ∧
            (∀ j < P.ns, ∀ x, (P.sh j).g x → H' x → Ow c tb l j) ∧
            Gen.HStep A x64Rd C P Call.own tb s m g g' es H H') := by
      rintro short hnul ⟨bs, hbH, hgH, hprog⟩
      rcases Classical.em (∀ s', At (Rel c tb bs) ⟨s, tb, .run⟩ m s' → ¬ Qc c tb k short bs s') with hnq | hq
      · -- inside a segment
        exact ⟨bs, prog_step hprog hnq hLg hmv, fun hok ↦
          ⟨H, hbH, fun j hj x hx hH ↦ hOwSeg c tb k short bs g s m g' l es j hprog hnq hs hmv hLg (hgH j hj x hx hH),
            hseg c tb k short bs g s m g' l es H hprog hnq hs hmv hLg hok hbH⟩⟩
      · -- at a segment's end: the call
        obtain ⟨s', hs'⟩ := Classical.not_forall.mp hq
        have hat : At (Rel c tb bs) ⟨s, tb, .run⟩ m s' := Classical.byContradiction fun h ↦ hs' fun h' ↦ absurd h' h
        have hq' : Qc c tb k short bs s' := Classical.byContradiction fun h ↦ hs' fun _ ↦ h
        obtain ⟨hv, bs', hgo⟩ := hcallRun c tb k short bs g s m g' l es s' hat hq' hs hmv hLg hnul
        exact ⟨bs', ⟨l, ⟨by rw [hv], by rw [hv]; exact hrefl c tb bs' _⟩, hgo⟩, fun hok ↦
          hcallH c tb k short bs g s m g' l es s' bs' H hat hq' hs hmv hLg hgo hok hbH hgH⟩
    obtain ⟨bsT, hpT, hokT⟩ := hS True (fun _ ↦ trivial) h.1
    obtain ⟨bs, -, -, hprog⟩ := h.1
    obtain ⟨hc, hg⟩ := hcs c tb k True bs g s m g' l es hprog hs hmv hLg
    refine ⟨hc, hg, hph c tb k True bsT _ _ hpT, fun hok ↦ ?_⟩
    obtain ⟨HT, hbT, hgT, hsT⟩ := hokT hok
    by_cases hfl : fl ∨ C.nul s l
    · exact ⟨HT, ⟨⟨bsT, hbT, hgT, hpT⟩, fun hn ↦ absurd hfl hn⟩, hsT⟩
    · -- the flag stays down: the false run goes on too, its held bytes joined
      obtain ⟨bsF, hpF, hokF⟩ := hS False (fun h ↦ hfl (.inr h)) (h.2 fun h ↦ hfl (.inl h))
      obtain ⟨HF, hbF, hgF, hsF⟩ := hokF hok
      have hgU : ∀ j < P.ns, ∀ x, (P.sh j).g x → HT x ∨ HF x → Ow c tb l j := fun j hj x hx hH ↦
        hH.elim (hgT j hj x hx) (hgF j hj x hx)
      exact ⟨fun x ↦ HT x ∨ HF x, ⟨⟨bsT, fun x hx ↦ .inl (hbT x hx), hgU, hpT⟩,
        fun _ ↦ ⟨bsF, fun x hx ↦ .inr (hbF x hx), hgU, hpF⟩⟩, hsT.union hsF⟩
  spawn c tb k s m _ _ h hs := let ⟨bs, _, _, hprog⟩ := h.1; hsp c tb k True bs s m hprog hs
  done c tb k s m _ _ h hs :=
    let ⟨bs, _, _, s', hat, hev⟩ := h.1
    hpost c tb k True bs s s' m hs hat (hend c tb k True bs s m s' hs hat hev)
  th c tb k s m _ _ h hs :=
    let ⟨bs, _, _, s', hat, hev⟩ := h.1
    hthT c tb k True bs s s' m hs hat (hend c tb k True bs s m s' hs hat hev)
  noPh c tb k s m _ _ h := let ⟨bs, _, _, hprog⟩ := h.1; hph c tb k True bs s m hprog
  wait c tb k s m H _ h hs a v hw :=
    let ⟨bs, _, hg, hprog⟩ := h.1
    let ⟨hd, hq, hpw'⟩ := hwt c tb k True bs s m hprog hs a v hw
    ⟨hd, hq, fun j hj x hx hH ↦ (by rw [hOwW c tb s j (hg j hj x hx hH)] at hw; cases hw), hpw'⟩
  word := hword
  pw := hpw
  fin c tb k s m H _ h hs :=
    let ⟨bs, _, hg, hprog⟩ := h.1
    ⟨hfin c tb k True bs s m hprog hs, fun j hj x hx hH ↦ hOwT c tb s j (hg j hj x hx hH) hs⟩
  pwPh := hpwPh
  sh := hso

end

end

end ProverAsm.Threads.Inv
