import ProverX64V3Clmul.Runtime.Threads.Start.Run

/-!
# The start's statement from its stages (threads, a thread's start)

`StartSafe` starts from any place of the start (`StartMid`, a stage of `StartAt`). Its proof goes stage by stage: from
a stage `j`, at a position of the start (`SPos`), the thread runs at `M` from a place of the start, or comes to an
end of `StartEnd` by `M`, or comes to a later stage `j' > j` by `M` (`Advance`). The stages are finitely many
(`startStages`, `StartAt.lt`), so the thread runs or ends (`stages_safe`), and that is `StartSafeAt` from the stage it
stood at (`startSafeAt_of`). A stage up to the box's `free` carries what its library calls ask of the library's state
(`StageLib`, `AdvanceL`: `DTORS`' key up to `lazy_init`'s install, the box's block up to its `free`); the later stages
ask nothing (`Advance.toL`). What is left to `start_safe` is each stage's `Advance`, from the start's walks, accesses
and calls (`Start/Run.lean`'s `spos_keep`, `frame_keep`, `call_upto`, `rmw_upto`).

Each stage has its own rely `Rs j`: the stages before the box's `free` run within `boxRel box R`, those after it
within `R` (`Start/Switch.lean`). A stage's lemma is stated for one rely; `Advance.rel` places it among the others,
a position within a rely being one within any larger rely (`SPos.mono`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The number of the start's stages: `StartAt`'s index is below it. -/
def startStages : Nat := 24

theorem StartAt.lt [Host] {rt : Runtime} {sp tb box tp dp p wp np : BitVec 64} {num nl c j : Nat} {st : MachineState}
    {d : DataMem} (h : StartAt rt sp tb box tp dp p wp np num nl c j st d) : j < startStages := by
  cases h <;> simp [startStages]

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {F Rd : BitVec 64 → Prop}

/-- **Thread `i`'s start ended between `m` and `M`**: at some `n'` with `m ≤ n' ≤ M` it stands at an end of
`StartEnd`, its steps from `n` having kept `F` and met `Atomic`'s clauses (`StartSafeAt`'s second case). -/
def EndBy (r : Run (arch lib Call Spawn)) (i n : Nat) (F : BitVec 64 → Prop) (sp tb p wp tp : BitVec 64)
    (x0 num m M : Nat) : Prop :=
  ∃ n', m ≤ n' ∧ n' ≤ M ∧ Lift.Quiet r i F n n' ∧ Lift.AtomOn r i n n n' ∧
    ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      StartEnd lib sp tb p wp tp x0 num (view t'.st ((r.s n').view (arch lib Call Spawn) i))

/-- **Stage `j` advances, up to `M`**: from a position of the start at `m ≤ M` (`SPos` within stage `j`'s rely
`Rs j`, its steps from `n` reading `Rd`) at stage `j` on its view (the others holding `o m` of the count's
references), thread `i` runs at `M` from a place of the start, or its start ended by `M`, or it stands at a later stage
`j'` at a position `m'` up to `M` (within `Rs j'`). -/
def Advance (r : Run (arch lib Call Spawn)) (i n : Nat) (tb : BitVec 64) (F Rd : BitVec 64 → Prop)
    (Rs : Nat → DataMem → DataMem → Prop) (rt : Runtime) (sp box tp dp p wp np : BitVec 64) (x0 num nl : Nat)
    (o : Nat → Nat) (M j : Nat) : Prop :=
  ∀ s m, m ≤ M → SPos r i n tb F Rd (Rs j) s m →
    StartAt rt sp tb box tp dp p wp np num nl (o m) j s ((r.s m).view (arch lib Call Spawn) i) →
    RunsOk r i n F Rd (StartPlace lib) M ∨ EndBy r i n F sp tb p wp tp x0 num m M ∨
    ∃ j' s' m', j < j' ∧ m ≤ m' ∧ m' ≤ M ∧ SPos r i n tb F Rd (Rs j') s' m' ∧
      StartAt rt sp tb box tp dp p wp np num nl (o m') j' s' ((r.s m').view (arch lib Call Spawn) i)

/-- **What the stages carry of the library's state** (stage `j`, at `m`, the start entered at `n`): up to
`lazy_init`'s install (stage `7`), `DTORS` holds no key but a live one that thread `i` does not hold as its own
(`DtorsKey`); up to the box's `free` (stage `15`), the box's 24 bytes are a block of `B`. -/
def StageLib (r : Run (arch lib Call Spawn)) (i n : Nat) (K : G → Nat → Prop)
    (B : G → BitVec 64 → Nat → Prop) (box : BitVec 64) (j m : Nat) : Prop :=
  (j ≤ 7 → DtorsKey r i K n m) ∧ (j ≤ 15 → B (r.s m).lib box 24)

/-- **Stage `j` advances, carrying the library's state** (`Advance` with `StageLib` where it starts and where it
ends): the stages up to the box's `free`, whose calls' contracts ask of the library's state what `StageLib` says. -/
def AdvanceL (r : Run (arch lib Call Spawn)) (i n : Nat) (tb : BitVec 64) (F Rd : BitVec 64 → Prop)
    (Rs : Nat → DataMem → DataMem → Prop) (rt : Runtime) (sp box tp dp p wp np : BitVec 64) (x0 num nl : Nat)
    (o : Nat → Nat) (K : G → Nat → Prop) (B : G → BitVec 64 → Nat → Prop) (M j : Nat) : Prop :=
  ∀ s m, m ≤ M → SPos r i n tb F Rd (Rs j) s m →
    StartAt rt sp tb box tp dp p wp np num nl (o m) j s ((r.s m).view (arch lib Call Spawn) i) →
    StageLib r i n K B box j m →
    RunsOk r i n F Rd (StartPlace lib) M ∨ EndBy r i n F sp tb p wp tp x0 num m M ∨
    ∃ j' s' m', j < j' ∧ m ≤ m' ∧ m' ≤ M ∧ SPos r i n tb F Rd (Rs j') s' m' ∧
      StartAt rt sp tb box tp dp p wp np num nl (o m') j' s' ((r.s m').view (arch lib Call Spawn) i) ∧
      StageLib r i n K B box j' m'

variable {r : Run (arch lib Call Spawn)} {i n : Nat} {tb : BitVec 64} {rt : Runtime}
  {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
  {Rs : Nat → DataMem → DataMem → Prop}

/-- **A position within `R` is one within any larger rely.** -/
theorem SPos.mono {R' : DataMem → DataMem → Prop} (hR : ∀ d d', R d d' → R' d d') {s : MachineState} {m : Nat}
    (h : SPos r i n tb F Rd R s m) : SPos r i n tb F Rd R' s m :=
  let ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := h
  ⟨⟨⟨hn, hq, t, ht, htb, hr, hat.1, hR _ _ hat.2⟩, hfr, ha⟩, hrd⟩

/-- **A stage's advance within one rely, among the stages' relies**: stage `j`'s rely is `R`, and `R` is within the
rely of every later stage. -/
theorem Advance.rel {j : Nat} (h : Advance r i n tb F Rd (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o M j)
    (hj : Rs j = R) (hup : ∀ j', j < j' → ∀ d d', R d d' → Rs j' d d') :
    Advance r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o M j := fun s m hmM hp hs ↦ by
  rw [hj] at hp
  rcases h s m hmM hp hs with h | h | ⟨j', s', m', hj', hm, hm', hp', hs'⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j', s', m', hj', hm, hm', hp'.mono (hup j' hj'), hs'⟩)

/-- **A position at an end of `StartEnd` is the start's end** (`EndBy`): the thread stands there with the view's
memory, so an end that holds of the state with any memory holds of the thread's. -/
theorem endBy_of {s : MachineState} {m₀ m : Nat} (hp : SPos r i n tb F Rd R s m) (hm : m₀ ≤ m) (hmM : m ≤ M)
    (he : ∀ d, StartEnd lib sp tb p wp tp x0 num (view s d)) : EndBy r i n F sp tb p wp tp x0 num m₀ M := by
  obtain ⟨⟨⟨-, hq, t, ht, -, hr, hat⟩, -, ha⟩, -⟩ := hp
  exact ⟨m, hm, hmM, hq, ha, t, ht, hr, by rw [hat.1]; exact he _⟩

/-- **`StageLib` across a piece of a stage** (up to `M`): from `m` to `m'`, thread `i` standing at states of `Inv`,
where its box is live (`hIB`), the others keep `DtorsKey` and the box's block (`DtorsOthers`, `BoxOthers`), and its own
steps keep them (`OwnOn`). A later stage asks no more of it. -/
theorem StageLib.span {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} {Inv : MachineState → Prop}
    (hIB : ∀ s, Inv s → BoxLive sp s) (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M)
    {j j' m m' : Nat} (hj : j ≤ j') (hnm : n ≤ m) (hm : m ≤ m') (hm' : m' ≤ M) (hq : Lift.Quiet r i F n m')
    (hown : OwnOn r i K B box n m m') (hst : ∀ k, m ≤ k → k < m' → StandsAt r i Inv k)
    (h : StageLib r i n K B box j m) : StageLib r i n K B box j' m' := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨fun h7 ↦ (dtorsKey_span hdo hnm hm' hq hown (h.1 (by omega)) e (Nat.le_refl _)).1,
    fun h15 ↦ box_span hbo hnm hm' hq (fun k h1 h2 hIS ↦ (hown k h1 h2 hIS).2.2)
      (fun k h1 h2 ↦ let ⟨t, ht, hi⟩ := hst k h1 h2; ⟨t, ht, hIB _ hi⟩) (h.2 (by omega)) e (Nat.le_refl _)⟩

/-- **Steps off the library's places that keep `DTORS`' bytes keep what the start needs** (`OwnOn.of_pure`, the
library's state kept by `nolib_keep`). -/
theorem ownOn_pure (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {K : G → Nat → Prop}
    {B : G → BitVec 64 → Nat → Prop} {Inv : MachineState → Prop} {a b : Nat}
    (hst : ∀ k, a ≤ k → k < b → StandsAt r i (fun s ↦ Inv s ∧ ¬ lib s.pc) k) (hd : DKept r i a b) :
    OwnOn r i K B box n a b :=
  OwnOn.of_pure (nolib_keep hsys hsp r i (fun _ h ↦ h.2) hst) hd

/-- **`StageLib` across a piece of a stage off the library's places** (`StageLib.span` with `ownOn_pure`): the
thread stood at states of `Inv` off the library's places (the guard `Guard.prog`) and its steps kept `DTORS`' bytes. -/
theorem StageLib.pure (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {K : G → Nat → Prop}
    {B : G → BitVec 64 → Nat → Prop} {Inv : MachineState → Prop} (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) {j j' m m' : Nat} (hj : j ≤ j')
    (hnm : n ≤ m) (hm : m ≤ m') (hm' : m' ≤ M) (hq : Lift.Quiet r i F n m')
    (hst : ∀ k, m ≤ k → k < m' → StandsAt r i (fun s ↦ Inv s ∧ ¬ lib s.pc) k) (hd : DKept r i m m')
    (h : StageLib r i n K B box j m) : StageLib r i n K B box j' m' :=
  StageLib.span (fun s h ↦ hIB s h.1) hdo hbo hj hnm hm hm' hq (ownOn_pure hsys hsp hst hd) hst h

omit [Host] in
/-- **A call whose contract speaks of the state it starts from keeps the live blocks and keys** (`TlsCalls`,
`MemCalls`: the call's guarantee is `P g`, the library's state unchanged), where its contract holds at all. -/
theorem call_keeps {C : LibCalls G} {tb : BitVec 64} {g : G} {st : MachineState} {K : G → Nat → Prop}
    {B : G → BitVec 64 → Nat → Prop} {Φ : (MachineState → Prop) → Prop}
    (hΦ : ∀ P, C.call tb g st P ↔ Φ (P g)) (h : C.call tb g st fun _ _ ↦ True) :
    C.call tb g st fun g' _ ↦ LiveKept B K (fun _ ↦ False) g g' := by
  have h1 : C.call tb g st fun g' _ ↦ g' = g := by
    rw [hΦ] at h ⊢
    simpa using h
  refine C.mono _ _ _ _ (fun g' _ ↦ LiveKept B K (fun _ ↦ False) g g') (fun g' _ (e : g' = g) ↦ ?_) h1
  subst e
  exact ⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩

/-- **A call of the library, taken alone, keeps what the start needs**: the thread waits from `a` and steps at `b`,
the call keeping `DTORS`' bytes and, by its contract, the live blocks and keys (`LiveKept`) but keys the thread made
and holds (`MadeHeld`). -/
theorem ownOn_call {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} {D : Nat → Prop} {a b : Nat} (hab : a ≤ b)
    (hno : ∀ k, a ≤ k → k < b → ¬ Lift.IS r i k) (hd : DKept r i a (b + 1))
    (hkept : LiveKept B K D (r.s b).lib (r.s (b + 1)).lib)
    (hD : ∀ v, D v → K (r.s b).lib v → MadeHeld r i K n b v) : OwnOn r i K B box n a (b + 1) :=
  (OwnOn.of_wait hno).snoc fun _ ↦
    ownStep_of_kept (fun k h1 h2 hIS ↦ hd k (by omega) (by omega) hIS) hkept hD

/-- **A stage from the box's `free` on advances carrying the library's state**: `StageLib` asks nothing of the later
stages. -/
theorem Advance.toL {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} {j : Nat} (hj : 15 ≤ j)
    (h : Advance r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o M j) :
    AdvanceL r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o K B M j := fun s m hmM hp hs _ ↦
  (h s m hmM hp hs).imp_right (Or.imp_right fun ⟨j', s', m', hj', hm, hm', hp', hs'⟩ ↦
    ⟨j', s', m', hj', hm, hm', hp', hs', fun h7 ↦ absurd h7 (by omega), fun h15 ↦ absurd h15 (by omega)⟩)

/-- **A stage's advance within one rely, among the stages' relies** (`Advance.rel` carrying the library's state). -/
theorem AdvanceL.rel {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} {j : Nat}
    (h : AdvanceL r i n tb F Rd (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o K B M j) (hj : Rs j = R)
    (hup : ∀ j', j < j' → ∀ d d', R d d' → Rs j' d d') :
    AdvanceL r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o K B M j := fun s m hmM hp hs hL ↦ by
  rw [hj] at hp
  rcases h s m hmM hp hs hL with h | h | ⟨j', s', m', hj', hm, hm', hp', hs', hL'⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j', s', m', hj', hm, hm', hp'.mono (hup j' hj'), hs', hL'⟩)

/-- **Every stage advancing with the library's state, the start runs or ends** (by the stages left, `startStages`,
`StageLib` carried from stage to stage). -/
theorem stages_safe {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hadv : ∀ j, AdvanceL r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o K B M j) :
    ∀ k j s m, startStages - j ≤ k → m ≤ M → SPos r i n tb F Rd (Rs j) s m →
      StartAt rt sp tb box tp dp p wp np num nl (o m) j s ((r.s m).view (arch lib Call Spawn) i) →
      StageLib r i n K B box j m →
      RunsOk r i n F Rd (StartPlace lib) M ∨ EndBy r i n F sp tb p wp tp x0 num m M := by
  intro k
  induction k with
  | zero => intro j s m hk _ _ hs; have := hs.lt; omega
  | succ k ih =>
    intro j s m hk hmM hp hs hL
    rcases hadv j s m hmM hp hs hL with h | h | ⟨j', s', m', hj, hm, hm', hp', hs', hL'⟩
    · exact .inl h
    · exact .inr h
    · rcases ih j' s' m' (by have := hs'.lt; omega) hm' hp' hs' hL' with h | ⟨n', h1, rest⟩
      · exact .inl h
      · exact .inr ⟨n', by omega, rest⟩

/-- **The stages below `J` advancing with the library's state, the start runs, ends, or comes to a stage `J` or later**
(`stages_safe` stopping at `J`): from a stage `j < J` at `m`, thread `i` runs at `M`, or its start ended by `M`, or it
stands at a stage `j' ≥ J` at a position `m'` up to `M`. -/
theorem stages_upto {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} {J : Nat}
    (hadv : ∀ j, j < J → AdvanceL r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o K B M j) :
    ∀ k j s m, J - j ≤ k → j < J → m ≤ M → SPos r i n tb F Rd (Rs j) s m →
      StartAt rt sp tb box tp dp p wp np num nl (o m) j s ((r.s m).view (arch lib Call Spawn) i) →
      StageLib r i n K B box j m →
      RunsOk r i n F Rd (StartPlace lib) M ∨ EndBy r i n F sp tb p wp tp x0 num m M ∨
      ∃ j' s' m', J ≤ j' ∧ m ≤ m' ∧ m' ≤ M ∧ SPos r i n tb F Rd (Rs j') s' m' ∧
        StartAt rt sp tb box tp dp p wp np num nl (o m') j' s' ((r.s m').view (arch lib Call Spawn) i) := by
  intro k
  induction k with
  | zero => intro j _ _ hk hj; omega
  | succ k ih =>
    intro j s m hk hj hmM hp hs hL
    rcases hadv j hj s m hmM hp hs hL with h | h | ⟨j', s', m', hj', hm, hm', hp', hs', hL'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rcases Nat.lt_or_ge j' J with hJ | hJ
      · rcases ih j' s' m' (by omega) hJ hm' hp' hs' hL' with h | ⟨n', h1, rest⟩ | ⟨j'', s'', m'', h1, h2, rest⟩
        · exact .inl h
        · exact .inr (.inl ⟨n', by omega, rest⟩)
        · exact .inr (.inr ⟨j'', s'', m'', h1, by omega, rest⟩)
      · exact .inr (.inr ⟨j', s', m', hJ, hm, hm', hp', hs'⟩)

/-- **`StartSafeAt` from the stages' advance**: thread `i`, standing at `n` at a place of its start (`StartMid`, on its
view, the state the view gives it), carrying `StageLib` there (`hL`), every stage advancing with the library's state
up to `M`, is at `StartSafeAt` at `M`. -/
theorem startSafeAt_of {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hadv : ∀ j, AdvanceL r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o K B M j)
    (hR : ∀ j d, Rs j d d) {t0 : Thr MachineState} (ht : (r.s n).thr i = some t0) (htb : t0.tb = tb)
    (hr : t0.mode = .run)
    (hmid : StartMid rt sp tb box tp dp p wp np num nl (o n) (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i))
    (hL : ∀ j, StartAt rt sp tb box tp dp p wp np num nl (o n) j (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i) → StageLib r i n K B box j n) (hnM : n ≤ M) :
    StartSafeAt r i n F sp tb p wp tp x0 num M := by
  obtain ⟨j, hj⟩ := hmid
  have hp : SPos r i n tb F Rd (Rs j) (view t0.st ((r.s n).view (arch lib Call Spawn) i)) n :=
    ⟨⟨⟨Nat.le_refl _, DrainWalk.quiet_nil, t0, ht, htb, hr, rfl, hR j _⟩, ⟨Nat.le_refl _, .inl rfl⟩,
      Lift.AtomOn.nil⟩, Lift.ReadOn.nil⟩
  rcases stages_safe hadv _ j _ n (Nat.le_refl _) hnM hp hj (hL j hj) with ⟨hrun, -, t', ht', hok⟩ | h
  · exact .inl ⟨hrun, t', ht', hok⟩
  · exact .inr h

end

end ProverAsm.Threads.Start
