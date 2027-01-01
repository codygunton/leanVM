import ProverX64V3Clmul.Runtime.Threads.Start.Run

/-!
# The start's statement from its stages (threads, a thread's start)

`StartSafe` starts from any place of the start (`StartMid`, a stage of `StartAt`). Its proof goes stage by stage: from
a stage `j`, at a position of the start (`SPos`), the thread runs at `M` from a place of the start, or comes to an
end of `StartEnd` by `M`, or comes to a later stage `j' > j` by `M` (`Advance`). The stages are finitely many
(`startStages`, `StartAt.lt`), so the thread runs or ends (`stages_safe`), and that is `StartSafeAt` from the stage it
stood at (`startSafeAt_of`). What is left to `start_safe` is each stage's `Advance`, from the start's walks, accesses
and calls (`Start/Run.lean`'s `spos_keep`, `frame_keep`, `call_upto`, `rmw_upto`).

Each stage has its own rely `Rs j`: the stages before the box's `free` run within `boxRel box R`, those after it
within `R` (`Start/Switch.lean`). A stage's lemma is stated for one rely; `Advance.rel` places it among the others,
a position within a rely being one within any larger rely (`SPos.mono`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The number of the start's stages: `StartAt`'s index is below it. -/
def startStages : Nat := 16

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

/-- **Every stage advancing, the start runs or ends** (by the stages left, `startStages`). -/
theorem stages_safe (hadv : ∀ j, Advance r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o M j) :
    ∀ k j s m, startStages - j ≤ k → m ≤ M → SPos r i n tb F Rd (Rs j) s m →
      StartAt rt sp tb box tp dp p wp np num nl (o m) j s ((r.s m).view (arch lib Call Spawn) i) →
      RunsOk r i n F Rd (StartPlace lib) M ∨ EndBy r i n F sp tb p wp tp x0 num m M := by
  intro k
  induction k with
  | zero => intro j s m hk _ _ hs; have := hs.lt; omega
  | succ k ih =>
    intro j s m hk hmM hp hs
    rcases hadv j s m hmM hp hs with h | h | ⟨j', s', m', hj, hm, hm', hp', hs'⟩
    · exact .inl h
    · exact .inr h
    · rcases ih j' s' m' (by have := hs'.lt; omega) hm' hp' hs' with h | ⟨n', h1, rest⟩
      · exact .inl h
      · exact .inr ⟨n', by omega, rest⟩

/-- **`StartSafeAt` from the stages' advance**: thread `i`, standing at `n` at a place of its start (`StartMid`, on its
view, the state the view gives it), every stage advancing up to `M`, is at `StartSafeAt` at `M`. -/
theorem startSafeAt_of (hadv : ∀ j, Advance r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o M j)
    (hR : ∀ j d, Rs j d d) {t0 : Thr MachineState} (ht : (r.s n).thr i = some t0) (htb : t0.tb = tb)
    (hr : t0.mode = .run)
    (hmid : StartMid rt sp tb box tp dp p wp np num nl (o n) (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i)) (hnM : n ≤ M) :
    StartSafeAt r i n F sp tb p wp tp x0 num M := by
  obtain ⟨j, hj⟩ := hmid
  have hp : SPos r i n tb F Rd (Rs j) (view t0.st ((r.s n).view (arch lib Call Spawn) i)) n :=
    ⟨⟨⟨Nat.le_refl _, DrainWalk.quiet_nil, t0, ht, htb, hr, rfl, hR j _⟩, ⟨Nat.le_refl _, .inl rfl⟩,
      Lift.AtomOn.nil⟩, Lift.ReadOn.nil⟩
  rcases stages_safe hadv _ j _ n (Nat.le_refl _) hnM hp hj with ⟨hrun, -, t', ht', hok⟩ | h
  · exact .inl ⟨hrun, t', ht', hok⟩
  · exact .inr h

end

end ProverAsm.Threads.Start
