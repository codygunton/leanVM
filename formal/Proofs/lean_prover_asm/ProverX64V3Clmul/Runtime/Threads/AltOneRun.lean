import ProverX64V3Clmul.Runtime.Threads.AltDrain

/-!
# One landed run at two drain hosts, its sites skipped (BETWEEN-ALTLIB, round 8, (2))

With the dispatch a library answer (`AltDrain`), one landed theorem applies at each placement's host from its start.
Its run is followed at the real host a stretch at a time (`runsRun_two_keep`, the two placements' runs kept at the
stretch's end); each stretch ends at a `Stop` (a place where the placements' steps are not the real ones: the moved
labels' directives, the library's entries), where an oracle `hskip` takes the real run on (a site: its head, the
window, its tail; a library call: its bridge) to a state each placement reaches from there (`SiteSkip`). The induction
is on the placement's run itself: `Eventually.acc`, each stretch and skip a step of it (`Eventually.advance`).

- `Eventually.convReach`, `Eventually.advance`, `Eventually.acc`: runs, generic.
- `runsRun_two_keep`: `runsRun_two`, both placements' runs at hand at the end.
- `one_run`: **the whole run**, from the two placements' landed runs, the stretches, and the skip oracle.
- `siteSkip_of`: **a site's skip from its parts** (the per-site price): the real run through the head, the window and the
  tail (`RunsRun`s, at the real host, each step within its footprint), and each placement's states from the `POOL` load
  to the gate, steps of its host (`HostSucc`: the head's steps, the answer of `drain`, the tail's steps).
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-! ## Runs -/

section Gen
variable {σ : Type} {R R' : σ → (σ → Prop) → Prop} {P : σ → Prop}

/-- **A run under `R` converted to `R'` to its end or its first state of `Stop`**, if `R` and `R'` agree off `Stop`
at states of an invariant `Inv` that `R`'s successors keep (`Succ`, a state each step's postcondition holds of:
`hR`): at each state of the converted run, and at its end, the run under `R` is at hand, reached from `s₀` by steps off
its end, in `Inv`. -/
theorem _root_.Eventually.convReach {Stop Inv : σ → Prop} {Succ : σ → σ → Prop}
    (hR : ∀ s Q, R s Q → R s fun t ↦ Q t ∧ Succ s t) (hI : ∀ s t, Inv s → Succ s t → Inv t)
    (hc : ∀ s Q, ¬ Stop s → Inv s → R s Q → R' s Q) {s₀ s : σ} (hr : Eventually R P s)
    (h0 : Relation.ReflTransGen (fun u v ↦ ¬ P u ∧ Succ u v) s₀ s) (hi : Inv s) :
    Eventually (fun t Q ↦ (Eventually R P t ∧ Relation.ReflTransGen (fun u v ↦ ¬ P u ∧ Succ u v) s₀ t ∧ Inv t) ∧
        ¬ Stop t ∧ ¬ P t ∧ R' t Q)
      (fun t ↦ (P t ∨ Stop t) ∧ Eventually R P t ∧ Relation.ReflTransGen (fun u v ↦ ¬ P u ∧ Succ u v) s₀ t ∧ Inv t)
      s := by
  induction hr with
  | done s hp => exact .done s ⟨.inl hp, .done s hp, h0, hi⟩
  | step s mid hs hrest ih =>
    by_cases hp : P s
    · exact .done s ⟨.inl hp, .step s mid hs hrest, h0, hi⟩
    by_cases hS : Stop s
    · exact .done s ⟨.inr hS, .step s mid hs hrest, h0, hi⟩
    exact .step s _ ⟨⟨.step s mid hs hrest, h0, hi⟩, hS, hp, hc s _ hS hi (hR s mid hs)⟩ fun t ht ↦
      ih t ht.1 (h0.tail ⟨hp, ht.2⟩) (hI s t hi ht.2)

/-- A run is at its end, or takes a step. -/
theorem _root_.Eventually.here {s : σ} (h : Eventually R P s) : P s ∨ ∃ Q, R s Q := by
  cases h with
  | done _ hp => exact .inl hp
  | step _ mid hs _ => exact .inr ⟨mid, hs⟩

/-- **A run reaches its end from each state it passes.** -/
theorem _root_.Eventually.advance {Succ : σ → σ → Prop} (hsucc : ∀ s t Q, Succ s t → R s Q → Q t) {s t : σ}
    (hr : Eventually R P s) (hst : Relation.ReflTransGen (fun u v ↦ ¬ P u ∧ Succ u v) s t) : Eventually R P t := by
  induction hst with
  | refl => exact hr
  | tail _ hv ih =>
    cases ih with
    | done _ hp => exact absurd hp hv.1
    | step _ mid hs hrest => exact hrest _ (hsucc _ _ _ hv.2 hs)

/-- **A run bounds the states it passes**: stepping off its end is well-founded from its start. -/
theorem _root_.Eventually.acc {Succ : σ → σ → Prop} (hsucc : ∀ s t Q, Succ s t → R s Q → Q t) {s : σ}
    (hr : Eventually R P s) : Acc (fun v u ↦ ¬ P u ∧ Succ u v) s := by
  induction hr with
  | done s hp => exact ⟨_, fun v hv ↦ absurd hp hv.1⟩
  | step s mid hs _ ih => exact ⟨_, fun v hv ↦ ih v (hsucc _ _ _ hv.2 hs)⟩

end Gen

section HostSucc
variable [Host]

/-- A step of the host from the thread's base, and a successor. -/
def BaseSucc (s t : MachineState) : Prop := s.data.fsBase = Host.tp ∧ HostSucc s t

/-- **A successor of the host receives each step's postcondition.** -/
theorem baseSucc_post {s t : MachineState} {Q : MachineState → Prop} (h : BaseSucc s t) (hs : step1 Host.exe s Q) :
    Q t := by
  rcases hs h.1 with ⟨he, ha⟩ | ⟨he, hm⟩ <;> rcases h.2 with ⟨he', ht⟩ | ⟨he', ht⟩
  · exact ha t ht
  · exact absurd he he'
  · exact absurd he' he
  · by_contra hq
    exact ht.2 (Sym.all_mono (fun u hu (e : u = t) ↦ hq (e ▸ hu)) hm)

/-- **A successor of the host keeps the thread's base.** -/
theorem baseSucc_base {s t : MachineState} (h : BaseSucc s t) : t.data.fsBase = Host.tp := by
  rcases h with ⟨hb, ⟨-, ha⟩ | ⟨-, hok, ht⟩⟩
  · exact (Host.library.fs s t ha).trans hb
  · by_contra hq
    exact ht (Sym.all_mono (fun u hu (e : u = t) ↦ hq (e ▸ hu.2.trans hb)) (step1_fsBase hok))

/-- The host's steps name their successors. -/
theorem step1_baseSucc {s : MachineState} {Q : MachineState → Prop} (h : step1 Host.exe s Q) :
    step1 Host.exe s fun t ↦ Q t ∧ BaseSucc s t := fun hb ↦
  (step1_succ h hb).imp (fun h ↦ ⟨h.1, fun t ht ↦ ⟨(h.2 t ht).1, hb, (h.2 t ht).2⟩⟩)
    fun h ↦ ⟨h.1, Sym.all_mono (fun _ ht ↦ ⟨ht.1, hb, ht.2⟩) h.2⟩

end HostSucc

/-! ## The drain host's steps are the real ones off its stops -/

section Stack
variable (K : Host) (x : Label) (f : Int64) (n : Nat) (hs : f + Int64.ofNat n = K.layout.start)
  (hf : ∀ k, (@Host.exe K).addrOf k ≠ f) (hE : ¬ K.library.entry f) (g : Int64) (m : Nat)
  (hs' : g + Int64.ofNat m = (moveHost K x f n hs hf hE).layout.start)
  (hf' : ∀ k, (@Host.exe (moveHost K x f n hs hf hE)).addrOf k ≠ g)

/-- **Where the drain host's steps are not `K`'s**: an entry of its library (`drain`'s at `g` among them), a directive
that names `drain` (its calls) or `x` (`POOL`'s loads), or a label that is not resolved. -/
def DrainStop (pc : Int64) : Prop :=
  (drainHost (moveHost K x f n hs hf hE) g m hs' hf').library.entry pc ∨
    Moved (moveHost K x f n hs hf hE) drainLabel g pc ∨ Moved K x f pc

variable {K x f n hs hf hE g m hs' hf'}

/-- **A step of the drain host off its stops is `K`'s machine step.** -/
theorem drainHost_step {st : MachineState} {Q : MachineState → Prop}
    (hS : ¬ DrainStop K x f n hs hf hE g m hs' hf' st.pc)
    (h : @Host.stepOn (drainHost (moveHost K x f n hs hf hE) g m hs' hf')
      (@Host.exe (drainHost (moveHost K x f n hs hf hE) g m hs' hf')) st Q) :
    (Executable.step (@Host.exe K) st .done).All Q := by
  rcases h with ⟨he, -⟩ | ⟨-, h⟩
  · exact absurd (.inl he) hS
  · have h2 : (Executable.step (@Host.exe (drainHost (moveHost K x f n hs hf hE) g m hs' hf')) st .done).All Q := h
    rwa [moveHost_exe, shifted_step hs' fun e ↦ hS (.inr (.inl e)), moveHost_exe,
      shifted_step hs fun e ↦ hS (.inr (.inr e))] at h2

end Stack

/-! ## The stretches, the placements' runs at hand -/

section Run
variable [K : Host] {lib : Int64 → Prop} {G : Type} {Calls : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Calls Spawn)} {tb : BitVec 64} {L : PoolLayout} {E Z : BitVec 64 → Prop}
  {H : List (BitVec 64 × Nat)} {F₁ F₂ : BitVec 64 → Prop}

theorem _root_.ProverAsm.Threads.X64.RunsRun.bind {Q Q' : MachineState → List (BitVec 64 × Nat) → Prop} {s : MachineState}
    {H : List (BitVec 64 × Nat)} (h : RunsRun lib Calls Spawn r tb L E Z Q s H)
    (k : ∀ s' H', Q s' H' → RunsRun lib Calls Spawn r tb L E Z Q' s' H') : RunsRun lib Calls Spawn r tb L E Z Q' s H := by
  induction h with
  | done hq => exact k _ _ hq
  | step hs _ ih => exact .step hs ih

/-- **`runsRun_two`, both placements' runs at hand at the end**: the real run to a state where placement 1's run or
placement 2's has reached its end, each still at hand there. -/
theorem runsRun_two_keep (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hT : TextOk lib)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Calls Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    {Rd Wr : BitVec 64 → Prop} (hWI : ∀ q, Wr q → F₁ q ∨ MineZ L E Z H q → ¬ IdleW L q)
    {R₁ R₂ : MachineState → (MachineState → Prop) → Prop} (hR₁ : ∀ s Q, R₁ s Q → Sym.step1Acc Rd Wr Host.exe s Q)
    (hR₂ : ∀ s m₂ P Q, R₁ s P → R₂ ⟨m₂, s.pc⟩ Q → ¬ lib s.pc → _root_.step1 Host.exe ⟨m₂, s.pc⟩ Q)
    {Q₁ Q₂ : MachineState → Prop} (s : MachineState) (h₁ : Eventually R₁ Q₁ s) :
    ∀ m₂, Shape F₁ (MineZ L E Z H) s.data → Second F₂ (MineZ L E Z H) s.data m₂ →
      Eventually R₂ Q₂ ⟨m₂, s.pc⟩ →
      RunsRun lib Calls Spawn r tb L E Z (fun s' H' ↦ H' = H ∧ ∃ m₂', Shape F₁ (MineZ L E Z H) s'.data ∧
        Second F₂ (MineZ L E Z H) s'.data m₂' ∧ Eventually R₁ Q₁ s' ∧ Eventually R₂ Q₂ ⟨m₂', s'.pc⟩ ∧
        (Q₁ s' ∨ Q₂ ⟨m₂', s'.pc⟩)) s H := by
  induction h₁ with
  | done s hQ => exact fun m₂ hs h2 h₂ ↦ .done ⟨rfl, m₂, hs, h2, .done s hQ, h₂, .inl hQ⟩
  | step s P hst hrest ih =>
    intro m₂ hs h2 h₂
    by_cases hl : lib s.pc
    · exact ih s (Start.step_lib_stays hT hl (Kraken.Effects.AllAcc.all (hR₁ s P hst))) m₂ hs h2 h₂
    cases h₂ with
    | done _ hQ => exact .done ⟨rfl, m₂, hs, h2, .step s P hst hrest, .done _ hQ, .inr hQ⟩
    | step _ P₂ hst₂ hrest₂ =>
      refine .step (stepRun_two hsys hsp hlow hM₁ hM₂ hF hWI hl hs h2 (hR₁ s P hst) (hR₂ s m₂ P P₂ hst hst₂ hl)) ?_
      rintro s' H' ⟨rfl, hP, hsh, m₂', h2', hP₂⟩
      exact ih s' hP m₂' hsh h2' (hrest₂ _ hP₂)

variable {S₁ S₂ : MachineState → (MachineState → Prop) → Prop} {Succ₁ Succ₂ : MachineState → MachineState → Prop}
  {I₁ I₂ P₁ P₂ : MachineState → Prop} {Stop : Int64 → Prop}

/-- Placement 1's steps off its end: the well-founded order of the induction. -/
abbrev Adv (Succ : MachineState → MachineState → Prop) (P : MachineState → Prop) (u v : MachineState) : Prop :=
  ¬ P u ∧ Succ u v

/-- **The two placements at a state of the real run**: their shapes, their landed runs at hand, their invariants. -/
structure AtTwo (S₁ S₂ : MachineState → (MachineState → Prop) → Prop) (I₁ I₂ : MachineState → Prop)
    (F₁ F₂ M : BitVec 64 → Prop) (P₁ P₂ : MachineState → Prop) (s : MachineState) (m₂ : MachineData) : Prop where
  shape : Shape F₁ M s.data
  second : Second F₂ M s.data m₂
  run₁ : Eventually S₁ P₁ s
  run₂ : Eventually S₂ P₂ ⟨m₂, s.pc⟩
  inv₁ : I₁ s
  inv₂ : I₂ ⟨m₂, s.pc⟩

/-- **A skip**, from a `Stop` of the real run at `s`, holding `H`: the real run to a state `s'` that placement 1 reaches
from `s` by at least one step off its end, with both placements there; or to the run's end `Fin`. -/
def SiteSkip (lib : Int64 → Prop) (Calls : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)
    (r : Run (arch lib Calls Spawn)) (tb : BitVec 64) (L : PoolLayout) (E Z : BitVec 64 → Prop)
    (S₁ S₂ : MachineState → (MachineState → Prop) → Prop) (Succ₁ : MachineState → MachineState → Prop)
    (I₁ I₂ : MachineState → Prop) (F₁ F₂ : BitVec 64 → Prop) (P₁ P₂ : MachineState → Prop)
    (Fin : MachineState → List (BitVec 64 × Nat) → Prop) (s : MachineState) (H : List (BitVec 64 × Nat)) : Prop :=
  RunsRun lib Calls Spawn r tb L E Z (fun s' H' ↦ Fin s' H' ∨ H' = H ∧ Relation.TransGen (Adv Succ₁ P₁) s s' ∧
    ∃ m₂', AtTwo S₁ S₂ I₁ I₂ F₁ F₂ (MineZ L E Z H) P₁ P₂ s' m₂') s H

/-- **The whole run**: from the two placements' landed runs at `s` (steps `S₁`, `S₂`: `@step1 Mᵢ` at the drain hosts,
their successors `Succᵢ`, `BaseSucc`, keeping the invariants `Iᵢ`, the thread's base), each stretch followed at the
real host (`runsRun_two_keep`: the placements' steps are the real ones off `Stop`, `hc₁`, `hc₂`), and each `Stop`
skipped by the oracle (`hskip`), thread 0's run reaches `Fin`, to which both placements' ends belong (`hfin₁`,
`hfin₂`). By induction on placement 1's run (`Eventually.acc`): each stretch and skip is at least one of its steps. -/
theorem one_run (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hT : TextOk lib)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Calls Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    (hFI : ∀ q, F₁ q → ¬ IdleW L q) (hEI : ∀ q, E q → ¬ IdleW L q)
    (hsucc₁ : ∀ s t Q, Succ₁ s t → S₁ s Q → Q t)
    (hR₁ : ∀ s Q, S₁ s Q → S₁ s fun t ↦ Q t ∧ Succ₁ s t) (hR₂ : ∀ s Q, S₂ s Q → S₂ s fun t ↦ Q t ∧ Succ₂ s t)
    (hI₁ : ∀ s t, I₁ s → Succ₁ s t → I₁ t) (hI₂ : ∀ s t, I₂ s → Succ₂ s t → I₂ t)
    (hc₁ : ∀ st Q, ¬ Stop st.pc → I₁ st → S₁ st Q → Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe st Q)
    (hc₂ : ∀ st Q, ¬ Stop st.pc → ¬ lib st.pc → I₂ st → S₂ st Q → _root_.step1 Host.exe st Q)
    {Fin : MachineState → List (BitVec 64 × Nat) → Prop}
    (hfin₁ : ∀ s, P₁ s → Fin s H) (hfin₂ : ∀ s m₂, Second F₂ (MineZ L E Z H) s.data m₂ → P₂ ⟨m₂, s.pc⟩ → Fin s H)
    (hskip : ∀ s m₂, Stop s.pc → ¬ P₁ s → ¬ P₂ ⟨m₂, s.pc⟩ → AtTwo S₁ S₂ I₁ I₂ F₁ F₂ (MineZ L E Z H) P₁ P₂ s m₂ →
      SiteSkip lib Calls Spawn r tb L E Z S₁ S₂ Succ₁ I₁ I₂ F₁ F₂ P₁ P₂ Fin s H)
    {s : MachineState} {m₂ : MachineData} (hb : AtTwo S₁ S₂ I₁ I₂ F₁ F₂ (MineZ L E Z H) P₁ P₂ s m₂) :
    RunsRun lib Calls Spawn r tb L E Z Fin s H := by
  have hWI : ∀ q, (fun _ ↦ True : BitVec 64 → Prop) q → F₁ q ∨ MineZ L E Z H q → ¬ IdleW L q := fun q _ h ↦ by
    rcases h with h | ⟨h | h, -⟩
    · exact hFI q h
    · exact fun hi ↦ hi.elim h.2.2.1 h.2.2.2
    · exact hEI q h
  have hacc := (hb.run₁.acc hsucc₁).transGen
  induction hacc generalizing m₂ with
  | intro s _ ih =>
  -- each placement's run converted to the real host's steps, to its end or to the first `Stop`, kept at hand
  have r₁ := hb.run₁.convReach (Stop := fun t ↦ Stop t.pc) (R' := Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe)
    (s₀ := s) hR₁ (fun _ _ h h' ↦ hI₁ _ _ h h') (fun st Q hS hi h ↦ hc₁ st Q hS hi h) .refl hb.inv₁
  have r₂ := hb.run₂.convReach (Stop := fun t ↦ Stop t.pc) (R' := fun s P ↦ ¬ lib s.pc → _root_.step1 Host.exe s P)
    (s₀ := ⟨m₂, s.pc⟩) hR₂ (fun _ _ h h' ↦ hI₂ _ _ h h') (fun st Q hS hi h hl ↦ hc₂ st Q hS hl hi h) .refl hb.inv₂
  refine (runsRun_two_keep hsys hsp hT hlow hM₁ hM₂ hF hWI (fun _ _ h ↦ h.2.2.2)
    (fun _ _ _ _ _ h hl ↦ h.2.2.2 hl) s r₁ m₂ hb.shape hb.second r₂).bind ?_
  rintro s' H' ⟨rfl, m₂', hsh, h2, e₁, e₂, hend⟩
  -- both placements' runs at `s'`, placement 1 reached from `s`
  obtain ⟨o₁, re₁, i₁⟩ : Eventually S₁ P₁ s' ∧ Relation.ReflTransGen (Adv Succ₁ P₁) s s' ∧ I₁ s' := by
    rcases e₁.here with h | ⟨_, h⟩
    · exact h.2
    · exact h.1
  obtain ⟨o₂, -, i₂⟩ : Eventually S₂ P₂ ⟨m₂', s'.pc⟩ ∧ _ ∧ I₂ ⟨m₂', s'.pc⟩ := by
    rcases e₂.here with h | ⟨_, h⟩
    · exact h.2
    · exact h.1
  by_cases hp₁ : P₁ s'
  · exact .done (hfin₁ s' hp₁)
  by_cases hp₂ : P₂ ⟨m₂', s'.pc⟩
  · exact .done (hfin₂ s' m₂' h2 hp₂)
  have hS : Stop s'.pc := by
    rcases hend with h | h
    · exact h.1.resolve_left hp₁
    · exact h.1.resolve_left hp₂
  refine (hskip s' m₂' hS hp₁ hp₂ ⟨hsh, h2, o₁, o₂, i₁, i₂⟩).bind ?_
  rintro s'' H'' (hfin | ⟨rfl, hre, m₂'', hb''⟩)
  · exact .done hfin
  · exact ih s'' ((Relation.transGen_swap (r := Adv Succ₁ P₁)).mpr (Relation.TransGen.trans_right re₁ hre)) hb''

omit K in
/-- An invariant kept by the successors is kept along a reach. -/
theorem inv_reach {Succ : MachineState → MachineState → Prop} {I P : MachineState → Prop}
    (hI : ∀ s t, I s → Succ s t → I t) {s t : MachineState}
    (h : Relation.ReflTransGen (Adv Succ P) s t) (hs : I s) : I t := by
  induction h with
  | refl => exact hs
  | tail _ hv ih => exact hI _ _ ih hv.2

/-- **A site's skip from the real run and the placements' reach** (the per-site price): the real run from the `Stop`
at `s` (the site's head, the window, its tail, each at the real host within its footprint) to its gate `s'`, where
placement 1 stands after at least one of its steps from `s`, and placement 2 after its steps from its own state at
`s` (the head's steps, `drain`'s answer, the tail's steps at each placement's host): both landed runs go on from
there (`Eventually.advance`). -/
theorem siteSkip_of (hsucc₁ : ∀ s t Q, Succ₁ s t → S₁ s Q → Q t) (hsucc₂ : ∀ s t Q, Succ₂ s t → S₂ s Q → Q t)
    (hI₁ : ∀ s t, I₁ s → Succ₁ s t → I₁ t) (hI₂ : ∀ s t, I₂ s → Succ₂ s t → I₂ t)
    {Fin : MachineState → List (BitVec 64 × Nat) → Prop} {s : MachineState} {m₂ : MachineData}
    (hb : AtTwo S₁ S₂ I₁ I₂ F₁ F₂ (MineZ L E Z H) P₁ P₂ s m₂)
    (hreal : RunsRun lib Calls Spawn r tb L E Z (fun s' H' ↦ Fin s' H' ∨ H' = H ∧ ∃ m₂',
      Shape F₁ (MineZ L E Z H) s'.data ∧ Second F₂ (MineZ L E Z H) s'.data m₂' ∧
      Relation.TransGen (Adv Succ₁ P₁) s s' ∧ Relation.ReflTransGen (Adv Succ₂ P₂) ⟨m₂, s.pc⟩ ⟨m₂', s'.pc⟩) s H) :
    SiteSkip lib Calls Spawn r tb L E Z S₁ S₂ Succ₁ I₁ I₂ F₁ F₂ P₁ P₂ Fin s H := by
  refine hreal.bind fun s' H' h ↦ .done ?_
  rcases h with h | ⟨rfl, m₂', hsh, h2, h₁, h₂⟩
  · exact .inl h
  · exact .inr ⟨rfl, h₁, m₂', hsh, h2, hb.run₁.advance hsucc₁ h₁.to_reflTransGen, hb.run₂.advance hsucc₂ h₂,
      inv_reach hI₁ h₁.to_reflTransGen hb.inv₁, inv_reach hI₂ h₂ hb.inv₂⟩

end Run

end ProverAsm.Threads.AltLib
