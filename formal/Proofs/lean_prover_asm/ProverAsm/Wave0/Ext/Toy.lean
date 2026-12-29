import ProverAsm.Wave0.Ext.Table

/-!
# A small system that meets every premise of `deployed` (a held proposal, untrusted)

A test of the premises, no evidence for the deployed process. The system has a main thread with a store buffer, one other
thread, one library call, `__cxa_thread_atexit_impl`, and a signal from outside. The call waits for the library's lock,
takes it, and then returns or ends the process. The other thread takes and gives back the same lock at any time, also while
the call waits: `fair` alone would let the call wait for ever. `toy`: on the witness's host all premises hold of it
together. From one state, in which the lock is taken and memory does not have the main thread's stores yet, the other
thread takes the lock once more before the call, and then the call returns, or ends by the failed registration.

It has no relaxed access (`SitesRun` holds because the host has no site), and its library is the promise's shortest
implementation.
-/

namespace Wave0.External.Toy

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-! ## The system -/

/-- Where the main thread is: in the image; in the call, waiting for the lock; in the call, with the lock. -/
inductive Phase
  | out
  | wait
  | inside

/-- A state. `lock`: the other thread has the library's lock. `buf`: the main thread's memory after each of its stores that did not go to `shared` yet, the oldest first. -/
structure St where
  cpu : MachineState
  shared : DataMem
  buf : List DataMem
  call : Phase
  lock : Bool
  gone : Option Cause

/-- The memory that the main thread sees: with its own waiting stores. -/
def St.mem (p : St) : DataMem := p.buf.getLast?.getD p.shared

def St.view (p : St) : MachineState := ⟨{ p.cpu.data with dmem := p.mem }, p.cpu.pc⟩

/-- The main thread goes to `s`; its new memory waits in the buffer. -/
def St.goes (p : St) (s : MachineState) : St := { p with cpu := s, buf := p.buf ++ [s.data.dmem], call := .out }

theorem view_goes (p : St) (s : MachineState) : (p.goes s).view = s := by
  simp [St.goes, St.view, St.mem]

theorem view_drain {p : St} {d : DataMem} {ds : List DataMem} (h : p.buf = d :: ds) :
    St.view { p with shared := d, buf := ds } = p.view := by
  cases ds <;> simp [St.view, St.mem, h, List.getLast?_cons]

section
variable [_root_.Host]

/-- What one move of the main thread in the image does to its view. -/
def Runs (tb : BitVec 64) (v s : MachineState) : Prop :=
  ((∃ next, Site v.pc next) ∧ RelaxedTlsStep tb v s) ∨
  ((∀ next, ¬ Site v.pc next) ∧ (∃ P, step1 _root_.Host.exe v P) ∧ ∀ P, step1 _root_.Host.exe v P → P s)

/-- The transitions. The library's function is at the offset `a` of `o`. -/
inductive Step (E : Table) (tb : BitVec 64) (o : Dso) (a : Nat) : St → Actor → St → Prop
  /-- An instruction of the image. -/
  | image (p s) (h1 : p.gone = none) (h2 : p.call = .out) (h3 : ∀ c, ¬ AtEntry E p.view.pc c) (h4 : Runs tb p.view s) :
      Step E tb o a p (.thread 0) (p.goes s)
  /-- The main thread goes into the library, and waits for the lock. -/
  | enter (p) (h1 : p.gone = none) (h2 : p.call = .out) (h3 : ∃ c, AtEntry E p.view.pc c ∧ c.pre p.view.data) :
      Step E tb o a p (.thread 0) { p with call := .wait }
  /-- It gets the lock, if it is free. -/
  | get (p) (h1 : p.gone = none) (h2 : p.call = .wait) (h3 : p.lock = false) :
      Step E tb o a p (.thread 0) { p with call := .inside }
  /-- The call gives the lock back and returns. -/
  | ret (p) (h1 : p.gone = none) (h2 : p.call = .inside) :
      Step E tb o a p (.thread 0) (p.goes (back p.view.data 0))
  /-- The call's own allocation fails, and the main thread ends the process itself. -/
  | oom (p) (h1 : p.gone = none) (h2 : p.call = .inside) :
      Step E tb o a p (.thread 0) { p with gone := some (.registerOom o a p.view.data) }
  /-- The other thread takes the lock, also before a call that waits. -/
  | take (p) (h1 : p.gone = none) (h2 : p.call ≠ .inside) (h3 : p.lock = false) :
      Step E tb o a p (.thread 1) { p with lock := true }
  | release (p) (h1 : p.gone = none) (h2 : p.lock = true) : Step E tb o a p (.thread 1) { p with lock := false }
  /-- The oldest waiting store of the main thread goes to memory. -/
  | drain (p) (d : DataMem) (ds : List DataMem) (h1 : p.gone = none) (h2 : p.buf = d :: ds) :
      Step E tb o a p (.drain 0) { p with shared := d, buf := ds }
  /-- A signal from outside ends the process. -/
  | kill (p) (h1 : p.gone = none) : Step E tb o a p .async { p with gone := some .other }

/-- **The toy system.** -/
def sys (E : Table) (tb : BitVec 64) (o : Dso) (a : Nat) : System :=
  ⟨St, Step E tb o a, St.view, St.gone, fun _ i => i ≤ 1, fun p i => i = 0 ∧ p.call = .wait⟩

/-- The process runs, and the main thread is not in the library. The buffer and the lock may be in any state. -/
def Good (p : St) : Prop := p.gone = none ∧ p.call = .out

/-- The table's calls can end as the toy ends them. -/
def Fits (E : Table) : Prop :=
  ∀ l c m, E l c → c.pre m → c.Returns m (back m 0) ∧ c.halts m (.registerOom m)

variable {E : Table} {tb : BitVec 64} {o : Dso} {a : Nat}

/-! ## The premises on the image and on the others -/

theorem quiet : Quiet (sys E tb o a) Good := by
  rintro p x q ⟨g1, g2⟩ h0 h1 h
  cases h with
  | image | enter | get | ret | oom => exact absurd rfl h0
  | take | release => exact ⟨⟨g1, g2⟩, rfl⟩
  | drain d ds _ hb => exact ⟨⟨g1, g2⟩, view_drain hb⟩
  | kill => exact absurd rfl h1

theorem imageRuns : ImageRuns (sys E tb o a) Good E := by
  rintro p P ⟨g1, g2⟩ hns hn h
  obtain ⟨s, hs⟩ := all_outcome ⟨P, h⟩
  refine ⟨⟨_, .image p s g1 g2 hn (.inr ⟨hns, ⟨P, h⟩, hs⟩)⟩, fun q hq => ?_⟩
  cases hq with
  | image s _ _ _ hr =>
    refine ⟨⟨g1, rfl⟩, ?_⟩
    refine (congrArg P (view_goes p s)).mpr ?_
    rcases hr with ⟨⟨next, h'⟩, -⟩ | ⟨-, -, hr⟩
    · exact absurd h' (hns next)
    · exact hr P h
  | enter _ _ h3 => obtain ⟨c, h3, -⟩ := h3; exact absurd h3 (hn c)
  | get _ h2 | ret _ h2 | oom _ h2 => rw [g2] at h2; cases h2

theorem sitesRun : SitesRun (sys E tb o a) Good E tb := by
  rintro p next ⟨g1, g2⟩ hs hn hw
  refine ⟨⟨_, .image p ⟨{ p.view.data with regs := p.view.data.regs.set64 .rax tb }, p.view.pc + 12⟩ g1 g2 hn
    (.inl ⟨⟨next, hs⟩, hw, rfl, rfl⟩)⟩, fun q hq => ?_⟩
  cases hq with
  | image s _ _ _ hr =>
    refine ⟨⟨g1, rfl⟩, ?_⟩
    refine (congrArg (RelaxedTlsStep tb (St.view p)) (view_goes p s)).mpr ?_
    rcases hr with ⟨-, hr⟩ | ⟨h', -⟩
    · exact hr
    · exact absurd hs (h' next)
  | enter _ _ h3 => obtain ⟨c, h3, -⟩ := h3; exact absurd h3 (hn c)
  | get _ h2 | ret _ h2 | oom _ h2 => rw [g2] at h2; cases h2

/-! ## The call -/

/-- The main thread is in the call that it entered with the view `v`. -/
def In (v : MachineState) (p : St) : Prop := p.gone = none ∧ p.call ≠ .out ∧ p.view = v

/-- The call entered with `v` ended. -/
def Ended (o : Dso) (a : Nat) (v : MachineState) (p : St) : Prop :=
  (Good p ∧ p.view = back v.data 0) ∨ p.gone = some (.registerOom o a v.data)

/-- A move from inside the call: it ends the call or leaves the main thread there. With the lock, the main thread's own move
ends it. -/
theorem call_step {v : MachineState} {p q : St} {x : Actor} (hI : In v p) (h : Step E tb o a p x q) (hx : x ≠ .async) :
    Ended o a v q ∨ (In v q ∧ (p.call = .inside → q.call = .inside ∧ x ≠ .thread 0)) := by
  obtain ⟨g1, g2, rfl⟩ := hI
  cases h with
  | image _ _ h2 | enter _ h2 => exact absurd h2 g2
  | get _ h2 => exact .inr ⟨⟨g1, (fun h => by cases h), rfl⟩, fun h => by rw [h2] at h; cases h⟩
  | ret => exact .inl (.inl ⟨⟨g1, rfl⟩, view_goes _ _⟩)
  | oom => exact .inl (.inr rfl)
  | take | release => exact .inr ⟨⟨g1, g2, rfl⟩, fun h => ⟨h, fun h => by cases h⟩⟩
  | drain d ds _ hb => exact .inr ⟨⟨g1, g2, view_drain hb⟩, fun h => ⟨h, fun h => by cases h⟩⟩
  | kill => exact absurd rfl hx

/-- **The call is total**: EVERY admitted execution comes to its return or to the failed registration. -/
theorem callTotal {run : LoadedRun} {b : Binding} (hb : b ∈ run.bindings) (hs : b.sym = "__cxa_thread_atexit_impl")
    (hB : Bound run E) (hF : Fits E) : LibTotal (sys E tb b.provider b.target) Good run E := by
  intro b' hb' c hc p hp hpc hpre ρ α hA h0
  have hat : AtEntry E p.view.pc c := ⟨b'.sym, hc, by rw [hB.addr b' hb' ⟨c, hc⟩]; exact congrArg some hpc.symm⟩
  obtain ⟨n, hn⟩ := main_moves (R := fun q => In p.view q) quiet hp (fun q ⟨g1, g2⟩ e => by
    have e : q.view = p.view := e
    refine ⟨⟨_, .enter q g1 g2 ⟨c, e ▸ hat, e ▸ hpre⟩⟩, fun q' hq' => ?_⟩
    cases hq' with
    | image _ _ _ h3 => exact absurd (e ▸ hat) (h3 c)
    | enter => exact ⟨g1, (fun h => by cases h), e⟩
    | get _ h2 | ret _ h2 | oom _ h2 => rw [g2] at h2; cases h2) hA h0
  suffices h : ∃ k, Ended b.provider b.target p.view (ρ k) by
    obtain ⟨k, ⟨h1, h2⟩ | h⟩ := h
    · refine ⟨k, .inl ⟨h1, ?_⟩⟩
      show c.Returns p.view.data (St.view (ρ k))
      rw [h2]
      exact (hF _ c _ hc hpre).1
    · exact ⟨k, .inr ⟨_, (hF _ c _ hc hpre).2, b, hb, hs, h⟩⟩
  refine Classical.byContradiction fun hno => ?_
  have next : ∀ k, In p.view (ρ k) → In p.view (ρ (k + 1)) ∧
      (St.call (ρ k) = .inside → St.call (ρ (k + 1)) = .inside ∧ α k ≠ some (.thread 0)) := by
    intro k hk
    rcases hA.exec k with ⟨x, hx, h⟩ | ⟨hx, e, -⟩
    · rcases call_step hk h (fun h => hA.noAsync k (h ▸ hx)) with h | ⟨h1, h2⟩
      · exact absurd ⟨_, h⟩ hno
      · exact ⟨h1, fun h => ⟨(h2 h).1, fun h' => (h2 h).2 (Option.some.inj (hx.symm.trans h'))⟩⟩
    · rw [e, hx]
      exact ⟨hk, fun h => ⟨h, fun h => by cases h⟩⟩
  have stay : ∀ k, In p.view (ρ (n + k)) := fun k => by
    induction k with
    | zero => exact hn
    | succ k ih => exact (next _ ih).1
  have stay' : ∀ m, n ≤ m → In p.view (ρ m) := fun m hm => by
    have := stay (m - n)
    rwa [show n + (m - n) = m by omega] at this
  -- `locks`: the wait ends.
  obtain ⟨m, hm, hl⟩ : ∃ m, n ≤ m ∧ St.call (ρ m) = .inside := by
    cases h : St.call (ρ n) with
    | out => exact absurd h hn.2.1
    | inside => exact ⟨n, Nat.le_refl _, h⟩
    | wait =>
      obtain ⟨m, hm, h' | h'⟩ := hA.locks 0 n (Nat.zero_le 1) ⟨rfl, h⟩
      · refine ⟨m, hm, ?_⟩
        cases h2 : St.call (ρ m) with
        | out => exact absurd h2 (stay' m hm).2.1
        | inside => rfl
        | wait => exact absurd ⟨rfl, h2⟩ h'
      · exact absurd (stay' m hm).1 h'
  have held : ∀ k, St.call (ρ (m + k)) = .inside := fun k => by
    induction k with
    | zero => exact hl
    | succ k ih => exact ((next _ (stay' _ (Nat.le_trans hm (Nat.le_add_right _ _)))).2 ih).1
  have held' : ∀ k, m ≤ k → St.call (ρ k) = .inside := fun k hk => by
    have := held (k - m)
    rwa [show m + (k - m) = k by omega] at this
  obtain ⟨k, hk, h⟩ := hA.fair (.thread 0) (fun h => by cases h) m fun k hk =>
    ⟨_, .ret (ρ k) (stay' k (Nat.le_trans hm hk)).1 (held' k hk)⟩
  exact ((next k (stay' k (Nat.le_trans hm hk))).2 (held' k hk)).2 h

end

/-! ## Admitted executions exist -/

/-- **A fair execution from each state**, for a system in which only the actors `A 0 … A (K - 1)` and signals from outside
move: at the time `n` the actor `A (n % K)` goes first, and if it cannot, `B`. -/
theorem fair_run (Y : System) (A : Nat → Actor) (B : Actor) {K : Nat} (hK : 0 < K) (hA : ∀ i, A i ≠ .async)
    (hB : B ≠ .async)
    (hc : ∀ p x q, x ≠ .async → Y.step p x q → ∃ i < K, A i = x) (p : Y.State) :
    ∃ (ρ : Nat → Y.State) (α : Nat → Option Actor), ρ 0 = p ∧
      (∀ n, (∃ x, α n = some x ∧ Y.step (ρ n) x (ρ (n + 1))) ∨
        (α n = none ∧ ρ (n + 1) = ρ n ∧ ∀ x q, x ≠ .async → ¬ Y.step (ρ n) x q)) ∧
      (∀ x, x ≠ .async → ∀ n, (∀ m, n ≤ m → ∃ q, Y.step (ρ m) x q) → ∃ m, n ≤ m ∧ α m = some x) ∧
      (∀ n, α n ≠ some .async) ∧
      ∀ n, ((∃ q, Y.step (ρ n) (A (n % K)) q) → α n = some (A (n % K))) ∧
        ((¬ ∃ q, Y.step (ρ n) (A (n % K)) q) → (∃ q, Y.step (ρ n) B q) → α n = some B) := by
  have pick : ∀ z : Nat × Y.State, ∃ r : Option Actor × Y.State,
      ((∃ x, r.1 = some x ∧ Y.step z.2 x r.2) ∨ (r.1 = none ∧ r.2 = z.2 ∧ ∀ x q, x ≠ .async → ¬ Y.step z.2 x q)) ∧
      ((∃ q, Y.step z.2 (A (z.1 % K)) q) → r.1 = some (A (z.1 % K))) ∧
      ((¬ ∃ q, Y.step z.2 (A (z.1 % K)) q) → (∃ q, Y.step z.2 B q) → r.1 = some B) ∧ r.1 ≠ some .async := by
    rintro ⟨n, p⟩
    by_cases h : ∃ q, Y.step p (A (n % K)) q
    · obtain ⟨q, h⟩ := h
      exact ⟨(some (A (n % K)), q), .inl ⟨_, rfl, h⟩, fun _ => rfl, fun e => absurd ⟨q, h⟩ e,
        fun e => hA _ (Option.some.inj e)⟩
    · by_cases h0 : ∃ q, Y.step p B q
      · obtain ⟨q, h0⟩ := h0
        exact ⟨(some B, q), .inl ⟨_, rfl, h0⟩, fun e => absurd e h, fun _ _ => rfl, fun e => hB (Option.some.inj e)⟩
      · by_cases h' : ∃ x q, x ≠ .async ∧ Y.step p x q
        · obtain ⟨x, q, hx, h'⟩ := h'
          exact ⟨(some x, q), .inl ⟨_, rfl, h'⟩, fun e => absurd e h, fun _ e => absurd e h0,
            fun e => hx (Option.some.inj e)⟩
        · exact ⟨(none, p), .inr ⟨rfl, rfl, fun x q hx hq => h' ⟨x, q, hx, hq⟩⟩, fun e => absurd e h,
            fun _ e => absurd e h0, fun e => by cases e⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  let ρ : Nat → Y.State := fun n => Nat.rec p (fun n q => (f (n, q)).2) n
  refine ⟨ρ, fun n => (f (n, ρ n)).1, rfl, fun n => (hf (n, ρ n)).1, fun x hx n hn => ?_,
    fun n => (hf (n, ρ n)).2.2.2, fun n => ⟨(hf (n, ρ n)).2.1, (hf (n, ρ n)).2.2.1⟩⟩
  obtain ⟨q, hq⟩ := hn n (Nat.le_refl _)
  obtain ⟨i, hi, rfl⟩ := hc _ x q hx hq
  have hm : (n * K + i) % K = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hle : n ≤ n * K + i := Nat.le_trans (Nat.le_mul_of_pos_right n hK) (Nat.le_add_right _ _)
  refine ⟨n * K + i, hle, ?_⟩
  have h := (hf (n * K + i, ρ (n * K + i))).2.1
  simp only [hm] at h
  exact h (hn _ hle)

/-- `x` and then `f`. -/
def cons {β : Type} (x : β) (f : Nat → β) : Nat → β
  | 0 => x
  | n + 1 => f n

/-- One more move before an admitted execution. -/
theorem admitted_cons {Y : System} {p q : Y.State} {x : Actor} (h : Y.step p x q) (hx : x ≠ .async)
    (hl : ∀ i, Y.alive p i → Y.alive q i) {ρ : Nat → Y.State} {α : Nat → Option Actor} (hA : Y.Admitted ρ α)
    (h0 : ρ 0 = q) : Y.Admitted (cons p ρ) (cons (some x) α) where
  exec n := by
    cases n with
    | zero => exact .inl ⟨x, rfl, by show Y.step p x (ρ 0); rw [h0]; exact h⟩
    | succ n => exact hA.exec n
  fair y hy n hn := by
    obtain ⟨m, hm, e⟩ := hA.fair y hy n fun m hm => hn (m + 1) (by omega)
    exact ⟨m + 1, by omega, e⟩
  noAsync n := by
    cases n with
    | zero => exact fun e => hx (Option.some.inj e)
    | succ n => exact hA.noAsync n
  locks i n ha hn := by
    cases n with
    | zero =>
      by_cases h1 : Y.waits (ρ 0) i
      · obtain ⟨m, -, e⟩ := hA.locks i 0 (by rw [h0]; exact hl i ha) h1
        exact ⟨m + 1, by omega, e⟩
      · exact ⟨1, by omega, .inl h1⟩
    | succ n =>
      obtain ⟨m, hm, e⟩ := hA.locks i n ha hn
      exact ⟨m + 1, by omega, e⟩

section
variable [_root_.Host] {E : Table} {tb : BitVec 64} {o : Dso} {a : Nat}

/-- The toy's three actors, in turn, the main thread twice. -/
def turn : Nat → Actor
  | 0 => .thread 0
  | 1 => .thread 0
  | 2 => .thread 1
  | _ => .drain 0

/-- **An admitted execution exists from EVERY state of the toy.** The schedule gives the lock to a call that waits: if the
main thread's turn comes and the lock is taken, the other thread gives it back, and the next turn is the main thread's
again. -/
theorem admitted (p : St) : ∃ ρ α, (sys E tb o a).Admitted ρ α ∧ ρ 0 = p := by
  obtain ⟨ρ, α, h0, h1, h2, h3, h4⟩ := fair_run (sys E tb o a) turn (.thread 1) (K := 4) (by decide)
    (fun i h => by unfold turn at h; split at h <;> cases h) (fun h => by cases h)
    (fun p x q hx h => by
      cases h with
      | image | enter | get | ret | oom => exact ⟨0, by decide, rfl⟩
      | take | release => exact ⟨2, by decide, rfl⟩
      | drain => exact ⟨3, by decide, rfl⟩
      | kill => exact absurd rfl hx) p
  refine ⟨ρ, α, ⟨h1, h2, h3, ?_⟩, h0⟩
  rintro i n - ⟨rfl, -⟩
  refine Classical.byContradiction fun hno => ?_
  have key : ∀ m, n ≤ m → St.call (ρ m) = .wait ∧ St.gone (ρ m) = none := fun m hm =>
    ⟨Classical.byContradiction fun h => hno ⟨m, hm, .inl fun h' => h h'.2⟩,
      Classical.byContradiction fun h => hno ⟨m, hm, .inr h⟩⟩
  -- With a free lock, the main thread's turn ends the wait.
  have go : ∀ m, n ≤ m → turn (m % 4) = .thread 0 → St.lock (ρ m) = false → False := by
    intro m hm ht hl
    have hen : ∃ q, (sys E tb o a).step (ρ m) (.thread 0) q := ⟨_, .get (ρ m) (key m hm).2 (key m hm).1 hl⟩
    have hα := (h4 m).1 (by rw [ht]; exact hen)
    rw [ht] at hα
    rcases h1 m with ⟨x, hx, h⟩ | ⟨hx, -⟩
    · obtain rfl := Option.some.inj (hx.symm.trans hα)
      have hw := (key m hm).1
      have hw' := (key (m + 1) (by omega)).1
      revert hw'
      generalize ρ (m + 1) = q at h ⊢
      cases h with
      | image _ _ h2 | enter _ h2 | ret _ h2 | oom _ h2 => rw [hw] at h2; cases h2
      | get => exact fun h => by cases h
    · rw [hα] at hx; cases hx
  have h40 : 4 * n % 4 = 0 := Nat.mul_mod_right 4 n
  have h41 : (4 * n + 1) % 4 = 1 := by omega
  cases hl : St.lock (ρ (4 * n)) with
  | false => exact go (4 * n) (by omega) (by rw [h40]; rfl) hl
  | true =>
    have hk := key (4 * n) (by omega)
    have hα := (h4 (4 * n)).2 (by
      rw [h40]
      rintro ⟨q, h⟩
      generalize ρ (4 * n) = r at h hk hl
      cases h with
      | image _ _ h2 | enter _ h2 | ret _ h2 | oom _ h2 => rw [hk.1] at h2; cases h2
      | get _ _ h3 => rw [hl] at h3; cases h3) ⟨_, .release (ρ (4 * n)) hk.2 hl⟩
    refine go (4 * n + 1) (by omega) (by rw [h41]; rfl) ?_
    rcases h1 (4 * n) with ⟨x, hx, h⟩ | ⟨hx, -⟩
    · obtain rfl := Option.some.inj (hx.symm.trans hα)
      generalize ρ (4 * n + 1) = q at h ⊢
      cases h with
      | take _ _ h3 => rw [hl] at h3; cases h3
      | release => rfl
    · rw [hα] at hx; cases hx

theorem someRun : SomeRun (sys E tb o a) Good := fun p _ => admitted p

/-- **The contended case**: from a state at the call's entry with the lock taken, the call waits, the other thread gives the
lock back and takes it once more, and only then the call gets it. After that some admitted execution returns, and some ends
by the failed registration. So the assumption on schedules forbids neither the contention nor one of the ends. -/
theorem both_ends {p : St} (hp : Good p) (hl : p.lock = true) (hc : ∃ c, AtEntry E p.view.pc c ∧ c.pre p.view.data) :
    (∃ ρ α, (sys E tb o a).Admitted ρ α ∧ ρ 0 = p ∧ St.call (ρ 3) = .wait ∧ St.lock (ρ 2) = false ∧
      St.lock (ρ 3) = true ∧ St.view (ρ 6) = back p.view.data 0) ∧
    ∃ ρ α, (sys E tb o a).Admitted ρ α ∧ ρ 0 = p ∧ St.gone (ρ 6) = some (.registerOom o a p.view.data) := by
  obtain ⟨g1, g2⟩ := hp
  let p1 : St := { p with call := .wait }
  let p2 : St := { p1 with lock := false }
  let p3 : St := { p2 with lock := true }
  let p4 : St := { p3 with lock := false }
  let p5 : St := { p4 with call := .inside }
  have s1 : Step E tb o a p (.thread 0) p1 := .enter p g1 g2 hc
  have s2 : Step E tb o a p1 (.thread 1) p2 := .release p1 g1 hl
  have s3 : Step E tb o a p2 (.thread 1) p3 := .take p2 g1 (fun h => by cases h) rfl
  have s4 : Step E tb o a p3 (.thread 1) p4 := .release p3 g1 rfl
  have s5 : Step E tb o a p4 (.thread 0) p5 := .get p4 g1 rfl rfl
  have go : ∀ q, Step E tb o a p5 (.thread 0) q → ∃ ρ α, (sys E tb o a).Admitted ρ α ∧ ρ 0 = p ∧ ρ 2 = p2 ∧ ρ 3 = p3 ∧
      ρ 6 = q := by
    intro q h
    obtain ⟨ρ, α, hA, h0⟩ := admitted (E := E) (tb := tb) (o := o) (a := a) q
    have h5 := admitted_cons (Y := sys E tb o a) h (fun h => by cases h) (fun _ h => h) hA h0
    have h4 := admitted_cons (Y := sys E tb o a) s5 (fun h => by cases h) (fun _ h => h) h5 rfl
    have h3 := admitted_cons (Y := sys E tb o a) s4 (fun h => by cases h) (fun _ h => h) h4 rfl
    have h2 := admitted_cons (Y := sys E tb o a) s3 (fun h => by cases h) (fun _ h => h) h3 rfl
    have h1 := admitted_cons (Y := sys E tb o a) s2 (fun h => by cases h) (fun _ h => h) h2 rfl
    exact ⟨_, _, admitted_cons (Y := sys E tb o a) s1 (fun h => by cases h) (fun _ h => h) h1 rfl, rfl, rfl, rfl, h0⟩
  obtain ⟨ρ, α, hA, h0, e2, e3, e⟩ := go _ (.ret p5 g1 rfl)
  obtain ⟨ρ', α', hA', h0', -, -, e'⟩ := go _ (.oom p5 g1 rfl)
  exact ⟨⟨ρ, α, hA, h0, by rw [e3], by rw [e2], by rw [e3], by rw [e]; exact view_goes _ _⟩, ρ', α', hA', h0',
    by rw [e']; rfl⟩

end

/-! ## On the witness's host -/

/-- The one library call: the promise of `RuntimeTable` for `__cxa_thread_atexit_impl`, word for word. -/
def OneCall [Kraken.Labels] (rt : Runtime) (e : BitVec 64) : Table :=
  fun l c => l = "__cxa_thread_atexit_impl" ∧ RuntimeTable rt 0 e l c

theorem fits [Kraken.Labels] {rt : Runtime} {e : BitVec 64} : Fits (OneCall rt e) := by
  rintro l c m ⟨hl, hc⟩ hm
  cases hc with
  | cxaThreadAtexit S h σ =>
    exact ⟨⟨rfl, back_rsp m 0, ⟨σ, back_rt 0 _ hm.1.1, rfl, fun _ _ h => h⟩, hm.2⟩, rfl⟩
  | _ => exact absurd hl (by decide)

/-- An object with no content: the toy has only the address. -/
def obj : Dso := ⟨0, 0, ⟨#[]⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, []⟩

/-- Where the witness's host has the call. -/
noncomputable def target : Nat :=
  letI : _root_.Host := LibcWitness.host
  ((Kraken.Labels.label? "__cxa_thread_atexit_impl").getD 0).toBitVec.toNat

noncomputable def bind : Binding := ⟨"__cxa_thread_atexit_impl", obj, target⟩

noncomputable def run : LoadedRun :=
  let s : Snapshot := ⟨[], fun _ => none, ⟨LibcWitness.m0, 0⟩⟩
  ⟨obj, obj, [], [bind], 0#64, s, s, s⟩

theorem label_some :
    letI : _root_.Host := LibcWitness.host
    Kraken.Labels.label? "__cxa_thread_atexit_impl" = some (Int64.ofNat target) := by
  let _ : _root_.Host := LibcWitness.host
  obtain ⟨k, hp⟩ := LibcWitness.host_libc
  obtain ⟨t, ht⟩ := hp.1
  obtain ⟨d, hd, hl⟩ := List.any_eq_true.mp
    (show LibcWitness.libc.any (·.isLabel "__cxa_thread_atexit_impl") = true by decide +kernel)
  have hm : d ∈ _root_.Host.prog := List.mem_of_mem_drop (ht ▸ List.mem_append_left _ hd)
  have hs : (_root_.Host.prog.findIdx? (·.isLabel "__cxa_thread_atexit_impl")).isSome := by
    rw [List.findIdx?_isSome]
    exact List.any_eq_true.mpr ⟨d, hm, hl⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
  have h := Kraken.label?_eq_some_addrOf hi
  have e : target = _ := congrArg (fun x => (Option.getD x 0).toBitVec.toNat) h
  refine h.trans (congrArg some (Int64.toBitVec_inj.mp ?_))
  rw [e, Int64.toBitVec_ofNat']
  exact ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)).symm

theorem run_bound :
    letI : _root_.Host := LibcWitness.host
    ∀ e, Bound run (OneCall LibcWitness.wrt e) := by
  let _ : _root_.Host := LibcWitness.host
  intro e
  refine ⟨fun l c ⟨hl, _⟩ => ⟨bind, List.mem_singleton.mpr rfl, hl.symm⟩, fun b hb _ => ?_⟩
  obtain rfl := List.mem_singleton.mp hb
  show Kraken.Labels.label? "__cxa_thread_atexit_impl" = some (Int64.ofNat (0 + target))
  rw [Nat.zero_add]
  exact label_some

/-- The first directive of a thread-local pair. -/
def isPairLea : Directive → Bool
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) { base := some .rip, idx := none, disp := .sub (.label _) _ })) => true
  | _ => false

/-- The witness's host has no relaxed access. -/
theorem no_site :
    letI : _root_.Host := LibcWitness.host
    ∀ pc next, ¬ Site pc next := by
  let _ : _root_.Host := LibcWitness.host
  rintro pc next ⟨k, ld, h, -⟩
  have hall : _root_.Host.prog.all (fun d => !isPairLea d) = true :=
    mkX64Host_prog_all LibcWitness.spec LibcWitness.lay LibcWitness.lay_structuralOk _ (by decide +kernel) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨d, ds, e, hd⟩ : ∃ d ds, tlsPair ld = d :: ds ∧ isPairLea d = true := ⟨_, _, rfl, rfl⟩
  have hm : d ∈ _root_.Host.prog :=
    List.mem_of_mem_drop (List.mem_of_mem_take (by rw [Wave0.LoadBind.prog_pair h, e]; exact List.mem_cons_self))
  have := List.all_eq_true.mp hall _ hm
  rw [hd] at this
  cases this

/-- The start: at the call's entry, with the lock taken by the other thread. Shared memory is empty: all that the main
thread sees is still in its buffer. -/
noncomputable def start : St :=
  ⟨⟨LibcWitness.m0, Int64.ofNat target⟩, ∅, [LibcWitness.m0.dmem], .out, true, none⟩

/-- **All premises of `deployed` hold together, of one system**, for the promise of `__cxa_thread_atexit_impl`: the binding,
`Quiet`, `ImageRuns`, `SitesRun`, the sites' length, `LibTotal` (so `CallTotal` of the call), `SomeRun`. The state `start` is
`Good`, at the call's entry and admitted by the promise. From it, in some admitted execution the other thread takes the lock
again while the call waits, and the call returns; and some admitted execution ends by the failed registration at the bound
target, in this invocation. -/
theorem toy :
    letI : _root_.Host := LibcWitness.host
    let E := OneCall LibcWitness.wrt 0x10000000#64
    let Y := sys E 0#64 bind.provider bind.target
    Bound run E ∧ Quiet Y Good ∧ ImageRuns Y Good E ∧ SitesRun Y Good E 0#64 ∧
      (∀ pc next, Site pc next → next = pc + 12) ∧ LibTotal Y Good run E ∧ SomeRun Y Good ∧
      Good start ∧ (∃ c, AtEntry E start.view.pc c ∧ c.pre start.view.data) ∧
      (∃ ρ α, Y.Admitted ρ α ∧ ρ 0 = start ∧ St.call (ρ 3) = .wait ∧ St.lock (ρ 2) = false ∧ St.lock (ρ 3) = true ∧
        Y.view (ρ 6) = back start.view.data 0) ∧
      ∃ ρ α, Y.Admitted ρ α ∧ ρ 0 = start ∧ Y.Shows run (.registerOom start.view.data) (ρ 6) := by
  let _ : _root_.Host := LibcWitness.host
  intro E Y
  have hB : Bound run E := run_bound _
  have hc : ∃ c, AtEntry E start.view.pc c ∧ c.pre start.view.data :=
    ⟨_, ⟨_, ⟨rfl, .cxaThreadAtexit 16 (Nat.zero_le _) LibcWitness.σ0⟩, label_some⟩, jointWitness.2.2, rfl⟩
  obtain ⟨h1, ρ, α, h2, h3, h4⟩ := both_ends (E := E) (tb := 0#64) (o := bind.provider) (a := bind.target) (p := start)
    ⟨rfl, rfl⟩ rfl hc
  exact ⟨hB, quiet, imageRuns, sitesRun, fun _ _ h => absurd h (no_site _ _),
    callTotal (List.mem_singleton.mpr rfl) rfl hB fits, someRun, ⟨rfl, rfl⟩, hc, h1, ρ, α, h2, h3, bind,
    List.mem_singleton.mpr rfl, rfl, h4⟩

end Wave0.External.Toy
