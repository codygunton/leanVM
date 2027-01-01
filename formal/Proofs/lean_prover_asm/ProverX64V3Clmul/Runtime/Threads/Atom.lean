import ProverX64V3Clmul.Runtime.Threads.Pool.Prefix

/-!
# `Atomic` along a thread's confined run (threads, the general `DrainEnds`)

`Atomic` (`Design/X64.lean`) asks of each step of thread `i` that does not read in one piece: (a) the bytes it reads
are, on its view, as they were at any moment of its window (from its previous step on), and (b) when it is a library
call, no other thread's step in that window reads a byte that the call writes. Here, for a thread whose run is a run
of steps within `R` that read atomically (`StepA`):

- `AtomStep r i n k`: the two clauses for the step at `k`, windows starting at `n` or later; `AtomOn`: for each of
  thread `i`'s steps in a range; `atomic_of`: `Atomic` from `AtomStep` at every step with windows from `0`;
- `Fresh r i n m`: `m` is `n`, or thread `i` stepped just before `m`, so a window of a later step starts at `m` or
  later;
- `NoReadOn`: the premise on the others for clause (b): from `a` up to `b`, while thread `i`'s steps have kept `F`,
  no step of another thread reads a byte of `W`;
- `atom_step`: a step taken after the thread stood at it from a fresh moment, the rely `R` kept meanwhile
  (`KeepOn`), meets both clauses: (a) by the chain of `R` over the window (`keep_chain`), (b) by `NoReadOn`;
- `step_upto`, `run_upto`: `Pool/Prefix.lean`'s `prefix_step` and `prefix_run` with `AtomOn` collected, and, when
  the thread is still running at the moment `M`, the step within `R` it stands at.
-/

namespace ProverAsm.Threads.Lift

open NativeRustcX64 ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **`Atomic`'s clauses for thread `i`'s step at `k`**, for the windows that start at `n` or later. -/
def AtomStep (r : Run (arch lib Call Spawn)) (i n k : Nat) : Prop :=
  ∀ t, (r.s k).thr i = some t → ¬ OnePiece lib t.st ((r.s k).view (arch lib Call Spawn) i) →
    ∀ j, n ≤ j → j ≤ k → (∀ j', j ≤ j' → j' < k → ¬ IS r i j') →
      (∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q →
        ((r.s j).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q) ∧
      (lib t.st.pc → ∀ q, Call.wr t.tb (r.s k).lib (view t.st ((r.s k).view (arch lib Call Spawn) i)) q →
        ∀ j', j ≤ j' → j' < k → ∀ t', (r.s j').thr (r.who j') = some t' →
          Step (arch lib Call Spawn) (r.who j') (r.s j') (r.s (j' + 1)) →
          ¬ Reads lib Call t'.tb (r.s j').lib t'.st ((r.s j').view (arch lib Call Spawn) (r.who j')) q)

/-- **`Atomic`'s clauses for thread `i`'s steps from `a` up to `b`**, windows from `n` on. -/
def AtomOn (r : Run (arch lib Call Spawn)) (i n a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → IS r i k → AtomStep r i n k

/-- **`m` is a fresh moment for windows from `n`**: `n` itself, or just after a step of thread `i`. -/
def Fresh (r : Run (arch lib Call Spawn)) (i n m : Nat) : Prop :=
  n ≤ m ∧ (m = n ∨ ∃ m', m = m' + 1 ∧ IS r i m')

/-- **Thread `i`'s steps from `a` up to `b` read only bytes of `Rd`** (`Reads`, on its view at each step). -/
def ReadOn (r : Run (arch lib Call Spawn)) (i : Nat) (Rd : BitVec 64 → Prop) (a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → IS r i k → ∀ t, (r.s k).thr i = some t →
    ∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q → Rd q

/-- **No other thread reads `W`** from `a` up to `b`, while thread `i`'s steps since `n₀` have kept `F`. -/
def NoReadOn (r : Run (arch lib Call Spawn)) (i : Nat) (F W : BitVec 64 → Prop) (n₀ a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → ¬ IS r i k → Quiet r i F n₀ k → ∀ t', (r.s k).thr (r.who k) = some t' →
    Step (arch lib Call Spawn) (r.who k) (r.s k) (r.s (k + 1)) → ∀ q, W q →
    ¬ Reads lib Call t'.tb (r.s k).lib t'.st ((r.s k).view (arch lib Call Spawn) (r.who k)) q

/-- **`Atomic` from the clauses at every step.** -/
theorem atomic_of {r : Run (arch lib Call Spawn)} (h : ∀ i k, IS r i k → AtomStep r i 0 k) :
    Atomic lib Call Spawn r :=
  fun i k t hw hs ht hone j hj hwin ↦ h i k ⟨hw, hs⟩ t ht hone j (Nat.zero_le _) hj hwin

theorem AtomOn.trans {r : Run (arch lib Call Spawn)} {i n a b c : Nat} (h₁ : AtomOn r i n a b)
    (h₂ : AtomOn r i n b c) : AtomOn r i n a c := fun k h1 h2 hk ↦ by
  rcases Nat.lt_or_ge k b with h | h
  · exact h₁ k h1 h hk
  · exact h₂ k h h2 hk

theorem AtomOn.nil {r : Run (arch lib Call Spawn)} {i n a : Nat} : AtomOn r i n a a :=
  fun _ h1 h2 _ ↦ absurd h2 (by omega)

theorem AtomOn.next {r : Run (arch lib Call Spawn)} {i n a k : Nat} (h : AtomOn r i n a k)
    (hk : IS r i k → AtomStep r i n k) : AtomOn r i n a (k + 1) := fun j h1 h2 hj ↦ by
  rcases Nat.lt_or_ge j k with hjk | hjk
  · exact h j h1 hjk hj
  · obtain rfl : j = k := by omega
    exact hk hj

theorem ReadOn.trans {r : Run (arch lib Call Spawn)} {i : Nat} {Rd : BitVec 64 → Prop} {a b c : Nat}
    (h₁ : ReadOn r i Rd a b) (h₂ : ReadOn r i Rd b c) : ReadOn r i Rd a c := fun k h1 h2 hk ↦ by
  rcases Nat.lt_or_ge k b with h | h
  · exact h₁ k h1 h hk
  · exact h₂ k h h2 hk

theorem ReadOn.nil {r : Run (arch lib Call Spawn)} {i : Nat} {Rd : BitVec 64 → Prop} {a : Nat} :
    ReadOn r i Rd a a :=
  fun _ h1 h2 _ ↦ absurd h2 (by omega)

theorem ReadOn.next {r : Run (arch lib Call Spawn)} {i : Nat} {Rd : BitVec 64 → Prop} {a k : Nat}
    (h : ReadOn r i Rd a k)
    (hk : IS r i k → ∀ t, (r.s k).thr i = some t →
      ∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q → Rd q) :
    ReadOn r i Rd a (k + 1) := fun j h1 h2 hj ↦ by
  rcases Nat.lt_or_ge j k with hjk | hjk
  · exact h j h1 hjk hj
  · obtain rfl : j = k := by omega
    exact hk hj

theorem ReadOn.mono {r : Run (arch lib Call Spawn)} {i : Nat} {Rd Rd' : BitVec 64 → Prop} {a b a' b' : Nat}
    (h : ReadOn r i Rd a b) (hRd : ∀ q, Rd q → Rd' q) (ha : a ≤ a') (hb : b' ≤ b) : ReadOn r i Rd' a' b' :=
  fun k h1 h2 hk t ht q hq ↦ hRd q (h k (by omega) (by omega) hk t ht q hq)

theorem AtomOn.mono {r : Run (arch lib Call Spawn)} {i n a b a' b' : Nat} (h : AtomOn r i n a b) (ha : a ≤ a')
    (hb : b' ≤ b) : AtomOn r i n a' b' :=
  fun k h1 h2 ↦ h k (by omega) (by omega)

theorem Quiet.mono {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {a b c : Nat}
    (h : Quiet r i F a b) (hc : c ≤ b) : Quiet r i F a c :=
  fun j h1 h2 ↦ h j h1 (by omega)

theorem NoReadOn.mono {r : Run (arch lib Call Spawn)} {i : Nat} {F W : BitVec 64 → Prop} {n₀ a b a' b' : Nat}
    (h : NoReadOn r i F W n₀ a b) (ha : a ≤ a') (hb : b' ≤ b) : NoReadOn r i F W n₀ a' b' :=
  fun k h1 h2 ↦ h k (by omega) (by omega)

/-- Nothing is read of an empty `W`. -/
theorem noReadOn_none {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {n₀ a b : Nat} :
    NoReadOn r i F (fun _ ↦ False) n₀ a b :=
  fun _ _ _ _ _ _ _ _ _ hq ↦ hq.elim

theorem Fresh.step {r : Run (arch lib Call Spawn)} {i n m : Nat} (hn : n ≤ m) (h : IS r i m) :
    Fresh r i n (m + 1) :=
  ⟨by omega, .inr ⟨m, rfl, h⟩⟩

/-- **The rely over a window**: with no step of thread `i` from `j` to `k`, the moves between keep `R`, so `R` relates
its view at `j` to its view at `k`. -/
theorem keep_chain (htr : ∀ a b c, R a b → R b c → R a c) {r : Run (arch lib Call Spawn)} {i : Nat}
    {F : BitVec 64 → Prop} {n₀ a b j : Nat} (hk : KeepOn r i F R n₀ a b) (hq : Quiet r i F n₀ b) (hj : a ≤ j) :
    ∀ e, j + e + 1 ≤ b → (∀ j', j ≤ j' → j' < j + e + 1 → ¬ IS r i j') →
      R ((r.s j).view (arch lib Call Spawn) i) ((r.s (j + e + 1)).view (arch lib Call Spawn) i)
  | 0, hb, hw => hk j hj (by omega) (hw j (Nat.le_refl _) (by omega)) (hq.mono (by omega))
  | e + 1, hb, hw => htr _ _ _ (keep_chain htr hk hq hj e (by omega) fun j' h1 h2 ↦ hw j' h1 (by omega))
      (hk (j + e + 1) (by omega) (by omega) (hw _ (by omega) (by omega)) (hq.mono (by omega)))

theorem reads_view {tb : BitVec 64} {l s : MachineState} {d : DataMem} {g : G} (hv : view l d = view s d) {q : BitVec 64} :
    Reads lib Call tb g l d q ↔ Reads lib Call tb g s d q := by
  have hpc : l.pc = s.pc := congrArg (·.pc) hv
  simp only [Reads, hv, hpc]

theorem onePiece_view {l s : MachineState} {d : DataMem} (hv : view l d = view s d) :
    OnePiece lib l d ↔ OnePiece lib s d := by
  have hpc : l.pc = s.pc := congrArg (·.pc) hv
  simp only [OnePiece, hv, hpc]

/-- **A step taken after standing at it from a fresh moment meets `Atomic`'s clauses**: thread `i` steps at `k`,
standing at a step that reads atomically within `R` (`AtomAt`), with `R` kept from the fresh moment `a` up to `k`
and no other thread reading `W` meanwhile. The step itself may be within a larger rely `R'` from library states
`Lg'` (`StepAt`). -/
theorem atom_step (htr : ∀ a b c, R a b → R b c → R a c) {r : Run (arch lib Call Spawn)} {i : Nat}
    {F W Rd : BitVec 64 → Prop} {n₀ n a k : Nat} {tb : BitVec 64} {s : MachineState} {mid : MachineState → Prop}
    {t : Thr MachineState}
    (hfr : Fresh r i n a) (hak : a ≤ k) (ht : (r.s k).thr i = some t) (htb : t.tb = tb)
    (hat : At R t ((r.s k).view (arch lib Call Spawn) i) s) {R' : DataMem → DataMem → Prop} {Lg' : G → Prop}
    (hS : StepAt lib Call Spawn tb F R' Lg' s mid) (hRR : ∀ d d', R d d' → R' d d') (hg' : Lg' (r.s k).lib)
    (hA : AtomAt lib Call tb W Rd R Lg s) (hg : Lg (r.s k).lib) (hk : KeepOn r i F R n₀ a k) (hq : Quiet r i F n₀ k)
    (hnr : NoReadOn r i F W n₀ a k) :
    AtomStep r i n k := by
  intro t' ht' hone j hnj hjk hwin
  obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
  have hja : a ≤ j := by
    obtain ⟨hna, rfl | ⟨m', rfl, hm'⟩⟩ := hfr
    · exact hnj
    · exact Classical.byContradiction fun h ↦ hwin m' (by omega) (by omega) hm'
  obtain ⟨hv, hR⟩ := hat
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hv
  obtain ⟨h1, h2, -⟩ := hA _ _ hg hR
  subst htb
  refine ⟨fun q hrq ↦ ?_, fun hl q hw j' h1' h2' t' ht' hst ↦ ?_⟩
  · rcases h1 with hop | hfix
    · exact absurd ((onePiece_view hv).2 hop) hone
    · rcases Nat.lt_or_ge j k with hlt | hge
      · have hc := keep_chain htr hk hq hja (k - j - 1) (by omega) fun j' h1 h2 ↦ hwin j' h1 (by omega)
        rw [show j + (k - j - 1) + 1 = k by omega] at hc
        exact hfix q ((reads_view hv).1 hrq) _ _ hc
      · obtain rfl : j = k := by omega
        rfl
  · exact hnr j' (by omega) (by omega) (hwin j' h1' h2') (hq.mono (by omega)) t' ht' hst q
      (h2 (hpc ▸ hl) q (hv ▸ hw) (by
        rcases hS with ⟨hnl, -⟩ | ⟨-, -, hlb⟩
        · exact absurd (hpc ▸ hl) hnl
        · exact (hlb _ _ hg' (hRR _ _ hR)).2.2.1 q (hv ▸ hw)))

/-- **A step taken standing at a step that reads only `Rd` reads only `Rd`.** -/
theorem read_step {r : Run (arch lib Call Spawn)} {i k : Nat} {W Rd : BitVec 64 → Prop} {tb : BitVec 64}
    {s : MachineState} {t : Thr MachineState} (htb : t.tb = tb)
    (hat : At R t ((r.s k).view (arch lib Call Spawn) i) s) (hA : AtomAt lib Call tb W Rd R Lg s)
    (hg : Lg (r.s k).lib) :
    ∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q → Rd q := fun q hq ↦ by
  subst htb
  exact (hA _ _ hg hat.2).2.2 q ((reads_view hat.1).1 hq)

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (r : Run (arch lib Call Spawn)) (i : Nat) {tb : BitVec 64} {F W Rd : BitVec 64 → Prop}
  (htr : ∀ a b c, R a b → R b c → R a c) (n₀ n : Nat)

include hsys hsp htr in
/-- **A step with two relies, the library's states after it in their own set** (`step_upto2`): the step is within
`R₀` (between the wait's `R` and the end's `R'`) from the states `Lg'` the thread steps from, the state just after its
first step is one of `Lg₂`, whose bytes `R'` ignores (`hRo₂`), and its end is within `R'`. As for `free`: its contract
asks of the library's state a block that its end no longer holds, and it reads the box that `R` keeps. -/
theorem step_upto3 {R₀ R' : DataMem → DataMem → Prop} {Lg' Lg₂ : G → Prop} (hR0 : ∀ d d', R d d' → R₀ d d')
    (hRR : ∀ d d', R₀ d d' → R' d d')
    {s : MachineState} {mid : MachineState → Prop} (hS : StepAt lib Call Spawn tb F R₀ Lg' s mid)
    (hA : AtomAt lib Call tb W Rd R Lg s)
    (hRo₂ : lib s.pc → ∀ g', Lg₂ g' → ∀ d₁ d₂ d₃, R' d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) →
      R' d₁ d₃) :
    ∀ e m t, (∀ k, m ≤ k → k ≤ m + e → (∀ j, m ≤ j → j < k → ¬ IS r i j) → Lg' (r.s k).lib) →
      (∀ k, m < k → k ≤ m + e → (∀ j, m ≤ j → j + 1 < k → ¬ IS r i j) → Lg₂ (r.s k).lib) →
      (∀ k, m ≤ k → k < m + e → (∀ j, m ≤ j → j < k → ¬ IS r i j) → Lg (r.s k).lib) →
      n₀ ≤ m → Fresh r i n m → Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s m).view (arch lib Call Spawn) i) s →
      (∀ k, m ≤ k → k < m + e → (∀ j, m ≤ j → j < k → ¬ IS r i j) → ¬ IS r i k → Quiet r i F n₀ k →
        R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i)) →
      NoReadOn r i F W n₀ m (m + e) →
      ((r.s (m + e)).thr i = some t ∧ At R t ((r.s (m + e)).view (arch lib Call Spawn) i) s ∧
          Quiet r i F n₀ (m + e) ∧ AtomOn r i n m (m + e) ∧ ReadOn r i Rd m (m + e) ∧
          ∀ j, m ≤ j → j < m + e → ¬ IS r i j) ∨
        ∃ m', m ≤ m' ∧ m' < m + e ∧ IS r i m' ∧ (∀ j, m ≤ j → j < m' → ¬ IS r i j) ∧
          Quiet r i F n₀ (m' + 1) ∧ AtomOn r i n m (m' + 1) ∧ ReadOn r i Rd m (m' + 1) ∧
          (r.s m').thr i = some t ∧ At R t ((r.s m').view (arch lib Call Spawn) i) s ∧ ∃ l m₁,
          (r.s (m' + 1)).thr i = some { t with st := l } ∧
          (¬ lib s.pc → (r.s (m' + 1)).view (arch lib Call Spawn) i = l.data.dmem) ∧
          mid ⟨m₁, l.pc⟩ ∧ R' m₁.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
          { l.data with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } =
            { m₁ with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } := by
  intro e
  induction e with
  | zero =>
    exact fun m t _ _ _ _ _ hq ht _ _ hat _ _ ↦
      Or.inl ⟨ht, hat, hq, AtomOn.nil, ReadOn.nil, fun _ h1 h2 ↦ absurd h2 (by omega)⟩
  | succ e ih =>
    intro m t hg' hg₂ hg hn hfr hq ht htb hr hat hk hnr
    rcases ih m t (fun k h1 h2 ↦ hg' k h1 (by omega)) (fun k h1 h2 ↦ hg₂ k h1 (by omega))
        (fun k h1 h2 ↦ hg k h1 (by omega)) hn hfr hq ht htb hr hat
        (fun k h1 h2 ↦ hk k h1 (by omega)) (hnr.mono (Nat.le_refl _) (by omega))
      with ⟨hte, hate, hqe, hae, hre, hno⟩ | ⟨m', h1, h2, rest⟩
    · -- no step of `i` since `m`: the rely over the window
      have hkw : KeepOn r i F R n₀ m (m + e) := fun k h1 h2 hk' hq' ↦
        hk k h1 (by omega) (fun j hj1 hj2 ↦ hno j hj1 (by omega)) hk' hq'
      have hgs : Lg' (r.s (m + e)).lib := hg' _ (by omega) (by omega) hno
      by_cases hIS : IS r i (m + e)
      · obtain ⟨l, hl, hview, ⟨m₁, hm₁, hag₁, heq₁⟩, hkp, hbuf⟩ :=
          (can_step_buf2 hsys hsp hte htb hr ⟨hate.1, hR0 _ _ hate.2⟩ hgs hS hRR hRo₂).2 _ hIS.2
            (hg₂ _ (by omega) (by omega) fun j h1 h2 ↦ hno j h1 (by omega))
        have hat' := atom_step htr hfr (by omega) hte htb hate hS hR0 hgs hA
          (hg _ (by omega) (by omega) hno) hkw hqe (hnr.mono (Nat.le_refl _) (by omega))
        exact .inr ⟨m + e, by omega, by omega, hIS, hno, hqe.next fun _ ↦ ⟨hkp, hbuf⟩,
          hae.next fun _ ↦ hat', hre.next fun _ t' ht' ↦ by
            obtain rfl := Option.some.inj (hte.symm.trans ht')
            exact read_step htb hate hA (hg _ (by omega) (by omega) hno),
          hte, hate, l, m₁, hl, hview, hm₁, hag₁, heq₁⟩
      · refine .inl ⟨(not_step_keeps r hIS).2 t hte hr, hate.move htr (hk _ (by omega) (by omega) hno hIS hqe),
          hqe.next fun h ↦ absurd h hIS, hae.next fun h ↦ absurd h hIS, hre.next fun h ↦ absurd h hIS,
          fun j h1 h2 ↦ ?_⟩
        rcases Nat.lt_or_ge j (m + e) with h | h
        · exact hno j h1 h
        · obtain rfl : j = m + e := by omega
          exact hIS
    · exact .inr ⟨m', h1, by omega, rest⟩

include hsys hsp htr in
/-- **A step with two relies, up to a moment**: thread `i` waits at the step within `R`, which the others keep, and
the step reads atomically within `R` from library states `Lg` (`AtomAt`), but the step itself is within a larger
rely `R'` from library states `Lg'` (`StepAt`: as a library call after which `R` no longer holds, the bytes `R` keeps
becoming the library's). Standing at the step at the fresh moment `m`, with no reads of `W` from `m` up to `m + e`,
thread `i` still stands there at `m + e`, or took the step at some `m'` before, as `step_upto`, its end within `R'`.
The rely and the library's states are asked for only while thread `i` has not stepped since `m`: `R` kept at each
such moment (`hk`), the library's state in `Lg` there and in `Lg'` there and just after its first step (`hg`, `hg'`).
So a caller can give them from what holds while the thread stands at `s`. -/
theorem step_upto2 {R' : DataMem → DataMem → Prop} {Lg' : G → Prop} (hRR : ∀ d d', R d d' → R' d d')
    {s : MachineState} {mid : MachineState → Prop} (hS : StepAt lib Call Spawn tb F R' Lg' s mid)
    (hA : AtomAt lib Call tb W Rd R Lg s) :
    ∀ e m t, (∀ k, m ≤ k → k ≤ m + e → (∀ j, m ≤ j → j + 1 < k → ¬ IS r i j) → Lg' (r.s k).lib) →
      (∀ k, m ≤ k → k < m + e → (∀ j, m ≤ j → j < k → ¬ IS r i j) → Lg (r.s k).lib) →
      n₀ ≤ m → Fresh r i n m → Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s m).view (arch lib Call Spawn) i) s →
      (∀ k, m ≤ k → k < m + e → (∀ j, m ≤ j → j < k → ¬ IS r i j) → ¬ IS r i k → Quiet r i F n₀ k →
        R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i)) →
      NoReadOn r i F W n₀ m (m + e) →
      ((r.s (m + e)).thr i = some t ∧ At R t ((r.s (m + e)).view (arch lib Call Spawn) i) s ∧
          Quiet r i F n₀ (m + e) ∧ AtomOn r i n m (m + e) ∧ ReadOn r i Rd m (m + e) ∧
          ∀ j, m ≤ j → j < m + e → ¬ IS r i j) ∨
        ∃ m', m ≤ m' ∧ m' < m + e ∧ IS r i m' ∧ (∀ j, m ≤ j → j < m' → ¬ IS r i j) ∧
          Quiet r i F n₀ (m' + 1) ∧ AtomOn r i n m (m' + 1) ∧ ReadOn r i Rd m (m' + 1) ∧
          (r.s m').thr i = some t ∧ At R t ((r.s m').view (arch lib Call Spawn) i) s ∧ ∃ l m₁,
          (r.s (m' + 1)).thr i = some { t with st := l } ∧
          (¬ lib s.pc → (r.s (m' + 1)).view (arch lib Call Spawn) i = l.data.dmem) ∧
          mid ⟨m₁, l.pc⟩ ∧ R' m₁.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
          { l.data with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } =
            { m₁ with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } :=
  fun e m t hg' hg hn hfr hq ht htb hr hat hk hnr ↦
    step_upto3 hsys hsp r i htr n₀ n hRR (fun _ _ h ↦ h) hS hA (fun hl g' hg₂ d₁ d₂ d₃ ↦
      ((hS.resolve_left fun h ↦ h.1 hl).2.2 _ _ (hg' m (Nat.le_refl _) (by omega) fun j h1 h2 ↦ by omega)
        (hRR _ _ hat.2)).2.2.2.2.2.1 g' d₁ d₂ d₃ hg₂) e m t
      (fun k h1 h2 hno ↦ hg' k h1 h2 fun j h1' h2' ↦ hno j h1' (by omega)) (fun k h1 h2 hno ↦ hg' k (by omega) h2 hno)
      hg hn hfr hq ht htb hr hat hk hnr

include hsys hsp htr in
/-- **A step within `R` that reads atomically, up to a moment, the library's states in `Lg` over the window**
(`step_upto2` with one rely). -/
theorem step_upto_le {s : MachineState} {mid : MachineState → Prop}
    (hs : StepA lib Call Spawn tb F W Rd R Lg s mid) :
    ∀ e m t, (∀ k, n₀ ≤ k → k ≤ m + e → Lg (r.s k).lib) →
      n₀ ≤ m → Fresh r i n m → Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s m).view (arch lib Call Spawn) i) s → KeepOn r i F R n₀ m (m + e) →
      NoReadOn r i F W n₀ m (m + e) →
      ((r.s (m + e)).thr i = some t ∧ At R t ((r.s (m + e)).view (arch lib Call Spawn) i) s ∧
          Quiet r i F n₀ (m + e) ∧ AtomOn r i n m (m + e) ∧ ReadOn r i Rd m (m + e) ∧
          ∀ j, m ≤ j → j < m + e → ¬ IS r i j) ∨
        ∃ m', m ≤ m' ∧ m' < m + e ∧ IS r i m' ∧ (∀ j, m ≤ j → j < m' → ¬ IS r i j) ∧
          Quiet r i F n₀ (m' + 1) ∧ AtomOn r i n m (m' + 1) ∧ ReadOn r i Rd m (m' + 1) ∧
          (r.s m').thr i = some t ∧ At R t ((r.s m').view (arch lib Call Spawn) i) s ∧ ∃ l m₁,
          (r.s (m' + 1)).thr i = some { t with st := l } ∧
          (¬ lib s.pc → (r.s (m' + 1)).view (arch lib Call Spawn) i = l.data.dmem) ∧
          mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
          { l.data with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } =
            { m₁ with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } :=
  fun e m t hg hn hfr hq ht htb hr hat hk ↦ step_upto2 hsys hsp r i htr n₀ n (fun _ _ h ↦ h) hs.1 hs.2 e m t
    (fun k h1 h2 _ ↦ hg k (by omega) h2) (fun k h1 h2 _ ↦ hg k (by omega) (by omega)) hn hfr hq ht htb hr hat
    fun k h1 h2 _ ↦ hk k h1 h2

include hsys hsp htr in
/-- **A step within `R` that reads atomically, up to a moment** (`prefix_step`, with `AtomOn`): thread `i`, standing
at the step at the fresh moment `m`, with the rely and no reads of `W` from `m` up to `m + e`, still stands there at
`m + e`, or took the step at some `m'` before, its first step since `m`, the steps meeting `Atomic`'s clauses for
windows from `n` and reading only `Rd`. -/
theorem step_upto (hg : ∀ k, n₀ ≤ k → Lg (r.s k).lib) {s : MachineState} {mid : MachineState → Prop}
    (hs : StepA lib Call Spawn tb F W Rd R Lg s mid) :
    ∀ e m t, n₀ ≤ m → Fresh r i n m → Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s m).view (arch lib Call Spawn) i) s → KeepOn r i F R n₀ m (m + e) →
      NoReadOn r i F W n₀ m (m + e) →
      ((r.s (m + e)).thr i = some t ∧ At R t ((r.s (m + e)).view (arch lib Call Spawn) i) s ∧
          Quiet r i F n₀ (m + e) ∧ AtomOn r i n m (m + e) ∧ ReadOn r i Rd m (m + e) ∧
          ∀ j, m ≤ j → j < m + e → ¬ IS r i j) ∨
        ∃ m', m ≤ m' ∧ m' < m + e ∧ IS r i m' ∧ (∀ j, m ≤ j → j < m' → ¬ IS r i j) ∧
          Quiet r i F n₀ (m' + 1) ∧ AtomOn r i n m (m' + 1) ∧ ReadOn r i Rd m (m' + 1) ∧
          (r.s m').thr i = some t ∧ At R t ((r.s m').view (arch lib Call Spawn) i) s ∧ ∃ l m₁,
          (r.s (m' + 1)).thr i = some { t with st := l } ∧
          (¬ lib s.pc → (r.s (m' + 1)).view (arch lib Call Spawn) i = l.data.dmem) ∧
          mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
          { l.data with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } =
            { m₁ with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } :=
  fun e m t ↦ step_upto_le hsys hsp r i htr n₀ n hs e m t fun k h _ ↦ hg k h

include hsys hsp htr in
/-- **A run within `R` that reads atomically, up to a moment, the library's states in `Lg` up to it** (`run_upto`
with `hg` bounded by `M`). -/
theorem run_upto_le {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (StepA lib Call Spawn tb F W Rd R Lg) Q s) :
    ∀ M m t, (∀ k, n₀ ≤ k → k ≤ M → Lg (r.s k).lib) → n₀ ≤ m → m ≤ M → Fresh r i n m → Quiet r i F n₀ m →
      (r.s m).thr i = some t → t.tb = tb →
      t.mode = .run → At R t ((r.s m).view (arch lib Call Spawn) i) s → KeepOn r i F R n₀ m M →
      NoReadOn r i F W n₀ m M →
      ∃ k, m ≤ k ∧ k ≤ M ∧ Quiet r i F n₀ k ∧ AtomOn r i n m k ∧ ReadOn r i Rd m k ∧ ∃ t' s',
        (r.s k).thr i = some t' ∧ t'.tb = tb ∧
        t'.mode = .run ∧ At R t' ((r.s k).view (arch lib Call Spawn) i) s' ∧
        ((Q s' ∧ Fresh r i n k) ∨ (k = M ∧ ∃ mid, StepA lib Call Spawn tb F W Rd R Lg s' mid)) := by
  induction h with
  | done s hQ =>
    exact fun _ m t _ _ hmM hfr hq ht htb hr hat _ _ ↦
      ⟨m, Nat.le_refl _, hmM, hq, AtomOn.nil, ReadOn.nil, t, s, ht, htb, hr, hat, .inl ⟨hQ, hfr⟩⟩
  | step s mid hs hrest ih =>
    intro M m t hg hn hmM hfr hq ht htb hr hat hk hnr
    have hk' : KeepOn r i F R n₀ m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hk
    have hnr' : NoReadOn r i F W n₀ m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
    rcases step_upto_le hsys hsp r i htr n₀ n hs (M - m) m t (fun k h1 h2 ↦ hg k h1 (by omega)) hn hfr hq ht htb hr
        hat hk' hnr' with
      ⟨hte, hate, hqe, hae, hre, -⟩ | ⟨m', h1, h2, hIS, -, hqm, ham, hrm, -, -, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
    · rw [show m + (M - m) = M by omega] at hte hate hqe hae hre
      exact ⟨M, hmM, Nat.le_refl _, hqe, hae, hre, t, s, hte, htb, hr, hate, .inr ⟨rfl, mid, hs⟩⟩
    · obtain ⟨k, hk1, hk2, hqk, hak, hrk, rest⟩ := ih _ hm₁ M (m' + 1) _ hg (by omega) (by omega)
        (Fresh.step (by have := hfr.1; omega) hIS) hqm hl htb hr (at_end hag₁ heq₁)
        (hk.mono (by omega) (Nat.le_refl _))
        (hnr.mono (by omega) (Nat.le_refl _))
      exact ⟨k, by omega, hk2, hqk, ham.trans hak, hrm.trans hrk, rest⟩

include hsys hsp htr in
/-- **A run within `R` that reads atomically, up to a moment** (`prefix_run`, with `AtomOn`): thread `i`, standing
where the run starts at the fresh moment `m`, with the rely and no reads of `W` from `m` up to `M`, stands at some `k`
up to `M` at an end of the run (`Q`), a fresh moment, or at `M` at a step of the run; its steps up to `k` kept `F`,
met `Atomic`'s clauses for windows from `n` and read only `Rd`. -/
theorem run_upto (hg : ∀ k, n₀ ≤ k → Lg (r.s k).lib) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (StepA lib Call Spawn tb F W Rd R Lg) Q s) :
    ∀ M m t, n₀ ≤ m → m ≤ M → Fresh r i n m → Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb →
      t.mode = .run → At R t ((r.s m).view (arch lib Call Spawn) i) s → KeepOn r i F R n₀ m M →
      NoReadOn r i F W n₀ m M →
      ∃ k, m ≤ k ∧ k ≤ M ∧ Quiet r i F n₀ k ∧ AtomOn r i n m k ∧ ReadOn r i Rd m k ∧ ∃ t' s',
        (r.s k).thr i = some t' ∧ t'.tb = tb ∧
        t'.mode = .run ∧ At R t' ((r.s k).view (arch lib Call Spawn) i) s' ∧
        ((Q s' ∧ Fresh r i n k) ∨ (k = M ∧ ∃ mid, StepA lib Call Spawn tb F W Rd R Lg s' mid)) :=
  fun M m t ↦ run_upto_le hsys hsp r i htr n₀ n h M m t fun k h _ ↦ hg k h

end

end ProverAsm.Threads.Lift
