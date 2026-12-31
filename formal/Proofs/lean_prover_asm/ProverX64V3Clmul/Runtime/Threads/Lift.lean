import ProverX64V3Clmul.Runtime.Threads.ReadFrame
import Elf.X64.Sym.AccFrame
import ProverX64V3Clmul.Runtime.Threads.Design.X64

/-!
# A thread's confined run, inside the interleaving (threads, step 1b)

A run of one thread whose every step does its work from any memory that agrees on a set `K` of kept bytes (`StepAt`),
at no place of the C library, is a run of that thread in the relation `Step`, whatever the other threads do outside `K`:

- `stepAt_of_acc`: by the read and write frames (`step1Acc_agree`, `step1Acc_frame`), a step confined to `Rd` and `Wr`
  inside `K` is such a step; `stepAt_any`: so is a step proved from every memory that agrees on `K`, as a step that
  reads a word the others write (`drain`'s counter) is, with the word's value left free;
- `run_lift`: in a fair run of the relation in which the other threads keep `K`, the thread reaches the end of its
  run: weak fairness gives it its steps, as it can always move.
-/

namespace ProverAsm.Threads.Lift

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

variable {Rd Wr : BitVec 64 → Prop}

/-- A checked effect has an end that meets every guarantee of the effect. -/
theorem exists_leaf {e : Effects} {P : MachineState → Prop} (h : e.AllAcc Rd Wr P) :
    ∃ s, P s ∧ ∀ P', e.All P' → P' s := by
  induction e with
  | done a => exact ⟨a, h, fun _ h' => h'⟩
  | @undefined α inst cont ih =>
    obtain ⟨s, hs, hall⟩ := ih (inst.from_hash 0) (h _)
    exact ⟨s, hs, fun P' h' => hall P' (h' _)⟩
  | require_read_access sp cont ih =>
    obtain ⟨s, hs, hall⟩ := ih () h.2
    exact ⟨s, hs, fun P' h' => hall P' h'⟩
  | require_write_access sp cont ih =>
    obtain ⟨s, hs, hall⟩ := ih () h.2
    exact ⟨s, hs, fun P' h' => hall P' h'⟩
  | require_exec_access p cont ih =>
    obtain ⟨s, hs, hall⟩ := ih () h
    exact ⟨s, hs, fun P' h' => hall P' h'⟩
  | _ => exact h.elim

/-- `AllAcc` for a weaker post. -/
theorem allAcc_post {e : Effects} {P P' : MachineState → Prop} (hP : ∀ s, P s → P' s) (h : e.AllAcc Rd Wr P) :
    e.AllAcc Rd Wr P' := by
  induction e with
  | done a => exact hP a h
  | @undefined _ _ cont ih => exact fun v => ih v (h v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

theorem _root_.NativeRustcX64.Ag.trans {d₁ d₂ d₃ : DataMem} (h₁ : Ag Rd Wr d₁ d₂) (h₂ : Ag Rd Wr d₂ d₃) : Ag Rd Wr d₁ d₃ :=
  fun q hq => (h₁ q hq).trans (h₂ q hq)

/-- **Another thread's step leaves a running thread as it is.** -/
theorem others_keep {L M : Type} {A : Arch L M} {S S' : Sys L M} {i j : Nat} {t : Thr L} (hs : Step A j S S')
    (hji : j ≠ i) (ht : S.thr i = some t) (hr : t.mode = .run) : S'.thr i = some t := by
  have hij : i ≠ j := fun h => hji h.symm
  cases hs with
  | exec => simp [Sys.set, hij, ht]
  | sleep => simp [Sys.set, hij, ht]
  | spurious => simp [Sys.set, hij, ht]
  | resume => simp [Sys.set, hij, ht]
  | @wake _ _ _ _ W _ _ _ _ _ hW _ =>
    by_cases hw : W i
    · obtain ⟨t', ht', hm⟩ := hW i hw
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    · simp [hij, hw, ht]
  | @spawn _ _ _ _ jj _ _ hj _ =>
    have hi : i ≠ jj := by intro e; subst e; rw [ht] at hj; cases hj
    simp [hij, hi, ht]

section
variable [Host] (lib : Int64 → Prop) {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop} {K : BitVec 64 → Prop}

/-- **A step that keeps to `K`**: at no place of the C library, and from every memory that agrees with its own on
`K` it steps to states that agree, on `K`, with an end `m₁` of the step, and are `m₁` but for memory. -/
def StepAt (K : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ¬ lib s.pc ∧ ∀ d : DataMem, Ag K K s.data.dmem d →
    Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨{ s.data with dmem := d }, s.pc⟩ fun st ↦
      ∃ m₁, P ⟨m₁, st.pc⟩ ∧ Ag K K m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem }

/-- The thread `t` stands, at the memory `d`, where the run's state `s` stands, up to memory outside `K`. -/
def At (K : BitVec 64 → Prop) (t : Thr MachineState) (d : DataMem) (s : MachineState) : Prop :=
  view t.st d = ⟨{ s.data with dmem := d }, s.pc⟩ ∧ Ag K K s.data.dmem d

variable {lib}

omit [Host] in
/-- The thread stands at the same place when the memory changes off `K`. -/
theorem At.move {t : Thr MachineState} {d d' : DataMem} {s : MachineState} (h : At K t d s)
    (hd : Ag K K d d') : At K t d' s := by
  obtain ⟨hv, hag⟩ := h
  simp only [view, Kraken.MachineState.mk.injEq] at hv
  refine ⟨?_, hag.trans hd⟩
  simp only [view, Kraken.MachineState.mk.injEq]
  refine ⟨?_, hv.2⟩
  have := congrArg (fun m : MachineData ↦ ({ m with dmem := d' } : MachineData)) hv.1
  exact this

omit [Host] in
open Classical in
/-- A first number with a property. -/
theorem exists_min {P : Nat → Prop} : ∀ N k, k ≤ N → P k → ∃ m, P m ∧ ∀ j < m, ¬ P j
  | 0, k, hk, hp => ⟨k, hp, fun j hj => absurd hj (by omega)⟩
  | N + 1, k, hk, hp => by
    by_cases h : ∃ j < k, P j
    · obtain ⟨j, hj, hpj⟩ := h
      exact exists_min N j (by omega) hpj
    · exact ⟨k, hp, fun j hj hpj => h ⟨j, hj, hpj⟩⟩

/-- **A confined step keeps to `K`** when its footprint is in `K`. -/
theorem stepAt_of_acc {Rd Wr : BitVec 64 → Prop} (hK : ∀ q, Rd q ∨ Wr q → K q) {s : MachineState}
    {P : MachineState → Prop} (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) : StepAt lib K s P := by
  refine ⟨hl, fun d hd => ?_⟩
  obtain ⟨m, pc⟩ := s
  have h3 := step1Acc_frame (step1Acc_agree (d₂ := d) (fun q hq => hd q (.inl (hK q hq))) (step1Acc_frame h))
  refine Kraken.Effects.AllAcc.mono (fun _ _ => trivial) (fun _ _ => trivial) (allAcc_post ?_ h3)
  rintro st ⟨⟨m₁, ⟨hP, hso₁⟩, hag, heq⟩, hso₂⟩
  refine ⟨m₁, hP, fun q hq => ?_, heq⟩
  by_cases hq' : Rd q ∨ Wr q
  · exact hag q hq'
  · have hw : ¬ Wr q := fun h => hq' (.inr h)
    rw [hso₁ q hw, hso₂ q hw]
    exact hd q hq

/-- **A step proved from every memory that agrees on `K` keeps to `K`**, its end being its own. -/
theorem stepAt_any {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc)
    (h : ∀ d : DataMem, Ag K K s.data.dmem d →
      Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨{ s.data with dmem := d }, s.pc⟩ P) :
    StepAt lib K s P :=
  ⟨hl, fun d hd => allAcc_post (fun st hP => ⟨st.data, hP, fun _ _ => rfl, rfl⟩) (h d hd)⟩

/-- **A thread at a confined step can move, and each move is that step**: it is enabled, and every step of it in
the relation is an end of the confined step, with its memory. -/
theorem can_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    {S : Sys MachineState DataMem} {i : Nat} {t : Thr MachineState} {s : MachineState} {mid : MachineState → Prop}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hat : At K t S.mem s)
    (hs : StepAt lib K s mid) :
    Enabled (arch lib Call Spawn) i S ∧ ∀ S', Step (arch lib Call Spawn) i S S' → ∃ l,
      S'.thr i = some { t with st := l } ∧ S'.mem = l.data.dmem ∧ ∃ m₁, mid ⟨m₁, l.pc⟩ ∧ Ag K K m₁.dmem l.data.dmem ∧
        l.data = { m₁ with dmem := l.data.dmem } := by
  obtain ⟨hv, hag⟩ := hat
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hv
  have hnl : ¬ lib t.st.pc := hpc ▸ hs.1
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e => hnl (e ▸ hsys)
  have hA : Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe (view t.st S.mem) fun st ↦ ∃ m₁, mid ⟨m₁, st.pc⟩ ∧
      Ag K K m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem } := by
    rw [hv]; exact hs.2 _ hag
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  have hstep : ∀ P : MachineState × DataMem → Prop, (∀ st, (∃ m₁, mid ⟨m₁, st.pc⟩ ∧ Ag K K m₁.dmem st.data.dmem ∧
      st.data = { m₁ with dmem := st.data.dmem }) → P (st, st.data.dmem)) → (arch lib Call Spawn).step t.tb (t.st, S.mem) P :=
    fun P hP => .inr ⟨hnl, Kraken.Effects.AllAcc.all (allAcc_post hP hA)⟩
  refine ⟨?_, fun S' h' => ?_⟩
  · obtain ⟨st0, _, hall⟩ := exists_leaf hA
    have hm : Moves (arch lib Call Spawn) t.tb (t.st, S.mem) (st0, st0.data.dmem) := by
      refine ⟨hstep _ fun _ _ => trivial, fun P hP => ?_⟩
      rcases hP with ⟨hl, -⟩ | ⟨-, h1⟩
      · exact absurd hl hnl
      · exact hall _ h1
    exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
      .exec ht hr hwk (fun a v e => (by rw [hwt] at e; cases e)) hm⟩
  · cases h' with
    | exec ht' _ _ _ hm =>
      rw [ht] at ht'; cases ht'
      obtain ⟨e, m₁, hm₁⟩ := hm.2 (fun p ↦ p.2 = p.1.data.dmem ∧ ∃ m₁, mid ⟨m₁, p.1.pc⟩ ∧
        Ag K K m₁.dmem p.1.data.dmem ∧ p.1.data = { m₁ with dmem := p.1.data.dmem }) (hstep _ fun st h => ⟨rfl, h⟩)
      exact ⟨_, by simp [Sys.set], e, m₁, hm₁⟩
    | sleep ht' _ hw =>
      rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
    | wake _ ht' _ hk =>
      rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
    | spurious ht' hm =>
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    | resume ht' hm =>
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    | spawn _ ht' _ _ hsp' =>
      rw [ht] at ht'; cases ht'
      exact absurd (hsp _ _ _ _ hsp'.1) hnl

/-- **A confined run of thread `i` is a run of it in the relation**: in a fair run in which the other threads keep
`K`, thread `i`, standing at `n` where the run starts, reaches a state where the run ends. -/
theorem run_lift (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat)
    (hkeep : ∀ k, r.who k ≠ i → Ag K K (r.s k).mem (r.s (k + 1)).mem)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (StepAt lib K) Q s) :
    ∀ n t, (r.s n).thr i = some t → t.mode = .run → At K t (r.s n).mem s →
      ∃ k, n ≤ k ∧ ∃ t' s', (r.s k).thr i = some t' ∧ t'.mode = .run ∧ Q s' ∧ At K t' (r.s k).mem s' := by
  induction h with
  | done s hq => exact fun n t ht hr hat => ⟨n, Nat.le_refl n, t, s, ht, hr, hq, hat⟩
  | step s mid hs _ ih =>
    intro n t ht hr hat
    obtain ⟨k0, hk0⟩ := hfair i n
    obtain ⟨k, hk, hmin⟩ := exists_min (P := fun k ↦ n ≤ k ∧ ((r.who k = i ∧ Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1))) ∨
      ¬ Enabled (arch lib Call Spawn) i (r.s k))) k0 k0 (Nat.le_refl _) hk0
    -- up to `k` thread `i` stands where it stood, and the memory agrees on `K`
    have stay : ∀ e, n + e ≤ k → (r.s (n + e)).thr i = some t ∧ At K t (r.s (n + e)).mem s := by
      intro e
      induction e with
      | zero => exact fun _ => ⟨ht, hat⟩
      | succ e ihe =>
        intro hek
        obtain ⟨htj, hatj⟩ := ihe (by omega)
        have hnot := hmin (n + e) (by omega)
        have hen := (can_step (Call := Call) hsys hsp htj hr hatj hs).1
        rcases r.next (n + e) with hst | ⟨hne, _⟩
        · by_cases hw : r.who (n + e) = i
          · exact absurd ⟨by omega, .inl ⟨hw, hw ▸ hst⟩⟩ hnot
          · exact ⟨others_keep hst hw htj hr, hatj.move (hkeep _ hw)⟩
        · exact absurd hen (hne i)
    obtain ⟨htk, hatk⟩ := (show n + (k - n) = k by omega) ▸ stay (k - n) (by omega)
    obtain ⟨hen, hmv⟩ := can_step (Call := Call) hsys hsp htk hr hatk hs
    rcases hk.2 with ⟨-, hst⟩ | hne
    · obtain ⟨l, hl, hmem, m₁, hm₁, hag₁, heq₁⟩ := hmv _ hst
      have hat' : At K { t with st := l } (r.s (k + 1)).mem ⟨m₁, l.pc⟩ := by
        refine ⟨?_, hmem ▸ hag₁⟩
        show (⟨{ l.data with dmem := (r.s (k + 1)).mem }, l.pc⟩ : MachineState) = _
        rw [heq₁]
      obtain ⟨k', hk', rest⟩ := ih _ hm₁ (k + 1) _ hl hr hat'
      exact ⟨k', by omega, rest⟩
    · exact absurd hen hne

end

end ProverAsm.Threads.Lift
