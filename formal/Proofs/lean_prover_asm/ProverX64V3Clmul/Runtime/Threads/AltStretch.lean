import ProverX64V3Clmul.Runtime.Threads.AltBetween
import ProverX64V3Clmul.Runtime.Threads.AltRepl
import ProverX64V3Clmul.Runtime.Threads.Start.TextOff

/-!
# One stretch at the other library, end to end for its instructions (BETWEEN-ALTLIB, item 6)

Thread 0's stretch is followed by two placements of the other library's fake bytes, `F₁` and `F₂`, disjoint from each
other and from thread 0's bytes `M`, which the real views never map (`NoNonCanonical`):

- the stretch's state `s` is placement 1: thread 0's bytes as the real view has them, the fake bytes `F₁`, no other
  byte (`Shape`); placement 2 is `s` with `F₂` in place of `F₁` (`Second`);
- `stepAt_two`: a step that succeeds from both placements, the first within the write set `Wr`, is a step within the
  rely "agree on `M`, map no fake byte" (`Rel`), each real end followed by both placements again (`Next`). The real
  step succeeds by the meet (`meet_real`), and it writes only bytes of `Wr` that both memories map (`step1_merge`, the
  write set carried from placement 1 by `step1Acc_agree`);
- `stepRun_two`: that step as a step of `StepRun` at every moment of the run, the real views mapping no fake byte;
- `runsRun_two`: two landed runs, placement 1's within `Wr` and placement 2's, are a `RunsRun` to the first end either
  reaches. A step of placement 1 at a place of the library leaves the state (`Start.step_lib_stays`, from `TextOk lib`,
  which `text_ok` proves at the recorded host), so the run there only stutters and no `StepRun` is asked.
- `repl_stretch_run`: replicate's stretch from the end of its wait (127, `AtWait`) to its return (`Goal`): at
  placement 1 the landed `release_acc` then `done_acc` (`AltRepl`), at placement 2 the landed `release` then
  `done_spec`.
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustc ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt At EndIn Keeps IS QuietAt)

/-! ## The two placements -/

/-- **Placement `F` of the bytes `M`**: off the fake bytes `F`, the memory maps only bytes of `M`. -/
def Shape (F M : BitVec 64 → Prop) (m : MachineData) : Prop := ∀ q, ¬ F q → ¬ M q → m.dmem.get? q = none

/-- **The second placement `m₂` of `m`**: `m`'s registers, its bytes of `M`, and off the fake bytes `F` nothing else. -/
structure Second (F M : BitVec 64 → Prop) (m m₂ : MachineData) : Prop where
  regs : m₂ = { m with dmem := m₂.dmem }
  mine : ∀ q, M q → m₂.dmem.get? q = m.dmem.get? q
  shape : Shape F M m₂

/-- **The rely of the stretch at the other library**: the views agree on thread 0's bytes `M` and map no fake byte. -/
def Rel (M F₁ F₂ : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  Keeps M d d' ∧ ∀ q, F₁ q ∨ F₂ q → d'.get? q = none

/-- **The ends of a step of the stretch**: an end `P₁` of placement 1, followed again by both placements. -/
def Next (F₁ F₂ M : BitVec 64 → Prop) (P₁ P₂ : MachineState → Prop) (s : MachineState) : Prop :=
  P₁ s ∧ Shape F₁ M s.data ∧ ∃ m₂, Second F₂ M s.data m₂ ∧ P₂ ⟨m₂, s.pc⟩

variable {M F F₁ F₂ : BitVec 64 → Prop}

/-- Placement 1 follows each real view that agrees with it on `M` and maps no fake byte. -/
theorem Shape.track {m : MachineData} {d : DataMem} (hs : Shape F M m) (hk : Keeps M m.dmem d)
    (hlow : ∀ q, F q → d.get? q = none) : Track (fun q ↦ ¬ M q) F { m with dmem := d } m :=
  ⟨rfl, fun q hF ↦ ⟨fun h ↦ hs q hF (h.elim False.elim id), fun h ↦
    (hk q (Classical.byContradiction fun hn ↦ h (.inr hn))).symm⟩, hlow⟩

/-- So does placement 2. -/
theorem Second.track {m m₂ : MachineData} {d : DataMem} (h2 : Second F M m m₂) (hk : Keeps M m.dmem d)
    (hlow : ∀ q, F q → d.get? q = none) : Track (fun q ↦ ¬ M q) F { m with dmem := d } m₂ := by
  refine ⟨?_, fun q hF ↦ ⟨fun h ↦ h2.shape q hF (h.elim False.elim id), fun h ↦ ?_⟩, hlow⟩
  · have e := congrArg (fun x : MachineData ↦ ({ x with dmem := m₂.dmem } : MachineData)) h2.regs
    exact h2.regs.trans e.symm |>.trans (by rfl) |>.trans e
  · have hM : M q := Classical.byContradiction fun hn ↦ h (.inr hn)
    exact (h2.mine q hM).trans (hk q hM).symm

/-- A small state that follows a real one is a placement. -/
theorem Track.shape {st m : MachineData} (h : Track (fun q ↦ ¬ M q) F st m) : Shape F M m :=
  fun q hF hM ↦ (h.strip q hF).1 (.inr hM)

/-- Two small states that follow a real one with disjoint fake bytes are the two placements. -/
theorem Track.second {st m₁ m₂ : MachineData} (h₁ : Track (fun q ↦ ¬ M q) F₁ st m₁)
    (h₂ : Track (fun q ↦ ¬ M q) F₂ st m₂) (hM₁ : ∀ q, F₁ q → ¬ M q) (hM₂ : ∀ q, F₂ q → ¬ M q) :
    Second F₂ M m₁ m₂ := by
  refine ⟨?_, fun q hM ↦ ?_, h₂.shape⟩
  · have e := congrArg (fun x : MachineData ↦ ({ x with dmem := m₂.dmem } : MachineData)) h₁.regs
    exact h₂.regs.trans e.symm
  · rw [(h₂.strip q fun hF ↦ hM₂ q hF hM).2 (fun h ↦ h.elim False.elim (· hM)),
      (h₁.strip q fun hF ↦ hM₁ q hF hM).2 (fun h ↦ h.elim False.elim (· hM))]

/-- Where both memories map a byte, a real memory and a small one that follows it agree (`Over` the other way). -/
theorem Track.over' {real small : MachineData} {X : BitVec 64 → Prop} (ht : Track X F real small) :
    Over real.dmem small.dmem := fun q b hb hs ↦ by
  rw [ht.agree (by rw [hb]; rfl) hs, hb]

section Step
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **An instruction of the stretch, from the two placements, is a step within `Rel`**: from a view that agrees with
placement 1 on `M` and maps no fake byte, the real step succeeds (`meet_real`), writes only bytes of `Wr` that
placement 1 maps, so in `F₁` or `M`, so none of `I` (`hWI`), and each of its ends is an end `P₁` of placement 1 followed by both placements again. -/
theorem stepAt_two {tb : BitVec 64} {I Rd Wr : BitVec 64 → Prop} {Lg : G → Prop} {s : MachineState}
    {m₂ : MachineData} {P₁ P₂ : MachineState → Prop} (hl : ¬ lib s.pc) (hM₁ : ∀ q, F₁ q → ¬ M q)
    (hM₂ : ∀ q, F₂ q → ¬ M q) (hF : ∀ q, F₁ q → ¬ F₂ q) (hWI : ∀ q, Wr q → F₁ q ∨ M q → ¬ I q)
    (hs : Shape F₁ M s.data) (h2 : Second F₂ M s.data m₂)
    (hs₁ : Sym.step1Acc Rd Wr Host.exe s P₁) (hs₂ : _root_.step1 Host.exe ⟨m₂, s.pc⟩ P₂) :
    StepAt lib Call Spawn tb I (Rel M F₁ F₂) Lg s (Next F₁ F₂ M P₁ P₂) := by
  obtain ⟨m, pc⟩ := s
  have hFM : ∀ q, MappedIn m.dmem q → F₁ q ∨ M q := fun q hq ↦ Classical.byContradiction fun h ↦ by
    simp only [not_or] at h
    have h0 : m.dmem.get? q = none := hs q h.1 h.2
    unfold MappedIn at hq
    rw [h0] at hq
    cases hq
  refine .inl ⟨hl, fun d hd ↦ ?_⟩
  have h₁ : Track (fun q ↦ ¬ M q) F₁ { m with dmem := d } m := hs.track hd.1 fun q h ↦ hd.2 q (.inl h)
  have h₂ : Track (fun q ↦ ¬ M q) F₂ { m with dmem := d } m₂ := h2.track hd.1 fun q h ↦ hd.2 q (.inr h)
  have hs₁' : _root_.step1 Host.exe ⟨m, pc⟩ P₁ := Kraken.Effects.AllAcc.all hs₁
  -- the real step succeeds, each end followed by both placements
  have hR := meet_real h₁ h₂ hF hs₁' hs₂
  -- its writes: placement 1's, at bytes both memories map
  have hA := step1_merge (m := m) (d₀ := d) h₁.over' hR hs₁'
  have hB := step1Acc_agree (d₂ := d) (fun q hq ↦ by
      rcases hq with ⟨-, hb⟩ | ⟨-, hb⟩ <;> exact h₁.agree hb.1 hb.2)
    (Kraken.Effects.AllAcc.meet hs₁ hA)
  have hC := step1Acc_frame (Kraken.Effects.AllAcc.meet hB (track_step h₁ hs₁' hR))
  refine stepS.mono ?_ (stepS_of_step1Acc hC)
  rintro st - ws ⟨⟨⟨-, ⟨⟨m₁, hP₁, ht₁⟩, m₂', hP₂, ht₂⟩, -⟩, hso⟩, hsp⟩
  refine ⟨⟨⟨m₁, ⟨hP₁, ht₁.shape, m₂', ht₁.second ht₂ hM₁ hM₂, hP₂⟩,
    ⟨fun q hq ↦ ((ht₁.strip q fun h ↦ hM₁ q h hq).2 (fun h ↦ h.elim False.elim (· hq))).symm,
      fun q h ↦ h.elim (ht₁.low q) (ht₂.low q)⟩, ?_⟩,
    fun q hq ↦ hso q fun hw ↦ hWI q hw.1.1 (hFM q hw.1.2.2) hq,
    fun sp hsp' a ha hIa ↦ by
      have hw := hsp sp hsp' a (mem_addrs ha).1 (mem_addrs ha).2
      exact hWI a hw.1.1 (hFM a hw.1.2.2) hIa⟩,
    changed_of _ fun a _ _ ↦ Site.mem_allAddrs a⟩
  have e := congrArg (fun x : MachineData ↦ ({ x with dmem := st.data.dmem } : MachineData)) ht₁.regs
  exact e.symm

variable (lib Call Spawn) in
/-- **The end of the stretch at the two placements**: holding `H`, placement 1 at an end `Q₁`, or placement 2 at an end
`Q₂` (the two runs need not end together). -/
def EndTwo (F₂ M : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (Q₁ Q₂ : MachineState → Prop) (s : MachineState)
    (H' : List (BitVec 64 × Nat)) : Prop :=
  H' = H ∧ (Q₁ s ∨ ∃ m₂, Second F₂ M s.data m₂ ∧ Q₂ ⟨m₂, s.pc⟩)

variable {r : Run (arch lib Call Spawn)} {tb : BitVec 64} {L : PoolLayout} {E Z : BitVec 64 → Prop}
  {H : List (BitVec 64 × Nat)} {Rd Wr : BitVec 64 → Prop}

/-- **An instruction of the stretch at the moments of the run** (`StepRun`), from the two placements: at each moment
thread 0 stands at `s`, the real views mapping no fake byte (`hlow`, `NoNonCanonical`), it is enabled, and its step
writes no idle byte and ends at an end `P₁` of placement 1 followed by both placements, holding the same blocks. -/
theorem stepRun_two (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Call Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    (hWI : ∀ q, Wr q → F₁ q ∨ MineZ L E Z H q → ¬ IdleW L q) {s : MachineState} {m₂ : MachineData} {P₁ P₂ : MachineState → Prop}
    (hl : ¬ lib s.pc) (hs : Shape F₁ (MineZ L E Z H) s.data) (h2 : Second F₂ (MineZ L E Z H) s.data m₂)
    (hs₁ : Sym.step1Acc Rd Wr Host.exe s P₁) (hs₂ : _root_.step1 Host.exe ⟨m₂, s.pc⟩ P₂) :
    StepRun lib Call Spawn r tb L E Z H s fun s' H' ↦ H' = H ∧ Next F₁ F₂ (MineZ L E Z H) P₁ P₂ s' := by
  intro k t ht htb hr hat hg
  have hA := stepAt_two (lib := lib) (Call := Call) (Spawn := Spawn) (tb := tb) (I := IdleW L)
    (Lg := NoOwn Call (MineE L E H)) hl hM₁ hM₂ hF hWI hs h2 hs₁ hs₂
  have hat' : At (Rel (MineZ L E Z H) F₁ F₂) t ((r.s k).view (arch lib Call Spawn) 0) s := ⟨hat.1, hat.2, hlow k⟩
  have hc := Lift.can_step_buf2 (Lg₂ := NoOwn Call (MineE L E H)) hsys hsp ht htb hr hat' hg hA (fun _ _ h ↦ h)
    (fun h ↦ absurd h hl)
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hat.1
  refine ⟨fun hb ↦ hc.1 (.inl hb), fun hIS ↦ ?_⟩
  have hlib : (r.s (k + 1)).lib = (r.s k).lib := Lift.step_lib_nolib hsys hsp hIS.2 ht (hpc ▸ hl)
  obtain ⟨l, hl1, -, ⟨m₁, hN, hR, heq⟩, hkp, hbuf⟩ := hc.2 _ hIS.2 (hlib ▸ hg)
  have hH : heldAfter lib t { t with st := l } H = H := by
    unfold heldAfter; rw [ite_eq_right_of_eq_false _ _ (eq_false (hpc ▸ hl : ¬ lib t.st.pc))]
  refine ⟨{ t with st := l }, hl1, fun _ ↦ ?_⟩
  rw [hH]
  exact ⟨⟨hkp, hbuf⟩, htb, hr, ⟨m₁, l.pc⟩, ⟨rfl, hN⟩, Lift.at_end hR.1 heq⟩

/-- **The stretch at the moments of the run from two landed runs** (`RunsRun`): placement 1's run, each step within
the write set `Wr`, and placement 2's, each step off the library's places a machine step, from the two placements of
`s`, give thread 0's run to the first end either reaches (`EndTwo`). At a place of the library placement 1's step
leaves the state (`Start.step_lib_stays`, `TextOk lib`): the induction goes on at the same state. -/
theorem runsRun_two (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hT : TextOk lib)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Call Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    (hWI : ∀ q, Wr q → F₁ q ∨ MineZ L E Z H q → ¬ IdleW L q) {Q₁ Q₂ : MachineState → Prop} (s : MachineState)
    (h₁ : Eventually (Sym.step1Acc Rd Wr Host.exe) Q₁ s) :
    ∀ m₂, Shape F₁ (MineZ L E Z H) s.data → Second F₂ (MineZ L E Z H) s.data m₂ →
      Eventually (fun s P ↦ ¬ lib s.pc → _root_.step1 Host.exe s P) Q₂ ⟨m₂, s.pc⟩ →
      RunsRun lib Call Spawn r tb L E Z (EndTwo F₂ (MineZ L E Z H) H Q₁ Q₂) s H := by
  induction h₁ with
  | done s hQ => exact fun _ _ _ _ ↦ .done ⟨rfl, .inl hQ⟩
  | step s P hst _ ih =>
    intro m₂ hs h2 h₂
    by_cases hl : lib s.pc
    · exact ih s (Start.step_lib_stays hT hl (Kraken.Effects.AllAcc.all hst)) m₂ hs h2 h₂
    cases h₂ with
    | done _ hQ => exact .done ⟨rfl, .inr ⟨m₂, h2, hQ⟩⟩
    | step _ P₂ hst₂ hrest =>
      refine .step (stepRun_two hsys hsp hlow hM₁ hM₂ hF hWI hl hs h2 hst (hst₂ hl)) ?_
      rintro s' H' ⟨rfl, hP, hsh, m₂', h2', hP₂⟩
      exact ih s' hP m₂' hsh h2' (hrest _ hP₂)

end Step

end ProverAsm.Threads.AltLib

/-! ## Replicate's stretch from its wait to its return -/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustc ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverX64V3Clmul.Ntt.ReplicateFn
open ProverX64V3Clmul.Ntt.SourceReplicate (code)

variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {tb : BitVec 64} {L : PoolLayout} {E Z : BitVec 64 → Prop}
  {H : List (BitVec 64 × Nat)} {F₁ F₂ : BitVec 64 → Prop}

/-- **Replicate's stretch from the end of its wait (127) to its return, at the moments of the run**: thread 0,
standing at placement 1 of `s`, reaches `replicate`'s return (`Goal`) at placement 1 or 2, holding the same blocks.

- placement 1 (`X₁`, `rt₁`, premises `h₁`, `hA₁`): the landed `release_acc` (the `Pool` but its generation and
  `Pool::entry` written) to `IN_TASK`'s clear, then `done_acc` (the frame and `IN_TASK` written);
- placement 2 (`X₂`, `rt₂`, premises `h₂`, `hA₂`): the landed `release` then `done_spec`, at the thread's base.

The write set is `releaseWr X₁ ∨ doneRW X₁`, no byte of `IdleW` (`hWI`). The rest are `runsRun_two`'s. -/
theorem repl_stretch_run (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hT : TextOk lib) (hlibE : ∀ pc, Host.library.entry pc → lib pc)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Call Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    {k : Nat} (hp : Placed code k) {rt₁ rt₂ : Runtime} {X₁ X₂ : RX} {σ₁ σ₂ : RtState}
    {lc₁ lc₂ : Nat → BitVec 64 × Nat} {s : MachineState} {m₂ : MachineData} (firstRow : Nat)
    (hWI : ∀ q, releaseWr X₁ q ∨ doneRW X₁ q → ¬ IdleW L q)
    (h₁ : X₁.Pre rt₁) (hS₁ : 176 ≤ X₁.S) (hT₁ : 2 ≤ X₁.T) (hA₁ : AtWait k rt₁ X₁ σ₁ lc₁ s)
    (h₂ : X₂.Pre rt₂) (hS₂ : 176 ≤ X₂.S) (hT₂ : 2 ≤ X₂.T) (hA₂ : AtWait k rt₂ X₂ σ₂ lc₂ ⟨m₂, s.pc⟩)
    (hbase : m₂.fsBase = Host.tp)
    (hs : Shape F₁ (MineZ L E Z H) s.data) (h2 : Second F₂ (MineZ L E Z H) s.data m₂) :
    RunsRun lib Call Spawn r tb L E Z
      (EndTwo F₂ (MineZ L E Z H) H (Goal rt₁ X₁ firstRow) fun st ↦ Goal rt₂ X₂ firstRow st ∧
        st.data.fsBase = Host.tp) s H := by
  -- placement 1: the release, then the end, within the union of their accesses
  have hrun₁ : Eventually (Sym.step1Acc (fun q ↦ releaseRd X₁ q ∨ doneRW X₁ q)
      (fun q ↦ releaseWr X₁ q ∨ doneRW X₁ q) Host.exe) (Goal rt₁ X₁ firstRow) s :=
    eventually_trans _ _ _ _
      (Eventually.of_imp (fun _ _ h ↦ Kraken.Effects.AllAcc.mono (fun _ ↦ .inl) (fun _ ↦ .inl) h)
        (release_acc hp h₁ hS₁ hT₁ hA₁))
      fun st hst ↦ Eventually.of_imp
        (fun _ _ h ↦ Kraken.Effects.AllAcc.mono (fun _ ↦ .inr) (fun _ ↦ .inr) h)
        (done_acc hp h₁ hS₁ hst firstRow)
  -- placement 2: the landed release, then the landed end, at the thread's base
  have hrun₂ := (eventually_trans _ _ _ _ (release hp h₂ hS₂ hT₂ hA₂) fun st hst ↦
    done_spec hp h₂ hS₂ hst firstRow).atBase hbase
  refine runsRun_two hsys hsp hT hlow hM₁ hM₂ hF (fun q hw _ ↦ hWI q hw) s hrun₁ m₂ hs h2 (Eventually.of_imp ?_ hrun₂)
  intro st P hst hl
  exact (hst.resolve_left fun h ↦ hl (hlibE _ h.1)).2

/-! ## The start's premises at the stripped memory -/

/-- The bytes of thread 0's memory that `AtWait` values: the frame (`FrameBytes`), `IN_TASK`'s address at `fb + 24`,
the window, and the `Pool`'s `Pool::entry`, its words from `536` to `560` and its workers' count. Not the `Pool`'s word
at `poolWorkers` (+576). -/
def WaitBytes (X : RX) (q : BitVec 64) : Prop :=
  ProverX64V3Clmul.Ntt.ReplicateFn.FrameBytes X q ∨ InRange (X.fb + BitVec.ofNat 64 24) 8 q ∨
    InRange X.w X.winB q ∨ InRange (X.pool + BitVec.ofNat 64 poolEntry) 8 q ∨
    InRange (X.pool + BitVec.ofNat 64 536) 4 q ∨ InRange (X.pool + BitVec.ofNat 64 540) 1 q ∨
    InRange (X.pool + BitVec.ofNat 64 544) 4 q ∨ InRange (X.pool + BitVec.ofNat 64 548) 1 q ∨
    InRange (X.pool + BitVec.ofNat 64 552) 8 q ∨ InRange (X.pool + BitVec.ofNat 64 poolWorkersLen) 8 q

/-- **`AtWait` at the real state, but its invariant and the `Pool`'s word at `poolWorkers`**: its registers, and the
words of thread 0's memory it names (`WaitBytes`). -/
structure AtWaitMine (k : Nat) (X : RX) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 127)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.pool
  rbx : reg st.data .rbx = X.pool + BitVec.ofNat 64 536
  rbp : reg st.data .rbp = BitVec.ofNat 64 0
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  win : ∀ q, InRange X.w X.winB q →
    st.data.dmem.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q
  closed : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolEntry) 8 v
  lock : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 536) 4 1
  poison : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 540) 1 0
  panicFutex : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 544) 4 0
  panicPoison : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 548) 1 0
  payload : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 552) 8 0
  len : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolWorkersLen) 8 X.T

/-- **`AtWait` at a placement of the real state**: the registers are the real ones, and each byte `AtWait` values is
thread 0's (`hcov`), so the placement has it as the real memory does. The invariant `hinv` is asked at the placement
itself. `hwk` is the `Pool`'s word at `poolWorkers` holding the placement's workers' array `X.wp`: **this is where
SPLIT-W1 is needed**. The word is a byte of thread 0's `Pool`, so the placement has the real value, the real array's
address; an instantiation whose array is at fake bytes (the array, its records and their blocks of thread-local
storage written by late workers, so stripped) names another address. SPLIT-W1 drops the field (`AtWait.workers`, a
cut state that only carries the word) and `PoolAt`'s word. -/
theorem AtWait.of_mine {k : Nat} {rt : Runtime} {X : RX} {σ' : RtState} {lc : Nat → BitVec 64 × Nat}
    {M F : BitVec 64 → Prop} {real m : MachineData} {pc : Int64} (hW : AtWaitMine k X ⟨real, pc⟩)
    (ht : Track (fun q ↦ ¬ M q) F real m) (hMF : ∀ q, F q → ¬ M q) (hcov : ∀ q, WaitBytes X q → M q)
    (hinv : RInv rt X σ' lc m.dmem) (hwk : WordAt m.dmem (X.pool + BitVec.ofNat 64 poolWorkers) 8 X.wp.toNat) :
    AtWait k rt X σ' lc ⟨m, pc⟩ := by
  have he : ∀ q, WaitBytes X q → m.dmem.get? q = real.dmem.get? q := fun q hq ↦
    (ht.strip q fun hF ↦ hMF q hF (hcov q hq)).2 fun h ↦ h.elim False.elim (· (hcov q hq))
  have hw : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, WaitBytes X (a + BitVec.ofNat 64 i)) →
      WordAt real.dmem a n v → WordAt m.dmem a n v := fun hb h ↦ h.of_agree fun i hi ↦ he _ (hb i hi)
  have hr : m = { real with dmem := m.dmem } := ht.regs
  have hreg : ∀ x, reg m x = reg real x := fun x ↦ by rw [hr]
  refine ⟨hW.pc, by rw [hr]; exact hW.rsp, by rw [hr]; exact hW.df, (hreg _).trans hW.r14, (hreg _).trans hW.rbx,
    (hreg _).trans hW.rbp, hinv, hW.frame.of_agree fun q hq ↦ he q (.inl hq), ?_,
    fun q hq ↦ (he q (.inr (.inr (.inl hq)))).trans (hW.win q hq), ?_,
    hw (fun i hi ↦ .inr (.inr (.inr (.inr (.inl (inRange_add_lt hi)))))) hW.lock,
    hw (fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inl (inRange_add_lt hi))))))) hW.poison,
    hw (fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add_lt hi)))))))) hW.panicFutex,
    hw (fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add_lt hi))))))))) hW.panicPoison,
    hw (fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add_lt hi)))))))))) hW.payload,
    hwk, hw (fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (inRange_add_lt hi))))))))))
      hW.len⟩
  · intro i hi
    rw [he _ (.inr (.inl (inRange_add_lt (by simpa using hi))))]
    exact hW.itSlot i hi
  · obtain ⟨v, hv, h⟩ := hW.closed
    exact ⟨v, hv, hw (fun i hi ↦ .inr (.inr (.inr (.inl (inRange_add_lt hi))))) h⟩

end ProverAsm.Threads.AltLib
