module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Elf.X64.Sym.Cfg.Step1
public import ProverAsm.Runtime.Order
public import ProverAsm.Runtime.LibcWitness.Confine
import ProverAsm.Heavy

/-!
# Two calls of the sink with their stacks in the model's heap

`SinkCodeSteps.start` puts a call's stack off the job's bytes and off the job's heap in the machine's memory
(`SinkCallAt`). It says nothing of the heap in the model's memory. The model can have the blocks at other addresses. So
`start` admits two concurrent calls at one state of the model, with a byte `q` on both stacks and in the model's heap.
If both calls write `q`, the field `excl` is false for them: `sinkCodeSteps_stack_conflict`.

The theorem is conditional. `EntersAt` lists its premises for each call:

- on the state: the premises of `start`, and that the claim's own first steps do not change the model's state while
  memory is as at the entry (`still`);
- on the program: `run`, a run from the sink's entry that writes no memory to a state from which each step writes `q`.

`segStepIn_push` and `push_not_atomic` give the last state's facts for a `push`, whose 8 bytes hold `q`.

The theorem holds for all boundaries, access sets, segments, atomic words and `Once` words. It is not a proof that a
real dispatch has such stacks: `Placed` keeps the claims' stacks off the hole, or in the stack of `drain`.
No other module imports this one.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open Kraken.X64 (Operation)

@[expose] public section

/-! ## Runs that every step follows -/

/-- A confined step relation: a step's reads, its writes, the state, the post. -/
abbrev StepIn : Type :=
  (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineState → (MachineState → Prop) → Prop

/-- **`s'` is an outcome of every step from `s`**: of the relation `tr`, whatever its sets, and of the plain step. -/
def StepsTo (exe : Executable) (tr : StepIn) (s s' : MachineState) : Prop :=
  (∀ Rd Wr P, tr Rd Wr s P → P s') ∧ ∀ P, _root_.step1 exe s P → P s'

/-- **Every step from `s` may write `q`**: the write set of each step of `tr` from `s` has the byte `q`. -/
def Grants (tr : StepIn) (q : BitVec 64) (s : MachineState) : Prop := ∀ Rd Wr P, tr Rd Wr s P → Wr q

/-- The state `s` is no stop entry and not at the return address `ra`, and its memory is `d`. -/
def Inside [Kraken.Labels] (ra : Int64) (d : DataMem) (s : MachineState) : Prop :=
  ¬ AtStop s ∧ s.pc ≠ ra ∧ s.data.dmem = d

/-- **A run that every step follows and that writes no memory**: each of its states is `Inside`. -/
inductive QuietRun [Kraken.Labels] (exe : Executable) (tr : StepIn) (ra : Int64) (d : DataMem) :
    MachineState → MachineState → Prop
  | refl (s : MachineState) : Inside ra d s → QuietRun exe tr ra d s s
  | head {s s' t : MachineState} : Inside ra d s → StepsTo exe tr s s' → QuietRun exe tr ra d s' t →
      QuietRun exe tr ra d s t

section
variable [Kraken.Labels] {exe : Executable} {tr : StepIn} {ra : Int64} {d : DataMem}

theorem QuietRun.start {s t : MachineState} (h : QuietRun exe tr ra d s t) : Inside ra d s := by
  cases h with
  | refl _ h1 => exact h1
  | head h1 => exact h1

/-- **A confined run along `QuietRun`** has the granted byte in its write set, or it ends on the way. -/
theorem eventually_quiet {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st sc : MachineState}
    {q : BitVec 64} (h : Eventually (tr Rd Wr) Q st) (hr : QuietRun exe tr ra d st sc) (hg : Grants tr q sc) :
    Wr q ∨ ∃ st₁, QuietRun exe tr ra d st₁ sc ∧ Q st₁ := by
  induction h with
  | done s hq => exact .inr ⟨s, hr, hq⟩
  | step s mid hm _ ih =>
    cases hr with
    | refl => exact .inl (hg _ _ _ hm)
    | @head _ s' _ h1 h2 h3 => exact ih s' (h2.1 _ _ _ hm) h3

end

/-! ## A `push` -/

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {m : MachineData} {k : Nat}
  {as : Width} {r : Reg .W64} {q : BitVec 64}

omit [Host] in
/-- A store's request has its bytes in the write set. -/
theorem write_grant {a : BitVec 64} {n : Nat} (hn : n ≤ 8) {ok : Unit → Effects} (s : MachineState)
    (h : AllIn Rd Wr P (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat n) ok))
    (hq : InRange a n q) : Wr q := by
  have h' := LibcWitness.write_fr (Q := fun _ ↦ Wr q) (ok₂ := fun _ ↦ .done s) a hn (fun hW _ ↦ hW q hq) h
  unfold Kraken.require_access at h'
  dsimp only at h'
  split at h'
  · exact h'.2
  · exact h'.2.2

/-- **A `push` writes the 8 bytes below RSP**: at a `push` of a register, which is at no entry of a function that a
segment's step can take, each step of a segment has these bytes in its write set. -/
theorem segStepIn_push (hd : Host.prog[k]? = some (.instr (.regular as .W64 (.push (.regOrMem (.reg r))))))
    (hne : ∀ l ∈ ["memcpy", "memmove", "memset", "bcmp", "calloc", onceCallLabel],
      Host.addrOf k ≠ Kraken.label! l)
    (hq : InRange (rspOf m - 8#64) 8 q) : Grants (SegStepIn Host.exe rt) q ⟨m, Host.addrOf k⟩ := by
  rintro Rd Wr P ((h | (⟨S, -, h, -⟩ | ⟨S, -, h, -⟩ | ⟨S, -, h, -⟩ | ⟨S, -, h, -⟩) | ⟨S, σ, -, h, -⟩) |
    ⟨S, σ, f, Rc, Wc, Q, h, -⟩)
  · have hi : ∀ ret : Int64 → MachineData → Effects,
        Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k) ret =
          Directives.interp
            [{directive := .instr (.regular as .W64 (.push (.regOrMem (.reg r)))), size := Host.layout.size k}]
            m (Host.addrOf k) ret := fun ret ↦
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (instr_size_pos hd)) m ret
    replace h : AllIn Rd Wr P (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
      (fun pc s ↦ .done ⟨s, pc⟩)) := h
    rw [hi] at h
    simp only [Directives.interp, Directive.interp, Instr.interp, AllIn] at h
    dsimp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp] at h
    unfold MachineData.store at h
    exact write_grant (by decide) ⟨m, Host.addrOf k⟩ h hq
  · exact (hne "memcpy" (by simp) h).elim
  · exact (hne "memmove" (by simp) h).elim
  · exact (hne "memset" (by simp) h).elim
  · exact (hne "bcmp" (by simp) h).elim
  · exact (hne "calloc" (by simp) h).elim
  · exact (hne onceCallLabel (by simp) h).elim

/-- A `push` is no atomic access. -/
theorem push_not_atomic (hd : Host.prog[k]? = some (.instr (.regular as .W64 (.push (.regOrMem (.reg r))))))
    (W : List (BitVec 64 × Nat)) : ¬ AtomicAt Host.exe W ⟨m, Host.addrOf k⟩ := by
  rintro ⟨k', i, sz, hk, hsz, hpc, x, -, hf⟩
  rw [Host.exe_getElem?] at hk
  obtain ⟨d, hd', hs⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨rfl, rfl⟩ := Kraken.Sized.mk.inj hs
  obtain ⟨p1, e1, -⟩ := Host.directivesAtAddress_addrOf hd' hsz
  obtain ⟨p2, e2, -⟩ := Host.directivesAtAddress_addrOf hd (instr_size_pos hd)
  replace hpc : Host.addrOf k' = Host.addrOf k := hpc
  rw [hpc] at e1
  have e := (List.cons.inj (List.append_inj' (e2.symm.trans e1) rfl).2).1
  have e := (Kraken.Sized.mk.inj e).1
  cases e
  exact hf

end

/-! ## The conflict -/

/-- **A call of the sink that writes `q` at the model's state `s`**: the call for block `i` of claim `c`, entered at
`m0` with the runtime at `σ`.

- `claim` to `fits`: the premises of `SinkCodeSteps.start`.
- `still`: where some first steps of the block lead from `s` to a state that the entry's memory represents, that state
  is `s`.
- `run`: the code runs from the entry, with no write to memory, to a state that is at no atomic access and from which
  each step may write `q`. -/
structure EntersAt [Kraken.Labels] (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    {Loc : Type} (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc))
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop) (c : Claim) (i : Nat)
    (σ : RtState) (m0 : MachineData) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop where
  claim : ClaimOf T n c
  lo : c.start ≤ i
  hi : i < c.stop
  call : SinkCallAt rt S sink J H σ (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0
  fresh : RtFresh j σ m0.dmem
  rep : Rep m0.dmem s
  bl : Bl c i (s.2 c)
  inv : j.Inv s.1
  pre : j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1
  notDone : ¬ j.Done s.1 (first + i * 2 ^ k)
  fits : j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1
  still : ∀ l, l <+: bsteps c i → Rep m0.dmem (runSteps (l.map (liftStep c)) s) →
    runSteps (l.map (liftStep c)) s = s
  run : ∃ sc, QuietRun exe (SegStepIn exe (rt.at σ)) (retOf m0) m0.dmem ⟨m0, sink.entry⟩ sc ∧
    Grants (SegStepIn exe (rt.at σ)) q sc ∧ ∀ W, ¬ AtomicAt exe W sc

section
variable [Kraken.Labels] {exe : Executable} {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat} {blk : Nat → List K}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
  {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
  {Same : DataMem → DataMem → Prop} {Rep : DataMem → DataMem × (Claim → Loc) → Prop}
  {Bl : Claim → Nat → Loc → Prop}
  {Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop}
  {segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))}
  {At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop}

/-- At a call's entry, the runtime's state of the call is one that the segments may start from. -/
theorem sinkSees_entry {σ : RtState} {f : Nat} {xs : List K} {m : MachineData}
    (hc : SinkCallAt rt S sink J H σ f xs m) (hf : RtFresh j σ m.dmem) : SinkSees rt S j J H xs σ m m.dmem := by
  obtain ⟨⟨-, hinv, hla, hown, hgs, -⟩, -, -, -, -, -, -, -, hJ, hH, -, hrow, -⟩ := hc
  have at_ : ∀ a q : BitVec 64, a + BitVec.ofNat 64 (q - a).toNat = q := fun a q ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨⟨hinv, hla, hgs⟩, hH, hf, fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | ⟨b, hb, hq⟩
  · exact hown q hq
  · have h := hrow _ hq
    unfold off at h
    rwa [at_] at h
  · exact (hJ q hq).1
  · have h := hla.1 b (hH b hb) _ hq
    rwa [at_] at h

/-- **Some boundary of the call, at the state `s`, has `q` in its write set.** -/
theorem EntersAt.write {c : Claim} {i : Nat} {σ : RtState} {m0 : MachineData} {s : DataMem × (Claim → Loc)}
    {q : BitVec 64} (E : EntersAt exe rt S sink j J H T n first k blk bsteps Rep Bl c i σ m0 s q)
    (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At) :
    ∃ b st, At c i σ m0 b st s ∧ Wr c i σ m0 b s q := by
  obtain ⟨sc, hrun, hg, hn⟩ := E.run
  have hsee := sinkSees_entry E.call E.fresh
  have key : ∀ (r b : Nat) (st : MachineState), b + r = (segs c i).length → At c i σ m0 b st s →
      runSteps ((((segs c i).take b).flatten).map (liftStep c)) s = s →
      QuietRun exe (SegStepIn exe (rt.at σ)) (retOf m0) m0.dmem st sc →
      ∃ b st, At c i σ m0 b st s ∧ Wr c i σ m0 b s q := by
    intro r
    induction r with
    | zero =>
      intro b st hb hat _ hr
      obtain rfl : b = (segs c i).length := by omega
      exact (hr.start.2.1 (h.done c i σ m0 st s hat).1).elim
    | succ r ih =>
      intro b st hb hat hs hr
      -- the state after the segment is `s` where the memory is the entry's
      have next : ∀ st₁, At c i σ m0 (b + 1) st₁
          (runSteps (((segs c i).getD b []).map (liftStep c)) s) → st₁.data.dmem = m0.dmem →
          At c i σ m0 (b + 1) st₁ s ∧
            runSteps ((((segs c i).take (b + 1)).flatten).map (liftStep c)) s = s := by
        intro st₁ ha hm
        have hsplit : ((segs c i).take (b + 1)).flatten =
            ((segs c i).take b).flatten ++ (segs c i).getD b [] := by
          rw [List.take_add_one, List.flatten_append, List.getD_eq_getElem?_getD]
          cases (segs c i)[b]? <;> simp
        have e : runSteps ((((segs c i).take (b + 1)).flatten).map (liftStep c)) s =
            runSteps (((segs c i).getD b []).map (liftStep c)) s := by
          rw [hsplit, List.map_append, runSteps_append, hs]
        have hR := h.rep _ _ _ _ _ _ _ ha
        rw [hm, ← e] at hR
        have hst := E.still _ ⟨((segs c i).drop (b + 1)).flatten, by
          rw [← List.flatten_append, List.take_append_drop, h.flat c i]⟩ hR
        rw [← e, hst] at ha
        exact ⟨ha, hst⟩
      rcases eventually_quiet (h.seg c i σ m0 b st s σ (by omega) hat (by rw [hr.start.2.2]; exact hsee)) hr hg with
        hw | ⟨st₁, h1, hpost⟩
      · exact ⟨b, st, hat, hw⟩
      rcases hpost with hstop | ⟨-, hato, hstep⟩ | hat'
      · exact (h1.start.1 hstop).elim
      · cases h1 with
        | refl => exact (hn _ hato).elim
        | @head _ s1 _ h2 h3 h4 =>
          obtain ⟨ha, hs'⟩ := next s1 (h3.2 _ hstep) h4.start.2.2
          exact ih (b + 1) s1 (by omega) ha hs' h4
      · obtain ⟨ha, hs'⟩ := next st₁ hat' h1.start.2.2
        exact ih (b + 1) st₁ (by omega) ha hs' h1
  exact key (segs c i).length 0 _ (Nat.zero_add _)
    (h.start c i σ m0 s E.claim E.lo E.hi E.call E.fresh E.rep E.bl E.inv E.pre E.notDone E.fits)
    (by rw [List.take_zero]; rfl) hrun

/-- **The conflict of two stacks with the model's heap**: `SinkCodeSteps` is false if two concurrent calls can be
entered at one state `s` of the model and both write a byte `q` (`EntersAt`) that is in the job's heap, or is one of the
job's bytes, at `s` (`hj`), and is no byte of a `Once` word (`hO`). `SinkCallAt` keeps the stacks off the job's bytes.
So for a byte of the stacks `hj` says that `q` is in the model's heap. -/
theorem sinkCodeSteps_stack_conflict {c c' : Claim} {i i' : Nat} {σ σ' : RtState} {m0 m0' : MachineData}
    {s : DataMem × (Claim → Loc)} {q : BitVec 64}
    (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At)
    (hcc : Concurrent c c')
    (E : EntersAt exe rt S sink j J H T n first k blk bsteps Rep Bl c i σ m0 s q)
    (E' : EntersAt exe rt S sink j J H T n first k blk bsteps Rep Bl c' i' σ' m0' s q)
    (hj : JobByte J H s.1 q) (hO : ¬ InWords O q) : False := by
  obtain ⟨b, st, hat, hw⟩ := E.write h
  obtain ⟨b', st', hat', hw'⟩ := E'.write h
  exact (h.excl c c' i i' σ σ' m0 m0' b b' st st' s q hcc hat hat' hw hj hO).2 hw'

end

end

#guard_axioms segStepIn_push
#guard_axioms push_not_atomic
#guard_axioms sinkSees_entry
#guard_axioms EntersAt.write
#guard_axioms sinkCodeSteps_stack_conflict

end ProverAsm.Commit.X64.Keep
