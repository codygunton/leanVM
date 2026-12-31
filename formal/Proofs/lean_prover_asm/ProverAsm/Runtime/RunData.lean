module

public import ProverAsm.Runtime.X64.CallRule
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.AccFrame
public import Elf.X64.Sym.Access
public import Elf.X64.Sym.WalkIn
import ProverAsm.Heavy

/-!
# A segment of a claim, with the library's fixed bytes

A claim of the pool knows its own bytes only: while it waits, other threads change the rest. So its proof runs its segments at `Runtime.loose`, where a call of a memory
function asks the calling rule alone. The machine asks also that the library's fixed bytes are in place at such a call (`DataRule`). They are at the segment's start, by the
runtime's invariant, and no step of the segment writes them, as the claim's footprint has no byte of the runtime.

- `run_writes`: a run inside a segment changes only what the claim may write.
- `run_data`: the machine's segment from the claim's.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P : MachineState → Prop}

/-- A confined instruction changes only what it may write. -/
theorem step1In_writes (h : step1In Host.exe Rd Wr st P) :
    step1In Host.exe Rd Wr st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr :=
  step1Acc_iff.mp (step1Acc_frame (step1Acc_iff.mpr h))

omit [Host] in
theorem ret_of_scratch {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

omit [Host] in
/-- A call that writes `X` and its own stack writes only within a set that has both. -/
theorem upToScratch_writes {S : Nat} {Q : MachineData → MachineData → Prop} {m m' : MachineData}
    {X : BitVec 64 → Prop} (hu : UpToScratch S Q m m')
    (hQ : ∀ m2, Q m m2 → SameOutside m.dmem m2.dmem X) (hW : ∀ q, X q ∨ scratch m S q → Wr q) :
    SameOutside m.dmem m'.dmem Wr := by
  obtain ⟨⟨d, hd, hs⟩, -⟩ := hu
  exact fun q hq ↦ (hs q fun h ↦ hq (hW q (.inr h))).trans (hQ _ hd q fun h ↦ hq (hW q (.inl h)))

/-- A step inside a segment changes only what the claim may write. -/
theorem runStepIn_writes (h : RunStepIn Host.exe rt Rd Wr st P) :
    RunStepIn Host.exe rt Rd Wr st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr := by
  rcases h with h | ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (step1In_writes h)
  · exact .inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨h7 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩⟩)
  · exact .inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨h6 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h5⟩⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨h7 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨h6 s' hr, fun q hq ↦ hr.2.2.1.2.1 q fun hs ↦ hq (h5 q hs)⟩⟩)))

/-- **A run inside a segment changes only what the claim may write.** -/
theorem run_writes (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) :
    Eventually (RunStepIn Host.exe rt Rd Wr)
      (fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr) st := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    exact .step _ _ (runStepIn_writes h) fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun s2 ⟨hp, hs'⟩ ↦ ⟨hp, fun q hq ↦ (hs' q hq).trans (hs q hq)⟩

/-- One step, from the claim's. -/
theorem runStepIn_data (h : RunStepIn Host.exe rt.loose Rd Wr st P) (hd : rt.DataOk (fun q ↦ Rd q ∨ Wr q) st.data.dmem) :
    RunStepIn Host.exe rt Rd Wr st P := by
  rcases h with h | ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩
  · exact .inl h
  · exact .inr (.inl ⟨S, hb, h1, h2, h3, .of_data h4.call fun p b hp ↦ ⟨(hd p b hp).1, fun hw ↦ (hd p b hp).2
      (hw.elim (fun h ↦ .inr (h6 p (.inl h))) fun h ↦ .inl (h5 p (.inr h)))⟩, h5, h6, h7⟩)
  · exact .inr (.inr (.inl ⟨S, hb, h1, h2, .of_data h3.call fun p b hp ↦ ⟨(hd p b hp).1, fun hw ↦ (hd p b hp).2
      (hw.elim (fun h ↦ .inr (h5 p (.inl h))) fun h ↦ .inl (h4 p (.inr h)))⟩, h4, h5, h6⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, .of_data h4.call fun p b hp ↦ ⟨(hd p b hp).1, fun hw ↦ (hd p b hp).2
      (hw.elim (fun h ↦ .inr (h6 p (.inl h))) fun h ↦ .inl (h5 p h))⟩, h5, h6, h7⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, h6⟩)))

/-- A segment of the machine asks no less than one of a claim. -/
theorem run_loose {rt' : Runtime} (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) (hb : rt'.budget ≤ rt.budget) :
    Eventually (RunStepIn Host.exe rt'.loose Rd Wr) P st :=
  h.of_imp fun _ _ h ↦ by
    rcases h with h | ⟨S, hS, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hS, h1, h2, h3, h4, h5, h6⟩ |
      ⟨S, hS, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hS, h1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · exact .inr (.inl ⟨S, Nat.le_trans hb hS, h1, h2, h3, .loose h4.call, h5, h6, h7⟩)
    · exact .inr (.inr (.inl ⟨S, Nat.le_trans hb hS, h1, h2, .loose h3.call, h4, h5, h6⟩))
    · exact .inr (.inr (.inr (.inl ⟨S, Nat.le_trans hb hS, h1, h2, h3, .loose h4.call, h5, h6, h7⟩)))
    · exact .inr (.inr (.inr (.inr ⟨S, Nat.le_trans hb hS, h1, h2, h3, h4, h5, h6⟩)))

/-- **A segment of a claim is one of the machine**, where the fixed bytes are in place at its start and off the claim's footprint. -/
theorem run_data (h : Eventually (RunStepIn Host.exe rt.loose Rd Wr) P st) (hd : rt.DataOk (fun q ↦ Rd q ∨ Wr q) st.data.dmem) :
    Eventually (RunStepIn Host.exe rt Rd Wr) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    exact .step _ _ (runStepIn_data (runStepIn_writes h) hd) fun s1 ⟨hm, hs⟩ ↦
      ih s1 hm fun p b hp ↦ ⟨(hs p fun hw ↦ (hd p b hp).2 (.inr hw)).trans (hd p b hp).1, (hd p b hp).2⟩

end

#guard_axioms run_writes
#guard_axioms run_data

end ProverAsm.Runtime
