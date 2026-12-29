module

public import ProverAsm.Runtime.LocalJob
public import ProverAsm.Runtime.SegQuiet
public import ProverAsm.Runtime.X64.LoneClaim

/-!
# Part of `LoneClaim` (x86-64)

Declarations of `ProverAsm.Runtime.X64.LoneClaim`:
`call_at`, `quiet`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- A call at its entry, from its contract. -/
theorem call_at {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Kraken.label! l) P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) :
    Eventually (step1 Host.exe) (RetOf Q st.data) st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  exact h m hP

/-- **A segment is a run of the program.** -/
theorem LoneLib.quiet (L : LoneLib rt tb) {P : MachineState → Prop}
    (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) : Eventually (step1 Host.exe) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    rcases h with h | h
    · exact .step _ _ (Kraken.Effects.AllAcc.all (step1Acc_iff.mpr (step1In_writes h))) fun s1 hm => ih s1 hm.1
    · exact (memCall_step1 L.mem h).bindR fun s1 hm => ih s1 hm.1

end

end

end ProverAsm.Runtime
