module

public import ProverX64V3Clmul.Shim.StartK.WalkA
public import ProverX64V3Clmul.Shim.StartK.WalkB
public import ProverX64V3Clmul.Shim.StartK.Err
import ProverAsm.Heavy

/-!
# `start`'s entry walk: phases A and B composed

`phaseA`: from the entry (`entry_at`) through the eight `area` checks' cuts to `a39`.
`toC56`: from the entry to phase C's start `c56`, the names' allocation refused ending the run
(`retS_final`).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- **Phase A**: from the entry, the eight `area` checks, to `a39`. -/
theorem phaseA (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (k : ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q ⟨c.m0, Host.addrOf c.k⟩ := by
  have hE := entry_at h
  have hA : AtS c entry (PA c 0 0) (gE c) ⟨c.m0, Host.addrOf c.k⟩ :=
    { hE with p := ⟨hE.p, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩ }
  exact stepEntry h hp hA fun g s hA ↦ stepA10 h hp hA fun g s hA ↦ stepA13 h hp hA fun g s hA ↦
    stepA17 h hp hA fun g s hA ↦ stepA20 h hp hA fun g s hA ↦ stepA25 h hp hA fun g s hA ↦
    stepA30 h hp hA fun g s hA ↦ stepA34 h hp hA k

/-- **Phases A and B**: from the entry to phase C's start `c56`; the names' allocation refused,
the run's end, of which `Q` holds. -/
theorem toC56 (h : SHyp c) (hp : Placed code c.k)
    (hfg : ProverAsm.Runtime.X64.FinishGrow.FgSpec ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym c.rt c.S 16)
    (hu8 : FromUtf8Spec c.S) (hS : 88 ≤ c.S)
    {Q : MachineState → Prop} (hF : ∀ st, Final c st → Q st)
    (kC : ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q ⟨c.m0, Host.addrOf c.k⟩ :=
  phaseA h hp (phaseB h hp hfg hu8 hS kC fun g s hA ↦ (retS_final h hp g s hA).mono hF)

end

end

#guard_axioms phaseA
#guard_axioms toC56

end ProverX64V3Clmul.Shim.StartK
