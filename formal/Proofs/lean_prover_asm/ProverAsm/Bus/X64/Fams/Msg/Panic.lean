module

public import ProverAsm.Bus.X64.Fams.Msg.Ctl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the message part's panics

From a panic's cut its call: `panic_bounds_check` for `lo` (`p1352`) and `hi` (`p1358`), a stop entry.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w1352 := run code jumpTargets [] p1352.i p1352.S
sym_walk w1358 := run code jumpTargets [] p1358.i p1358.S

public section
variable [Host] {k : Nat} {m0 : MachineData} {F : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **`lo`'s panic**: `panic_bounds_check`, a stop entry. -/
theorem p1352_step (hp : Placed code k) (hA : At2 k m0 F Out H p1352 P g st) :
    Eventually (step1 Host.exe) ProverAsm.Runtime.AtStop st :=
  At2.walk hp hA (cuts := []) (jt := jumpTargets) w1352 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [ProverAsm.Runtime.stopEntries], hpc.1⟩, trivial⟩

/-- **`hi`'s panic**: `panic_bounds_check`, a stop entry. -/
theorem p1358_step (hp : Placed code k) (hA : At2 k m0 F Out H p1358 P g st) :
    Eventually (step1 Host.exe) ProverAsm.Runtime.AtStop st :=
  At2.walk hp hA (cuts := []) (jt := jumpTargets) w1358 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [ProverAsm.Runtime.stopEntries], hpc.1⟩, trivial⟩

end

end ProverAsm.Bus.X64.Fams
