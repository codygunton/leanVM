module

public import ProverAsm.Layout.X64.Build.Disp.Site3
public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Witness.X64.Tramp.Run.Job

/-!
# The dispatch D3 of the build: its job's environment (x86-64)

`env3`: the environment of `witness::run`'s job in the build's frame.
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64

open ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Witness.X64.Tramp.Run (RunEnv)
open ProverAsm.Witness.X64.Lanes (tableAddr InTables)

@[expose] public section

/-- **The environment of `run`'s job in the build's frame at `F`**: `2 ^ nLog` instances, `12` rounds a segment, `50`
slots. -/
def env3 (F inp col pad : BitVec 64) (nInputs nLog padLen : Nat) : RunEnv where
  data := F + 928#64
  c := F + 1344#64
  w := F + 816#64
  dp := F + 304#64
  sl := F + 2192#64
  cp := F + 320#64
  pd := F + 848#64
  inp := inp
  col := col
  pad := pad
  written := (nInputs + 511) / 512
  depth := 12
  nInputs := nInputs
  n := 2 ^ nLog
  slots := 50
  padLen := padLen
  nBlocks := 2 ^ nLog / 512
  shape := ⟨nLog, 12⟩

end

section

end

public section

variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs}
  {m0 s : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {q : BitVec 64}

end

end ProverAsm.Layout.X64.Build.D3
