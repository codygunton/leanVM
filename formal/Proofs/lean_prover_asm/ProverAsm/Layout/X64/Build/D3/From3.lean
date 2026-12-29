module

public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverAsm.Contract.Sort.Hole
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Layout.X64.Build.Disp.Taken
public import ProverAsm.Layout.X64.Build.D3.Site

/-!
# The padding `Vec` between S3 and D3 (x86-64)

`Pad3`: what S3 leaves of the padding `Vec` at the cut 1856, where D3's site starts.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

set_option Elab.async false

/-- **The padding `Vec` at S3's end**: none (its capacity's word `-1`), or `PadAt` with its pointer for D3 (ghost 209)
and in R13 (ghost 211). -/
@[expose] public def Pad3 [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs)
    (L : Nat) (g : Nat → BitVec 64) : RtState → BufAddrs → Bufs → MachineData → Prop := fun σ ba b d ↦
  ¬ Past3 a L ∧ g 206 = BitVec.allOnes 64 ∨
    Past3 a L ∧ (g 209 = g 207 ∧ g 211 = g 207) ∧ PadAt σ0 T sc m0 g σ ba b d

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

end

end

end ProverAsm.Layout.X64.Build.S3
