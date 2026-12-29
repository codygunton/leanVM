module

public import ProverAsm.Layout.X64.Build.D3.From3
public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverAsm.Contract.Sort.Hole
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.Cfg.CallFast
public import ProverAsm.Layout.X64.Build.S2BCuts
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Model.Witness.Columns.Order
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.Sort.Kit
public import Kraken.X64.Semantics
public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Model.Sort.Insert
public import ProverAsm.Layout.X64.Build.Front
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

/-!
# The state at the end of D3's site (2009) (x86-64)

`JoinedAt`, `At2009`: what holds at 2009, from the build's start: the facts of D3's end, with the runtime and the
layout of the start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

public section

/-- **D3's site is done** (`st`, 2009), from the cut `s` at 1856 with the ghosts `g`: S3's facts `PD` at `s`, and
`End3`
from `s`. -/
@[expose] def JoinedAt [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (s st : MachineState) : Prop :=
  ∃ L σ σ1 l1, AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g s ∧ RowsAt a L g ∧
    PV cold rt S σ0 T pool wp cell sc a cd tb m0 (fun σ' ba b d ↦ σ' = σ ∧ S3.Pad3 σ0 T sc m0 a L g σ' ba b d) g s.data
        ∧
    D3.At3 cold cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ a.blocksBuf
        (g 204) (g 209)
      a.blocks.size L (g 208).toNat s ∧
    D3.End3 cold cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ a.blocksBuf
        (g 204)
      a.blocks.size L s.data σ1 l1 st

/-- **The state after D3's site** (2009), or a stop in `Stp`. The committed stack's length and address at 1856 are
`Q`.
-/
@[expose] def At2009 [Host] (cold : Option Nat) (Stp : MachineState → Prop) (Q : BitVec 64 × BitVec 64) (rt : Runtime)
    (S : Nat)
    (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  Stp st ∨ ∃ g s, (g 94, g 95) = Q ∧ JoinedAt cold rt S σ0 T pool wp cell sc a cd tb m0 g s st

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr Ss Sd S2 : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {cd kt kj kR kL kLin : Nat} {m0 : MachineData}

end

end

end ProverAsm.Layout.X64.Build
