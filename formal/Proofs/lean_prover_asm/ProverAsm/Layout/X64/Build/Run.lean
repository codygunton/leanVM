module

public import ProverAsm.Layout.X64.Build.D3.Join
public import ProverAsm.Layout.X64.Build.Back.MemFacts
public import ProverAsm.Layout.X64.Build.Back.BcCuts
public import ProverAsm.Heavy
public import ProverAsm.Layout.X64.Build.Back.JobBytes
public import ProverAsm.Layout.X64.Build.Back.BcRun
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Common
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Arith
public import ProverX64V3Clmul.Pool.FillEq.Head
public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public import ProverX64V3Clmul.Pool.Fixups.Claim
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Back.EndFacts
public import ProverAsm.Layout.X64.Build.Back.FreeCall
public import ProverAsm.Layout.X64.Build.D3.Site
public import ProverAsm.Layout.X64.Build.Disp.Taken
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Layout.X64.Build.Back.EndRet
public import ProverAsm.Layout.X64.Build.Back.EndCuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Layout.X64.Build.Front
public import ProverAsm.Layout.X64.Frag.Kit
public import ProverAsm.Layout.X64.Build.Kit
public import ProverX64V3Clmul.Runtime.HoleDispatch
import ProverAsm.Heavy

/-!
# The walk of the tables' fills, stated (x86-64)

`FillsRun`: from the end of D3's site (2009) the build runs the tables' fills to 2126, or ends at a stop of `Stp`. The
theorem `S4.fills_run` proves it under `Contract.Layout.TableFill.FillsSpec`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Runtime (holeRt)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- **The tables' fills** (S4, 2009 to 2126), from D3's end to the facts that the back part starts from, or to a stop
in `Stp`.
The start may be at another runtime `rt₀`. -/
def FillsRun [Host] (Stp : MachineState → Prop) (rt : Runtime) (S cd : Nat) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) : Prop :=
  ∀ rt₀ Q σ0 a m0 st, (∃ κ, a.mem.len = 2 ^ κ) → TausFit a.layout → StopOk Stp a → a.LanesHeld →
    BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0 →
      At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0
      st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ g, AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st') st

end

public section

variable [Host] {rt : Runtime} {S Sr Ss Sd S2 Sm : Nat} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {cd kt kj kR kL kLin kc km : Nat}

end

end ProverAsm.Layout.X64.Build
