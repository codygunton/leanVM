module

public import ProverAsm.Layout.X64.Build.S3.Run
public import ProverAsm.Layout.X64.Build.S2Run
public import ProverAsm.Layout.X64.Build.D2.Site

/-!
# From the build's fragment's start (118) to D3's start (1856) (x86-64)

`build_1856`: S1, D1, S2, D2 and S3.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sr Ss Sd : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {cd kt kj : Nat} {m0 : MachineData}

/-- **118 to 1856**: S1, D1, S2, D2, S3. -/
theorem build_1856 (hp : Placed code cd) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj) (h : BuildPre rt S σ0 T pool wp cell tb
    sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 48 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hal : RustAllocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr) (hsort : IpnsortHoleSpec rt Ss)
    (hms : MemsetSpec Sr)
    (hbl : BlockLanesIntoSpec rt Sr) :
    Eventually (step1 Host.exe) (At1856 rt S σ0 T pool wp cell sc a cd tb m0) ⟨m0, Host.addrOf (cd + 118)⟩ :=
  (build_1038 hp hpT h hSr hSs hmal htls hplt hd (by omega) hSd (by omega) hal hfree hres hsort).bind fun _ hx ↦ by
    rcases hx with ⟨_, hA⟩ | hx
    · refine (d2_run hp hpJ h hSr hms hd hbud hSd hA).bind fun _ hy ↦ ?_
      obtain ⟨_, hB⟩ := hy
      exact s3_run hp h hSr hbl hB
    · exact .done _ (.inr hx)

end

end

#guard_axioms ProverAsm.Layout.X64.Build.build_1856

end ProverAsm.Layout.X64.Build
