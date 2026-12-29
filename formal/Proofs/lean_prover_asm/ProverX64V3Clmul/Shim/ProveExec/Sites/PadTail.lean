module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadAll
public import ProverAsm.Layout.X64.Build.S2Run
import ProverAsm.Heavy

/-!
# The pad tail zero from the build's start (118)

`build_pad_zero`: from 118 to 1552 with the rest of `q` zero on the inline route (at most one chunk, or one thread), or to the publication (1066), or a
stop.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverAsm.Layout.X64.Build (build_1038)

public section

variable [Host] {rt : Runtime} {S T k : Nat} {σs : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The build from its start (118) to the pad tail's end**: `q`'s rest zero at 1552, or the publication's start (1066), or a stop. -/
theorem build_pad_zero {kt Sr Ss Sd : Nat} (hp : NativeRustcX64.Placed pe k)
    (hpT : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0) (hSr : Sr ≤ S) (hSs : Ss ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine rt Sd cell sc.off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr) (hsort : IpnsortHoleSpec rt Ss)
    (hl : ImageLink proveImage tb) (hset : MemsetSpec S) :
    Eventually (step1 Host.exe) (fun s => TailEnd k rt S T tb a m0 s ∨ AtStop s) ⟨m0, Host.addrOf (k + 118)⟩ :=
  cut_zero hp h hO hl hset (build_1038 hp hpT (buildPre_iff.1 h) (by omega) (by omega) hmal htls hplt hd h40 (by omega)
    hbud hal hfree (.of_spec hres) (.of_spec hsort))

end

#guard_axioms build_pad_zero

end ProverX64V3Clmul.Shim.ProveExec.Sites
