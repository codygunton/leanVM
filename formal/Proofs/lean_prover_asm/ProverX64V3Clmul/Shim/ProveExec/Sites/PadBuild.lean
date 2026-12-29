module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadReal
public import ProverAsm.Layout.X64.Build.S2Run
import ProverAsm.Heavy

/-!
# The pad tail from the build's start (118)

`build_1038` gives the run to 1038 that `PadReal.lean` starts from. `build_pad`: 118 to 1050 with `PadReady` (`PadAt`, `PadOff`, the word at `128(%rsp)`,
`TOPOLOGY` detected), or a stop; `build_pad_first`: on to the first zeroed chunk.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverAsm.Layout.X64.Build (Past build_1038)

public section

variable [Host] {rt : Runtime} {S T k : Nat} {σs : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The build from its start (118) to 1050**, or a stop. -/
theorem build_pad {kt Sr Ss Sd : Nat} (hp : NativeRustcX64.Placed pe k)
    (hpT : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0) (hSr : Sr ≤ S) (hSs : Ss ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine rt Sd cell sc.off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr) (hsort : IpnsortHoleSpec rt Ss) :
    Eventually (step1 Host.exe) (fun s => (rspOf s.data = rspOf m0 ∧ ∃ base n σ, PadReady k rt S T tb base n σ s ∧
      Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ s.data) ∨ AtStop s) ⟨m0, Host.addrOf (k + 118)⟩ :=
  cut_ready hp h hO (build_1038 hp hpT (buildPre_iff.1 h) (by omega) (by omega) hmal htls hplt hd h40 (by omega)
    hbud hal hfree (.of_spec hres) (.of_spec hsort))

/-- **The build from its start (118) to the first zeroed chunk** on the inline route (1226); or the publication's start (1066); or 1552 with no word; or
a stop. -/
theorem build_pad_first {kt Sr Ss Sd : Nat} (hp : NativeRustcX64.Placed pe k)
    (hpT : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0) (hSr : Sr ≤ S) (hSs : Ss ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine rt Sd cell sc.off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr) (hsort : IpnsortHoleSpec rt Ss)
    (hl : ImageLink proveImage tb) (hset : MemsetSpec S) :
    Eventually (step1 Host.exe) (fun s => (∃ base n, 0 < n ∧ (n ≤ 65536 ∨ T = 1) ∧ s.pc = Host.addrOf (k + 1226) ∧ rspOf s.data = rspOf m0 ∧
          s.data.df = false ∧ BytesAt s.data.dmem base (List.replicate (8 * min 65536 n) 0)) ∨
        (∃ base n σ m1, s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ rspOf m1 = rspOf m0 ∧
          Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ m1 ∧ PadDone k rt S tb base n σ m1 σ T s) ∨
        (∃ base σ m1, s.pc = Host.addrOf (k + 1552) ∧ rspOf m1 = rspOf m0 ∧
          Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ m1 ∧ PadDone k rt S tb base 0 σ m1 σ T s) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 118)⟩ :=
  end_first hp hset (ready_end hp hl (build_pad hp hpT h hO hSr hSs hmal htls hplt hd h40 hSd hbud hal hfree hres hsort))

end

#guard_axioms build_pad
#guard_axioms build_pad_first

end ProverX64V3Clmul.Shim.ProveExec.Sites
