module

public import ProverAsm.Contract.Prove.WarmWindow
public import ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Heavy

/-!
# The build from 118 to 2656 for a pool that is set up, with its cuts kept

`WarmStart.nested`: from a warm start the machine reaches 1856 with the window of the KECCAK states ready; from there
2009 with the steps' lanes in that window; from there 2656 with the build's result, whose committed stack is the buffer
of 1856 with its length (`StackAt`). Before 1856 the only stop is a failed allocation (`FailStop`), later it is any
stop (`AtStop`).

**Open.** A `WarmStart` at 118, the contracts of the library and of the pool's drain, the table fills (`FillsRun`); a
pool that is not set up yet; the kinds of the stops from 1856 on.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
  ProverAsm.Layout.X64.Build.S3
open ProverAsm.Model.Witness.Columns
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **118 to 2656 for a warm start, with the cuts at 1856 and 2009 kept.** `hpad`, `hbud`: as in `WarmStart.window`.
`hS2` to `hlin`: the stacks of the padding claims after 1856, of the pool's jobs and of the memory's copies. `Lo`: the
library at the budget of a claim. -/
theorem WarmStart.nested (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m)
    (hspan : a.run.span < 2 ^ 60) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbud : rt.budget ≤ S2)
    (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hSj : Sd + 768 ≤ S) (hSm : Sm + 488 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hcpy : MemcpySpec Sr) (hcpyM : MemcpySpec Sm)
    (hfills : FillsRun rt S cd T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc) :
    Eventually (step1 Host.exe) (fun cut ↦ FailStop cut ∨ (cut.pc = Host.addrOf (cd + 1856) ∧ ∃ σw,
      StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut.data ∧
      Eventually (step1 Host.exe) (fun joined ↦ AtStop joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
        KsAt joined.data.dmem (windowBase cut.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
        Eventually (step1 Host.exe) (fun stop ↦ AtStop stop ∨ (stop.pc = Host.addrOf (cd + 2656) ∧
          BuildPostRt rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m stop.data ∧
          StackAt (stackQ cut.data) stop.data)) joined)) cut))
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (F.cut hspan hp hpT hpJ hpA hc hpad hmal hcal hre hpos hfree hms htls hplt hd (by omega) hSd).mono
    fun st hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · obtain ⟨σw, W⟩ := state_window F.buildPre F.eight F.placed F.places hA
    obtain ⟨k, hk⟩ := (stopFacts_of_run F.rows F.layout F.admitted hspan).memLen
    exact .inr ⟨hA.pc, σw, W, nested_run (S2 := S2) hp hpR hpL hc.linear hpC hpM
      (a := onFoot a m) F.buildPre
      (by rw [F.offEq]; exact hd) hbud hS2 hSj hSd (by omega) hSm hlin Lo hfree hcpy hcpyM hk hfills hA W⟩
  · exact .inl hx

end

#guard_axioms WarmStart.nested

end ProverAsm.Contract.Prove.EntryImage
