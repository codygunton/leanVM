module

public import ProverAsm.Contract.Prove.WarmStart
public import ProverAsm.Contract.Prove.StopFacts
public import ProverAsm.Layout.X64.Build.Back.StateWindow
public import ProverAsm.Layout.X64.Build.S3.Fail
public import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# From 118 to the KECCAK states' window at 1856, for a pool that is set up

`build_cut` and `WarmStart.cut`: from a warm start (`WarmStart`), the machine reaches directive 1856 with the cut's
facts, or the stop of a failed allocation (`FailStop`). `WarmStart.window`: these facts as the window that is ready
(`StateWindow`). The library's contracts are taken at one stack size `Sr`; the code of the build's callees is placed.

**Open.** A `WarmStart` at 118, the library's contracts and the pool's drain; a pool that is not set up yet.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
  ProverAsm.Layout.X64.Build.S3
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData} {cd kt kj ka kr kf kb kl kn : Nat}

/-- **118 to 1856 from the start** and the facts that refute the panics (`StopFacts`), to the cut's facts or to a
failed allocation. `hpad`: the stack of the padding block's functions, the largest of this part. `hbud`: the stack of
a claim of the pool, for the dispatches that zero the stack's tail and fill `g_powers`. -/
theorem build_cut {cell : BitVec 64} (h : BuildPreAt none rt S σ T pool wp cell tb sc proveBuildLoc a m)
    (hf : StopFacts a)
    (hp : PlacedBut 1856 ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtT cd m c1856
      (S3.PD none rt S σ T pool wp cell sc a cd tb m) g st) ∨ FailStop st)
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  have hl : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  obtain ⟨Sl, hSl⟩ : ∃ Sl, Sl = max Sr ProverAsm.Statement.Keccak.linearStack := ⟨_, rfl⟩
  have h1 : Sr ≤ Sl := by omega
  have h2 : Sr ≤ Sl + 1400 := by omega
  rw [← hSl] at hpad
  exact build_1856_fail (Sl := Sl) (Sr := Sl + 1400) (Ss := 13696) hp hpT hpJ hc h hf
    (by omega) (by omega) (Nat.le_refl _)
    (Nat.le_refl _) (by omega) (by omega) (hmal.up h2) (hmal.up h1) (hcal.up h1) (hre.up h1) (hfree.up h1) (htls.up h2)
    hplt hd hbud hSd (ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hpA (hmal.up h2)
        (hpos.up h1) (by omega))
    (hfree.up h2) (hms.up h2)

/-- **118 to 1856 for a warm start**, to the cut's facts. `hpad`, `hbud`: as in `build_cut`. -/
theorem WarmStart.cut (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hspan : a.run.span < 2 ^ 60)
    (hp : PlacedBut 1856 ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbud : rt.budget + 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtT cd m c1856
      (S3.PD none rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m) cd tb m) g st) ∨ FailStop st)
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  exact build_cut F.buildPre ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory,
    hf.ops⟩ hp hpT
      hpJ hpA hc
    hpad hmal hcal hre hpos hfree hms htls hplt (by rw [F.offEq]; exact hd) hbud hSd

/-- **118 to 1856 for a warm start**, with the window of the state's prefix (`StateWindow`). -/
theorem WarmStart.window (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60)
    (hp : PlacedBut 1856 ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbud : rt.budget + 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (cd + 1856) ∧ ∃ σw,
      StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m st.data) ∨ FailStop st)
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (F.cut hspan hp hpT hpJ hpA hc hpad hmal hcal hre hpos hfree hms htls hplt hd hbud hSd).mono fun st hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · exact .inl ⟨hA.pc, state_window F.buildPre hL F.eight F.placed F.places hA⟩
  · exact .inr hx

end

#guard_axioms build_cut
#guard_axioms WarmStart.cut
#guard_axioms WarmStart.window

end ProverAsm.Contract.Prove.EntryImage
