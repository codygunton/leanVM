module

public import ProverAsm.Contract.Prove.Handoff.RetainedAll
public import ProverAsm.Contract.Prove.StopsNamed
import all ProverAsm.Contract.Prove.Handoff.PacketRun
import ProverAsm.Contract.Prove.ColdNamed
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Heavy

/-!
# The build that sets the pool up, with its stops named and with the memory that the process keeps (x86-64)

**`packets_retained_cold`** is `packets_retained_named` for a start with no pool and two threads or more: from 118 the run comes to 2656 with `RetainedCut`, or to a named stop of the build's
stage, or to an end in the setup of `POOL`, which ends in `Ep` only (`hE`).
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open ProverX64V3Clmul.Runtime (holeRt)

public section

/-- **From 118 to the end of the build, for a start that sets the pool up** (`hu`): `RetainedCut`, or a named stop of `buildStage`, or an end in the setup of `POOL`, for the run from the state at
118. `ka`, `kR`: the places of `__rust_alloc` and of the claim of `witness::run`'s dispatch. -/
theorem packets_retained_cold [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k ka kR : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (hka : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hkR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hu : PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (StageStop (buildStage (runCalls kR) k ka) ⟨m, Host.addrOf (k + 118)⟩ st ∨ PoolStopInOf Ep (holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ st) ∨
      st.pc = Host.addrOf (k + 2656) ∧ ∃ cut, RetainedCut rt S k σ M tb tlsOff x pi hold a m cut st) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨hu, T, h2, ht⟩ := hu
  rcases F.dispatch with ⟨T', line, hT, ht', hc, ho⟩ | ⟨T', pool, wp, sc, -, -, -, hready, -⟩
  swap
  · obtain rfl := topologyAt_unique ht hready.1.1
    exact absurd hu (ready_not_uninit hready h2)
  obtain rfl := topologyAt_unique ht ht'
  obtain ⟨W, hwin, hend⟩ := cold_start_ends (ColdNamedStop Ep (holeRt rt m.dmem) Si k ka kR tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) K F B hpow h2 hT ht hc ho R.link
    (R.window.image_reads F hc.once ht h2) (R.window.tables_reads F) (R.window.layout_taken F) (fun b hb h ↦ R.layout b hb (List.mem_append_right _ h)) R.image hR
  obtain ⟨kt, kj, _, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  exact (coldCx_named hE W F.args.lanesHeld F.spanBound F.link (R.window.image_reads F hc.once ht h2) F.imageOffFrame hc h2 hT B { hcb with run := hkR } hka K.fills hcs).mono
    fun _ h ↦ h.imp_right fun ⟨hpc, _, hw, hE⟩ ↦ ⟨hpc, _, hend (hwin hw).2 hpc hE⟩

end

#guard_axioms packets_retained_cold

end ProverAsm.Contract.Prove.Handoff
