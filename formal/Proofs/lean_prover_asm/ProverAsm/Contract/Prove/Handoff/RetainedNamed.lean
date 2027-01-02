module

public import ProverAsm.Contract.Prove.Handoff.Retained
public import ProverAsm.Contract.Prove.StopsNamed
import all ProverAsm.Contract.Prove.Handoff.PacketRun
import ProverAsm.Heavy

/-!
# The build with its stops named and with the memory that the process keeps (x86-64)

`stopsAfter1856_placed` names each stop of the build, and `packets_retained` has the whole end of the build (`RetainedCut`). Each is a statement on all ways of the machine, and the two do not
join by themselves. **`packets_retained_named`** has both, from one walk (`WarmStart.named`): from 118 with a pool that is ready, or with one thread, the run comes to 2656 with `RetainedCut`, or to a
named stop of the build's stage.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)

public section

/-- **From 118 to the end of the build, for a start that does not set the pool up** (`hu`): `RetainedCut`, or a named stop of `buildStage`, for the run from the state at 118. `ka`, `kR`: the places of `__rust_alloc` and of the
claim of `witness::run`'s dispatch. -/
theorem packets_retained_named [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k ka kR : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} (K : RunCode k)
    (hka : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hkR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) (hu : ¬ (PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem)) :
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) k ka) ⟨m, Host.addrOf (k + 118)⟩ st ∨
      st.pc = Host.addrOf (k + 2656) ∧ ∃ cut, RetainedCut rt S k σ M tb tlsOff x pi hold a m cut st) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨T, pool, wp, sc, W, hwin, hend⟩ := warm_start_ends K F B hpow R hR hS hu
  obtain ⟨kt, kj, _, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  have h1 := B.pad
  have h2 := B.fillS
  have h3 := B.fillD
  have h4 := B.fillL
  have h5 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  refine (W.named (Sc := max Sr ProverAsm.Statement.Keccak.linearStack + 1400) (Ss := 13696) (Sp := Sr + 512) (Sl := max Sr ProverAsm.Statement.Keccak.linearStack) F.args.lanesHeld F.spanBound B { hcb with run := hkR } hka K.fills hcs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono fun st h ↦ h.imp_right fun ⟨hpc, cut, hw, hE, hQ⟩ ↦ ⟨hpc, cut, ?_⟩
  exact hend (hwin hw).2 hpc hE hQ

end

#guard_axioms packets_retained_named

end ProverAsm.Contract.Prove.Handoff
