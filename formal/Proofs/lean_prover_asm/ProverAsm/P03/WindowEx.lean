import ProverAsm.P03.RecFacts
import ProverX64V3Clmul.Runtime.Threads.Examples.WindowEx

/-!
# `WindowThm`'s premises at the recorded host: the parts shown so far (example with two threads)

At the host of the linked test file with the C library at the recorded addresses (`recFacts`), the library's places
`LibEntry lib`, no hypothesis:

- `winLib_recorded`: `WinLib` with the witness library (`libModel_exists`), a succeeding `pthread_create` at its
  entry (`spawnAt`), the pool a live block, for any runtime and layout;
- `winCode_recorded`: `WinCode` but `hlibP`: the loop and `drain` placed, 201 and 205 no places of the library
  (`notLib_instr`), the stop entries alone. `hlibP : LibOffProg lib` is false on this host (`libOff_not_syscall`).
-/

namespace ProverAsm.P03.Recorded

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.P03 ProverAsm.Contract.Prove.EntryImage ProverAsm.P02CertSrc _root_.Cert Wave.L
open ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Pool ProverAsm.Threads.Examples

/-- **`WinLib` at the recorded host.** -/
theorem winLib_recorded (rt : Runtime) (L : PoolLayout) (i : Nat) (sp : BitVec 64) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ∃ C : LibCalls (Start.WLib fun q ↦ ThEx L q ∨ HostImage q),
      LibModel rt C (Instance.LibEntry lib) L.errnoOff ∧ OwnApart C (ThEx L) ∧
      WinLib (Instance.LibEntry lib) C (spawnAt L i sp) rt (BlEx L) HostImage (ThEx L) :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  winLib_rec recFacts rt L i sp

/-- **`WinCode` but `LibOffProg` at the recorded host.** -/
theorem winCode_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ∃ k kD, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k ∧
      Placed ProverX64V3Clmul.Pool.ParallelDrain.code kD ∧
      ¬ Instance.LibEntry lib (Host.addrOf (k + 201)) ∧ ¬ Instance.LibEntry lib (Host.addrOf (k + 205)) ∧
      LabelsAlone ProverX64V3Clmul.DispKit.stopLabels :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  winCode_rest recFacts

#guard_axioms winLib_recorded
#guard_axioms winCode_recorded

end ProverAsm.P03.Recorded
