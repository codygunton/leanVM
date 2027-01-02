module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Runtime.LibcWitness.ThreadBase

/-!
# The System V conjuncts of `EntryPre` together

`EntryPre` (`Bridge/ProverAsm/Statement/Prove.lean`) asks of the entry state RSP `8` modulo `16` and
the direction flag clear (x86-64 psABI 3.2.2 and 3.2.1). `abiState`, RSP `0x6000008` and Kraken's
default `df`, meets both together (`abiState_abi`), so the two conjuncts are not contradictory.
This is not a witness of all of `EntryPre`: that needs the owed joint witness of the runtime's
contracts (`RuntimeOk`), which stays open.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryAbi

open NativeRustcX64 ProverAsm.Statement

/-- An entry state: RSP at `0x6000008`, the direction flag at Kraken's default. -/
def abiState : MachineData where
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp
  regs := { rsp := 0x6000008 }

theorem abiState_abi : (rspOf abiState).toNat % 16 = 8 ∧ abiState.df = false := by decide +kernel

end ProverAsm.Witness.EntryAbi
