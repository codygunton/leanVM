module

public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Contract.Layout.TableFill

/-!
# The build fragment's contract

`BuildSpec`: the build fragment of `cpu::prove_execution` from its start to its stop, under its callees' contracts
(`Contract.Layout.BuildCallees`; the tables' fills': `FillsSpec`, `Contract.Layout.TableFill`).
-/

@[expose] public section

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Layout

/-! ## The fragment -/

/-- **The build's contract**, as a fragment of `cpu::prove_execution` from `start` to `stop`, the dispatcher's
`WORKER_ID` at `cell`, its block of thread-local storage at `tb` (`IN_TASK` at `tb + addrOf inTaskDtpoffLabel`, the
`tls_index` at `inTaskTlsIndexLabel`) and `SCRATCH` at its `@DTPOFF` `off`: under the contracts of the jobs' trampolines
(`g_powers`', the pad
tail's, the memory image's, the bytecode counters', `Sj` bytes of stack; the memory image's closure, called directly,
taking `8` more), of `run`'s `lanes` closure and `linear` (`Sl`), of `block_lanes_into` (`Sb`), of the tables'
`n_committed_columns`, `padding` (`Sp`) and `fill` (`Sf`), and of `ipnsort` (`Ss`), each call taking `8` more. -/
def BuildSpec [Host] (rt : Runtime) (S Sj Sl Sb Sp Sf Ss : Nat) (cell tb : BitVec 64) (off : Nat)
    (start stop : Int64) (loc : BuildLoc) : Prop :=
  Sb + 8 ≤ S → Sj + 8 ≤ S → Sp + 8 ≤ S → Sf + 8 ≤ S → Ss + 8 ≤ S →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    TableFill.FillsSpec rt Sf cell tb off → IpnsortSpec rt Ss →
    ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop start stop (BuildPre rt S σ T pool wp cell tb sc loc a)
        (BuildPost rt S σ T pool wp cell tb sc loc a)

end ProverAsm.Contract.Layout

end
