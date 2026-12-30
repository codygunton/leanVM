module

public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Contract.Prove.ImageObjectsAll
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.GPowersSite
import ProverAsm.Heavy

/-!
# The objects of the assembly that the entries read, with all that the proofs of the build ask

`proveImage` (`ImageLists.lean`) lists what Prove reads by hand. It does not list all that the proofs ask: the build's
vtables whole, the constant of `g_pow`'s powers, and what `format_inner` reads. `proveImageAll` lists these too, with
each object that `scripts/image-gen.py` finds in the assembly (`ImageObjectsAll.lean`). `runImageAll`,
`executeImageAll` and `proveOnlyAll` are its parts, as `runImage`, `executeImage` and `proveOnly` are.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **The vtables of the executor's dispatches, whole**: `Plan::new`'s, the segments', the fixups',
the counts' and the six of `RowSet::append`. The contracts ask that each
does not wrap around; the code reads only their `call` words, which are in `slots`. -/
def runVtableReads : List (Label × Nat) :=
  [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.16", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.13", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.22", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.23", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.24", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.25", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.26", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.27", vtableCall + 8),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.28", vtableCall + 8)]

/-- **What the executor reads**: `runImage`, with the objects of the assembly and the vtables. -/
def runImageAll : Image where
  tables := Commit.X64.frobeniusTables ++ [(".LCPI747_0", Commit.X64.nibbleReduceBytes)] ++
    Build.X64.unwrittenCellTables ++ runAllTables
  reads := runVtableReads
  aligns := runAllAligns
  slots := runSlots ++ runAllSlots
  parts := runAllParts
  jumps := [(fixupsJT, (List.range 6).map fixupsArm)] ++ runAllJumps
  statics := [(dlogTableLabel, 664)]
  onces := [(dlogTableLabel, 656)]

/-- **What `leanvm_prover_execute` reads.** -/
def executeImageAll : Image := (startImage.add setupImage).add runImageAll

/-- The constant that the pool's closure of `g_pow`'s powers reads (`gPowersConst`): the products of `27` by `0` to
`15`. A worker reads it, so no function's own list has it. -/
def gPowersTables : List (Label × List UInt8) :=
  [(gPowersConst, [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153])]

/-- **What the proving stages read beside it**: `proveOnly`, with the objects of the assembly, the build's vtables
whole (`buildVtables`) and the constant of `g_pow`'s powers. -/
def proveOnlyAll : Image where
  tables := ProverAsm.Contract.Commit.Merkle.absorbTables ++ Commit.X64.transformTables ++ Commit.X64.standardTables ++
    Commit.X64.oodTables ++ Keccak.firstNonceTables ++ Keccak.linearTables ++ Build.X64.buildTables ++
    Build.X64.blockLanesTables ++ Build.X64.runRodata ++ Build.X64.keccakPaddingTables ++ Build.X64.tableFillTables ++
    Bus.layoutConsts ++ Bus.squareRodata ++ Bus.stateDerivedRodata ++ Bus.flushesRodata ++ Bus.flushesArithRodata ++
    Bus.tablesRodata ++ Bus.balanceRodata ++ Bus.tableRodata ++ Whir.X64.openTables ++ Whir.X64.calleeTables ++
    Whir.X64.foldRowsTables ++ proveAllTables ++ layoutExtra.tables ++ gPowersTables
  parts := layoutExtra.parts ++ proveAllParts
  reads := commitVtableReads ++ (layoutExtra.reads ++ ProverAsm.Contract.Layout.buildVtables)
  aligns := proveAllAligns ++ layoutExtra.aligns ++ [(gPowersConst, 16)]
  slots := [(Commit.X64.claimOnceVtableLabel, Commit.X64.vtableCallMut, Commit.X64.claimOnceClosureLabel)] ++
    callSlots Commit.X64.transformVtables ++ callSlots Commit.X64.rowsVtables ++ callSlots Commit.X64.fillEqVtables ++
    callSlots Commit.X64.mleEvalVtables ++ callSlots Commit.X64.commitVtables ++
    callSlots Build.X64.buildJobVtables ++ callSlots Build.X64.tableFillVtables ++ callSlots Bus.X64.gkrVtables ++
    callSlots Bus.X64.tableVtables ++ callSlots Bus.X64.balanceVtables ++ callSlots TranscriptTier.grindVtables ++
    callSlots Whir.X64.whirVtables ++ callSlots Whir.X64.openVtables ++ proveSlots ++ proveAllSlots ++
    layoutExtra.slots ++ Build.X64.tableVtables.flatMap fun v ↦ [(v.vtable, Build.X64.tableNCommitted, v.nCommitted),
      (v.vtable, Build.X64.tablePadding, v.padding), (v.vtable, Build.X64.tableFill, v.fill)]
  jumps := proveAllJumps
  tls := [scratchTlsIndexLabel]
  groups := [(ProverAsm.Contract.Commit.Merkle.absorbTables ++ Commit.X64.transformTables,
    [(Commit.X64.claimOnceVtableLabel, Commit.X64.vtableCallMut), (Commit.X64.commitSinkVtableLabel, vtableCall)])] ++
    layoutExtra.groups

/-- **What `leanvm_prover_prove` reads.** -/
def proveImageAll : Image := executeImageAll.add proveOnlyAll

end

end ProverAsm.Contract.Prove.EntryImage
