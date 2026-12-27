module

public import ProverAsm.Contract.Prove.ImageObjects
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.FinishSite
public import ProverX64V3Clmul.Shim.Start.Statics
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverAsm.Statement.Bus.X64
public import Bridge.ProverAsm.Statement.Build.X64
import ProverAsm.Heavy

/-!
# The objects that each entry reads (draft for a review)

`startImage`, `setupImage` and `runImage` are what both entries read: the common `start`, the setups that the first use
of the thread pool or of a hash map runs, and the executor. `executeImage` joins them. `proveOnly` is what the proving
stages read beside it, and `proveImage` joins both.

The lists here hold the objects that this package names by label. The other constants, jump tables and vtable words that
the ingested code reads come from the assembly (`ImageObjects.lean`, written by `image-lean.py`).

**Not covered.** What `bounded_dlog`'s static `TABLE` holds once it is built (the package has no contract for it), and
the constants and jump tables that only functions outside the ingested set read (formatting and panics).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Shim (hintsJtLabel hintsJtTargets decodeHintJt decodeHintErrJt rhintDropJt utf8WidthLabel
  utf8WidthBytes rehashPools insertPools decodeHintPools emptyTableLabel emptyGroupLabel)

@[expose] public section

/-- The word `n`, little-endian. -/
def wordLE (n : Nat) : List UInt8 := LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat n)

/-- The `call` words of the vtables `vs`. -/
def callSlots (vs : List (Label × Label)) : List (Label × Nat × Label) := vs.map fun v ↦ (v.1, vtableCall, v.2)

/-- **What `start` reads**: the decoder's and `Program::new`'s. -/
def startImage : Image where
  tables := rehashPools ++ insertPools ++ decodeHintPools ++ [(utf8WidthLabel, utf8WidthBytes),
    (emptyGroupLabel, List.replicate 16 0xFF)] ++ Bus.clmulRodata ++ Keccak.keccakFTables
  parts := [(emptyTableLabel, 8, List.replicate 24 0)]
  aligns := [(emptyGroupLabel, 16), (Build.X64.gPowTablesLabel, 8)]
  slots := [(emptyTableLabel, 0, emptyGroupLabel), (Build.X64.gPowInitVtableLabel, 32, Build.X64.gPowInitLabel)]
  jumps := [(hintsJtLabel, hintsJtTargets), (".LJTI18_0", decodeHintJt), (".LJTI18_1", decodeHintErrJt),
    (".LJTI12_0", rhintDropJt)] ++ ProverX64V3Clmul.Shim.ProgramNew.jumpTables
  statics := [(Build.X64.gPowTablesLabel, 56)]
  onces := [(Build.X64.gPowTablesLabel, 48)]

/-- **What the setups read**: `hashmap_random_keys`', `TOPOLOGY`'s, `POOL`'s and a new worker's start. -/
def setupImage : Image where
  parts := [(topoTemplateLabel, 0, topoTemplate), (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 0, topoUtf8Widths),
      (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 0, topoDigits), (poolNameTemplateLabel, 0, poolNameTemplate),
      (minStackNameLabel, 0, minStackName), (topoEmptySet, 8, List.replicate 24 0)] ++
    topoStrings.map (fun s ↦ (s.1, 0, s.2)) ++ topoMountLabels.map (fun l ↦ (l, 1, [115])) ++
    topoVectors.map fun v ↦ (v.1, 0, wordLE v.2.1 ++ wordLE v.2.2)
  reads := topoImageOwn ++ topoImageCallees ++ poolConsts ++
    [(".LCPI1124_0", 16), (hrkOsTable, 24), (startVtableLabel, 32), (handleVtableLabel, 40)]
  aligns := topoAligned16.map (fun l ↦ (l, 16)) ++ topoMessages.map (fun l ↦ (l, 4)) ++
    [(".LCPI584_9", 32), (".LCPI1071_0", 16), (hrkPathError, 4), (dtorsKeyLabel, 8)]
  slots := [(hrkDeviceVtable, 32, hrkDeviceClosure), (hrkOsTable, 16, hrkIsInterrupted),
      (hrkOsTable, 8, "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind"),
      (topoOnceVtableLabel, 32, topoOnceClosureLabel), (poolOnceVtableLabel, 32, poolOnceClosureLabel),
      (topoStrWriteTable, 24, topoWriteStr), (startVtableLabel, 24, startCallLabel),
      (handleVtableLabel, 32, handleClosureLabel)] ++
    topoMountFns.zipIdx.map fun f ↦ (topoMountTable, 8 * f.2, f.1)
  jumps := [(".LJTI1108_0", [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"]),
    (".LJTI977_0", [".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11", ".LPathComponentEq_3",
      ".LPathComponentEq_12", ".LPathComponentEq_11"]),
    (".LJTI1119_0", (List.range 38).map hrkJump), (".LJTI1119_1", (List.range 38).map hrkJumpSys)]
  got := hrkLibcSyms ++ ["open64"] ++ topoLibcSyms ++ poolLibcSyms ++ workerLibcSyms
  weak := ["getrandom", "statx"]
  tls := [keysTlsIndexLabel, inTaskTlsIndexLabel, spawnHooksTlsIndexLabel, currentTlsIndexLabel, workerIdTlsIndexLabel]
  statics := [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8), (spawnMinLabel, 8),
      (minStackDlsymLabel, 8), (envLockLabel, 12), (statxStateLabel, 1), (hrkOsFunctions, 8), (hrkDevice, 8),
      (hrkAvail, 1), (hrkInsecure, 1)] ++ startStatics
  onces := [(topologyLabel, 16), (poolLabel, 8)]
  locals := [(scratchDtpoffLabel, scratchCellBytes), (workerIdDtpoffLabel, 8), (inTaskDtpoffLabel, 1),
    (keysDtpoffLabel, 24), (spawnHooksDtpoffLabel, 16)]

/-- `bounded_dlog`'s static `TABLE` (`cpu/hints.rs`), an `OnceLock` of 664 bytes: its `Once` word is at `656`. -/
def dlogTableLabel : Label := "_RNvNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog5TABLE"

/-- **What the executor reads**: the tables of `F64::inv` (`FROBENIUS`
and `.LCPI747_0`), which the `Inverse` hint needs, `Cell::UNWRITTEN`, and the fixups' jump table; and the objects that
no other list names and that both entries read (`ImageObjects.lean`). -/
def runImage : Image where
  tables := Commit.X64.frobeniusTables ++ [(".LCPI747_0", Commit.X64.nibbleReduceBytes)] ++
    Build.X64.unwrittenCellTables ++ runTables
  aligns := runAligns
  slots := runSlots
  jumps := [(fixupsJT, (List.range 6).map fixupsArm)] ++ runJumps
  statics := [(dlogTableLabel, 664)]
  onces := [(dlogTableLabel, 656)]

/-- **What `leanvm_prover_execute` reads.** -/
def executeImage : Image := (startImage.add setupImage).add runImage

/-- **The commitment's vtables, whole**: 48 bytes each. The contracts ask that no byte of them is the runtime's, the
pool's or in a live block (`RodataSafe`, `Regions`). The code reads only their `call` words, which are in `slots`. -/
def commitVtableReads : List (Label × Nat) :=
  (Commit.X64.commitVtables ++ Commit.X64.transformVtables ++ Commit.X64.mleEvalVtables ++
    Commit.X64.fillEqVtables).map fun v ↦ (v.1, vtableCall + 8)

/-- **What the proving stages read beside it**: the commitment's and the opening's, the build's and the layout's, the
bus's and the table sumcheck's; `SCRATCH`'s `tls_index`; and the objects that no other list names and that only Prove
reads (`ImageObjects.lean`). The commitment's sink needs its tables, `transform`'s tables and its `call_mut` word
pairwise apart. -/
def proveOnly : Image where
  tables := ProverAsm.Contract.Commit.Merkle.absorbTables ++ Commit.X64.transformTables ++ Commit.X64.standardTables ++
    Commit.X64.oodTables ++ Keccak.firstNonceTables ++ Keccak.linearTables ++ Build.X64.buildTables ++
    Build.X64.blockLanesTables ++ Build.X64.runRodata ++ Build.X64.keccakPaddingTables ++ Build.X64.tableFillTables ++
    Bus.layoutConsts ++ Bus.squareRodata ++ Bus.stateDerivedRodata ++ Bus.flushesRodata ++ Bus.flushesArithRodata ++
    Bus.tablesRodata ++ Bus.balanceRodata ++ Bus.tableRodata ++ Whir.X64.openTables ++ Whir.X64.calleeTables ++
    Whir.X64.foldRowsTables ++ proveTables
  reads := commitVtableReads
  aligns := proveAligns
  slots := [(Commit.X64.claimOnceVtableLabel, Commit.X64.vtableCallMut, Commit.X64.claimOnceClosureLabel)] ++
    callSlots Commit.X64.transformVtables ++ callSlots Commit.X64.rowsVtables ++ callSlots Commit.X64.fillEqVtables ++
    callSlots Commit.X64.mleEvalVtables ++ callSlots Commit.X64.commitVtables ++
    callSlots Build.X64.buildJobVtables ++ callSlots Build.X64.tableFillVtables ++ callSlots Bus.X64.gkrVtables ++
    callSlots Bus.X64.tableVtables ++ callSlots Bus.X64.balanceVtables ++ callSlots TranscriptTier.grindVtables ++
    callSlots Whir.X64.whirVtables ++ callSlots Whir.X64.openVtables ++ proveSlots ++
    Build.X64.tableVtables.flatMap fun v ↦ [(v.vtable, Build.X64.tableNCommitted, v.nCommitted),
      (v.vtable, Build.X64.tablePadding, v.padding), (v.vtable, Build.X64.tableFill, v.fill)]
  jumps := proveJumps
  tls := [scratchTlsIndexLabel]
  groups := [(ProverAsm.Contract.Commit.Merkle.absorbTables ++ Commit.X64.transformTables,
    [(Commit.X64.claimOnceVtableLabel, Commit.X64.vtableCallMut), (Commit.X64.commitSinkVtableLabel, vtableCall)])]

/-- **What `leanvm_prover_prove` reads.** -/
def proveImage : Image := executeImage.add proveOnly

/-- What Execute reads, Prove reads too. -/
theorem execute_sub_prove : executeImage.Sub proveImage := Image.sub_add_left _ _

end

#guard_axioms execute_sub_prove

end ProverAsm.Contract.Prove.EntryImage
