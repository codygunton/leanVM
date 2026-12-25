module

public import ProverAsm.Runtime.LibcWitness.Host
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.ErrConsts
public import Elf.X64.Linear
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
public meta import ProverX64V3Clmul.Execute.ExecOnce.Contract
public meta import ProverAsm.Runtime.LibcWitness.Host
public meta import ProverX64V3Clmul.Execute.WalkMem.Contract
public meta import ProverX64V3Clmul.Execute.ErrConsts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public meta import ProverAsm.Runtime.LibcWitness.Code
public meta import Bridge.NativeRustcX64.Code.Common.Memcpy
public meta import Bridge.NativeRustcX64.Code.Common.Memset
public meta import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The witness host's layout

`spec`: the witness's functions and read-only sections (`roSecs`, section `j` at `roAddr j`);
`lay`: where they lie. `HostSecs` and `HostLabels` check the layout by the kernel, each part in a
module of its own, so that no module holds all of the kernel's work; `Host` builds `whost` from
them.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

/-- The segment worker's read-only sections (`WorkerPre`'s), sections `22` to `36`: `walk::<Segment>`'s
jump tables (`segJtLabel`), hashbrown's empty table and its static empty group, the rest of
`Prediction::args`' constants (`argsConsts`), `Prediction::own`'s (`ownLowLabel`), the pools of
`over`, `link` and the cache insert, `Cell::UNWRITTEN`, `walk::<Segment>`'s own (`segConsts`). -/
def workerSecs : List (Label × Nat) :=
  [(SegRun.segJtLabel 0, 64), (SegRun.segJtLabel 1, 24), (SegRun.Args.emptyTableLabel, 32),
    (SegRun.Args.emptyGroupLabel, 16), (SegRun.Args.mulLookupLabel, 16),
    (SegRun.Args.lanesLookupLabel, 16), (SegRun.Args.stepLabel, 16),
    (SegRun.Args.seedsPoolLabel, 16), (SegRun.ownLowLabel, 4), (SegWalk.overPoolLabel, 16),
    (SegWalk.linkPoolLabel, 16), (SegWalk.unwrittenLabel, 32), (SegWalk.cachePoolLabel, 16),
    (SegWalk.cacheRehashPoolLabel, 16), (".LCPI520_1", 16)]

/-- The read-only sections and their sizes: `0`–`2` the jump tables, `3`, `4` the hints' names'
tables, `5`, `6` the product's lookups, `7`–`9` the Keccak handler's tables, `10`–`16` the hints'
callees' lookups (`lookupLabels`), `17` `FROBENIUS`, `18` the closure's vtable, `19` `TABLE`,
`20`, `21` the strings `ExecError::new` reads (`errConsts`; `Stream::pop`'s templates in section
`21`'s slot, `popSecs`, and `format_inner`'s constants, `fmtSecs`), `22` to `36` the segment worker's (`workerSecs`). -/
def roSecs : List (Label × Nat) :=
  [(jtLabel 0, 64), (jtLabel 1, 16), (jtLabel 2, 24), (hintNamesLabel, 16), (hintNamesRelLabel, 64),
    (lcpi0Label, 16), (lcpi1Label, 16), (cellPartsLabel, 272),
    (ProverAsm.Statement.Keccak.rcLabel, 192), (zeroWordLabel, 24)] ++ lookupLabels.map (·, 16) ++
    [(Field.Inv.frobLabel, 6144), (vtableLabel, 40), (tableLabel, 664), (unknownFnLabel, 12),
      (lineTemplateLabel, 13)] ++ workerSecs

/-- The first read-only section's address. -/
abbrev roBase : Nat := 0x600000

/-- Section `j`'s address: `8 KiB` apart. -/
abbrev roAddr (j : Nat) : Nat := roBase + 0x2000 * j

/-- `place_value`'s pool `k` (`placeValueRoLabels`, the Keccak handler's callee's read-only
objects): in section `9`'s slot past the absent cell's 24 bytes, `32` bytes apart, each `32`-aligned
(`tableAlign`'s `.LCPI195_0`). -/
abbrev pvAddr (k : Nat) : Nat := roAddr 9 + 0x100 + 0x20 * k

/-- `segments::run`'s own read-only objects (`ExecOnce.SegRunRoAt`, `ExecOnce.runRoData`): the
segment worker's job vtable, the fixups' and the counts' jobs' vtables (`finish`'s), the fixups'
jump table, `.LCPI485_0` to `.LCPI485_2`, `RowSet::append`'s six dispatches' vtables (`appendVts`)
and `IN_TASK`'s TLS descriptor (`inTaskTlsld`). -/
def srSecs : List (Label × Nat) :=
  [(SegRun.segWorkerVt, 48), (fixVt, 48), (cntVt, 48), (fixupsJT, 24), (".LCPI485_0", 16),
    (".LCPI485_1", 16), (".LCPI485_2", 16)] ++ appendVts.map (fun v ↦ (v.1, 48)) ++
    [(inTaskTlsld, 16)]

/-- `srSecs`' object `k`: in section `9`'s slot past `place_value`'s pools, `64` bytes apart, each
`16`-aligned (`tableAlign`'s `.LCPI485_*`). -/
abbrev srAddr (k : Nat) : Nat := roAddr 9 + 0x400 + 0x40 * k

/-- `Stream::pop`'s three templates (`errConsts` past `ExecError::new`'s two, `popTemplates`). -/
def popSecs : List (Label × Nat) :=
  [(popMissingLabel, 24), (popExhaustedLabel, 56), (popLengthLabel, 58)]

/-- `popSecs`' template `k`: in section `21`'s slot past the line template, `64` bytes apart. -/
abbrev popAddr (k : Nat) : Nat := roAddr 21 + 0x100 + 0x40 * k

/-- `format_inner`'s two constants (`errConsts` past `Stream::pop`'s templates). -/
def fmtSecs : List (Label × Nat) := [(fmtDigitsLabel, 200), (strWriteVtLabel, 32)]

/-- `fmtSecs`' constant `k`: in section `21`'s slot past `Stream::pop`'s templates, `256` bytes apart. -/
abbrev fmtAddr (k : Nat) : Nat := roAddr 21 + 0x400 + 0x100 * k

/-- `Mem::link`'s pool, and those of the links' and the overlay's `reserve_rehash` (`segConsts`' last
two, `memLinkPools`). -/
def linkSecs : List (Label × Nat) :=
  [(memLinkPoolLabel, 16), (HashTable.linksPoolLabel, 16), (SegWalk.overRehashPoolLabel, 16)]

/-- `linkSecs`' pool `k`: in section `9`'s slot past `srSecs`' objects, `64` bytes apart. -/
abbrev linkAddr (k : Nat) : Nat := srAddr (20 + k)

/-- `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT`, as in `LibcWitness.spec`. -/
def staticSecs : List (Label × List UInt8) :=
  [(topologyLabel, List.replicate 24 0), (poolLabel, List.replicate 16 0),
    (globalPanicCountLabel, List.replicate 8 0)]

/-- The witness's functions and sections: `LibcWitness.spec`'s, `ExecuteMem.code`, `walk::<Segment>`
(`SegmentsSegment.code`), the segment worker (`ExecuteRunClosure0.code`), the fixups' trampoline
(`ExecuteRunClosure02.code`, whose labels the fixups' jump table reaches), `roSecs`, `place_value`'s
pools, `srSecs`, `popSecs`, `fmtSecs` and `linkSecs`. -/
def spec : X64ElfSpec where
  codeFns := [("libc", libc), (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code), (ExecuteMem.entryLabel, ExecuteMem.code),
    (SegmentsSegment.entryLabel, SegmentsSegment.code),
    (ExecuteRunClosure0.entryLabel, ExecuteRunClosure0.code),
    (ExecuteRunClosure02.entryLabel, ExecuteRunClosure02.code)]
  rodataSecs := staticSecs ++ roSecs.map (fun s ↦ (s.1, List.replicate s.2 0)) ++
    (placeValueRoLabels.map (fun s ↦ (s.1, List.replicate s.2 0)) ++
      srSecs.map (fun s ↦ (s.1, List.replicate s.2 0)) ++
      popSecs.map (fun s ↦ (s.1, List.replicate s.2 0)) ++
      fmtSecs.map (fun s ↦ (s.1, List.replicate s.2 0)) ++
      linkSecs.map fun s ↦ (s.1, List.replicate s.2 0))
  gotSyms := []
  hiddenSyms := []

/-- The functions at `0x100000` to `0x400000` (`ExecuteMem.code` the last of these), `walk::<Segment>`
at `0x480000`, the segment worker at `0x500000` and the fixups' trampoline at `0x580000`, every
instruction, alignment and no-op 4 bytes; the sections at `roAddr`, `place_value`'s pools at
`pvAddr`, `srSecs` at `srAddr`, `popSecs` at `popAddr`, `fmtSecs` at
`fmtAddr`, `linkSecs` at `linkAddr`; `LibcWitness.lay`'s GOT, and `__errno_location`'s
slot after it. -/
def lay : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000, 0x300000, 0x400000, 0x480000, 0x500000, 0x580000]
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := [0x8000, 0x8800, 0x9800] ++ (List.range roSecs.length).map roAddr ++
    ((List.range placeValueRoLabels.length).map pvAddr ++ (List.range srSecs.length).map srAddr ++
      (List.range popSecs.length).map popAddr ++ (List.range fmtSecs.length).map fmtAddr ++
      (List.range linkSecs.length).map linkAddr)
  gotAddrs := (runtimeSyms.zipIdx.map fun (l, j) ↦ (l, gotW.toNat + 8 * j)) ++
    [("__errno_location", gotW.toNat + 8 * runtimeSyms.length)]

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
