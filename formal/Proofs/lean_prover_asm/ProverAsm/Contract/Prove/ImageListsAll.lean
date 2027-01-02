module

public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Contract.Prove.ImageObjectsAll
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.GPowersSite
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ImageObjects
public meta import ProverAsm.Contract.Prove.ImageObjectsAll

/-!
# The objects of the assembly that the entries read, with all that the proofs of the build ask

`proveImage` (`ImageLists.lean`) lists what Prove reads by hand. It does not list all that the proofs ask: the build's
vtables whole, the constant of `g_pow`'s powers, and what `format_inner` reads. `proveImageAll` lists these too, with
each object that `scripts/image-gen.py` finds in the assembly (`ImageObjectsAll.lean`).

- `runImageAll`, `executeImageAll`, `proveOnlyAll`, `proveImageAll`: as `runImage`, `executeImage`, `proveOnly` and
  `proveImage`;
- `prove_sub_all`: `proveImageAll` lists each object of `proveImage`. So a fact of the larger image gives the fact of
  the smaller one (`LoadedImage.mono`). The converse is false.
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

/-- **The vtables of the Keccak reduction's jobs, whole**: `from_committed`'s (`fromCommittedVtables`), and those of the layers and of the opening. -/
def keccakVtableReads : List (Label × Nat) :=
  ["2", "7", "8", "9", "10", "12", "13", "14", "15", "16", "17", "18", "19"].map fun n ↦ (".Lanon.1c3fde9392cb6b7d548c96c127253740." ++ n, vtableCall + 8)

/-- **The vtables of the jobs of `rows`, the bus, the table sumcheck and WHIR, whole.** The contracts ask that each does not wrap around and is off what the call writes; the pool reads only
their `call` words, which are in `slots`. -/
def jobVtableReads : List (Label × Nat) :=
  (Commit.X64.rowsVtables ++ Bus.X64.gkrVtables ++ Bus.X64.tableVtables ++ Bus.X64.balanceVtables ++ TranscriptTier.grindVtables ++ Whir.X64.whirVtables ++ Whir.X64.openVtables).map fun v ↦ (v.1, vtableCall + 8)

/-- **What the proving stages read beside it**: `proveOnly`, with the objects of the assembly, the build's vtables and the later jobs' whole
(`buildVtables`, `jobVtableReads`, `keccakVtableReads`) and the constant of `g_pow`'s powers. -/
def proveOnlyAll : Image where
  tables := ProverAsm.Contract.Commit.Merkle.absorbTables ++ Commit.X64.transformTables ++ Commit.X64.standardTables ++
    Commit.X64.oodTables ++ Keccak.firstNonceTables ++ Keccak.linearTables ++ Build.X64.buildTables ++
    Build.X64.blockLanesTables ++ Build.X64.runRodata ++ Build.X64.keccakPaddingTables ++ Build.X64.tableFillTables ++
    Bus.layoutConsts ++ Bus.squareRodata ++ Bus.stateDerivedRodata ++ Bus.flushesRodata ++ Bus.flushesArithRodata ++
    Bus.tablesRodata ++ Bus.balanceRodata ++ Bus.tableRodata ++ Whir.X64.openTables ++ Whir.X64.calleeTables ++
    Whir.X64.foldRowsTables ++ proveAllTables ++ layoutExtra.tables ++ gPowersTables
  parts := layoutExtra.parts ++ proveAllParts
  reads := commitVtableReads ++ (layoutExtra.reads ++ (ProverAsm.Contract.Layout.buildVtables ++ (jobVtableReads ++ keccakVtableReads)))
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

/-- What Execute reads, Prove reads too. -/
theorem execute_sub_proveAll : executeImageAll.Sub proveImageAll := Image.sub_add_left _ _

/-! ## The smaller image -/

theorem Image.Sub.trans {I J K : Image} (h : I.Sub J) (h' : J.Sub K) : I.Sub K where
  tables _ hx := h'.tables (h.tables hx)
  parts _ hx := h'.parts (h.parts hx)
  reads _ hx := h'.reads (h.reads hx)
  aligns _ hx := h'.aligns (h.aligns hx)
  slots _ hx := h'.slots (h.slots hx)
  jumps _ hx := h'.jumps (h.jumps hx)
  got _ hx := h'.got (h.got hx)
  weak _ hx := h'.weak (h.weak hx)
  tls _ hx := h'.tls (h.tls hx)
  statics _ hx := h'.statics (h.statics hx)
  onces _ hx := h'.onces (h.onces hx)
  locals _ hx := h'.locals (h.locals hx)
  groups _ hx := h'.groups (h.groups hx)

/-- The parts of two sums. -/
theorem Image.Sub.add {I J I' J' : Image} (h : I.Sub I') (h' : J.Sub J') : (I.add J).Sub (I'.add J') where
  tables := append_sub h.tables h'.tables
  parts := append_sub h.parts h'.parts
  reads := append_sub h.reads h'.reads
  aligns := append_sub h.aligns h'.aligns
  slots := append_sub h.slots h'.slots
  jumps := append_sub h.jumps h'.jumps
  got := append_sub h.got h'.got
  weak := append_sub h.weak h'.weak
  tls := append_sub h.tls h'.tls
  statics := append_sub h.statics h'.statics
  onces := append_sub h.onces h'.onces
  locals := append_sub h.locals h'.locals
  groups := append_sub h.groups h'.groups

theorem runTables_all : ∀ t ∈ runTables, t ∈ runAllTables := by heavy_decide

theorem runAligns_all : ∀ a ∈ runAligns, a ∈ runAllAligns := by heavy_decide

theorem runJumps_all : ∀ j ∈ runJumps, j ∈ runAllJumps := by heavy_decide

theorem proveTables_all : ∀ t ∈ proveTables, t ∈ proveAllTables := by heavy_decide

theorem proveAligns_all : ∀ a ∈ proveAligns, a ∈ proveAllAligns := by heavy_decide

theorem proveJumps_all : ∀ j ∈ proveJumps, j ∈ proveAllJumps := by heavy_decide

theorem run_sub_all : runImage.Sub runImageAll where
  tables := append_sub (List.Subset.refl _) runTables_all
  parts := List.nil_subset _
  reads := List.nil_subset _
  aligns := runAligns_all
  slots := List.subset_append_left _ _
  jumps := append_sub (List.Subset.refl _) runJumps_all
  got := List.nil_subset _
  weak := List.nil_subset _
  tls := List.nil_subset _
  statics := List.Subset.refl _
  onces := List.Subset.refl _
  locals := List.nil_subset _
  groups := List.nil_subset _

theorem proveOnly_sub_all : proveOnly.Sub proveOnlyAll where
  tables t ht := by
    unfold proveOnly at ht
    unfold proveOnlyAll
    simp only [List.mem_append] at ht ⊢
    rcases ht with (h | h) | h
    · simp only [h, true_or]
    · simp only [proveTables_all t h, true_or, or_true]
    · simp only [h, true_or, or_true]
  parts := List.subset_append_left _ _
  reads := append_sub (List.Subset.refl _) (List.subset_append_left _ _)
  aligns := fun _ h ↦ List.mem_append_left _ (append_sub proveAligns_all (List.Subset.refl _) h)
  slots s hs := by
    unfold proveOnly at hs
    unfold proveOnlyAll
    simp only [List.mem_append] at hs ⊢
    rcases hs with ((h | h) | h) | h
    · simp only [h, true_or]
    · simp only [h, true_or, or_true]
    · simp only [h, true_or, or_true]
    · exact .inr h
  jumps := proveJumps_all
  got := List.nil_subset _
  weak := List.nil_subset _
  tls := List.Subset.refl _
  statics := List.nil_subset _
  onces := List.nil_subset _
  locals := List.nil_subset _
  groups := List.Subset.refl _

/-- **`proveImageAll` lists each object of `proveImage`.** -/
theorem prove_sub_all : proveImage.Sub proveImageAll :=
  ((Image.Sub.add ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩ run_sub_all)).add proveOnly_sub_all

/-- **What `layout_of` and its callees read, Prove reads.** -/
theorem layout_sub_proveAll : layoutImage.Sub proveImageAll := layout_sub_prove.trans prove_sub_all

end

#guard_axioms execute_sub_proveAll
#guard_axioms prove_sub_all
#guard_axioms layout_sub_proveAll

end ProverAsm.Contract.Prove.EntryImage
