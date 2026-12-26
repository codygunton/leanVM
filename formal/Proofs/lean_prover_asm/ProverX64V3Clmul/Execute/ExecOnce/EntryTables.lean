module

public import Bridge.ProverAsm.StatementX64.Image
public import ProverX64V3Clmul.Execute.ExecOnce.Statics

/-!
# The tables of the loaded image that `segments::run` and `execute_once` read

Each read-only object of `segRunImageRegions` and `execOnceRoRegions` as a table of the image the end
statements state (`Bridge/ProverAsm/StatementX64/Rodata.lean`): the constants of `proverRodata`, by their list
and their bytes; the vtables, the jump tables and hashbrown's empty table of `proverRelro`, by their place in
its list and their items.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-! ## Constants -/

/-- An entry of `proverConstants` is a table of `proverRodata`. -/
theorem mem_constants {t : Label × List UInt8} (h : t ∈ proverConstants) : t ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨proverConstants, List.mem_of_getElem? (i := 36) rfl, h⟩

/-- A table `standard` reads is a table of `proverRodata`. -/
theorem mem_standard {t : Label × List UInt8}
    (h : t ∈ ProverAsm.Statement.Commit.X64.standardTables) : t ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨ProverAsm.Statement.Commit.X64.standardTables, List.mem_of_getElem? (i := 27) rfl, h⟩

/-- **The key `DBG_PROF`** is a table of the image. -/
theorem dbgProfKey_mem : (dbgProfKeyLabel, dbgProfKey) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-- The "given twice" template is a table of the image. -/
theorem twiceTemplate_mem : (twiceTemplateLabel, twiceTemplateBytes) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-- `execute_once`'s constant `.LCPI475_0` is a table of the image. -/
theorem insertPool_mem : (insertPoolLabel, insertPoolBytes) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-- `Plan::new`'s constants are tables of the image. -/
theorem planPools_mem : ∀ p ∈ planPools, p ∈ proverRodata := by
  have h : ∀ p ∈ planPools, p ∈ proverConstants := by decide +kernel
  exact fun p hp ↦ mem_constants (h p hp)

/-- `walk::<Mem>`'s product's lookups. -/
theorem lcpi0_mem : (lcpi0Label, lcpi0Bytes) ∈ proverRodata := mem_constants (by decide +kernel)

theorem lcpi1_mem : (lcpi1Label, Field.Inv.spillBytes) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-- The hints' names' lengths. -/
def hintNameLens : List UInt8 := [12, 11, 5, 8, 8, 11, 12, 11, 8, 12, 15, 17, 10, 10, 7, 5]

theorem hintNames_mem : (hintNamesLabel, hintNameLens) ∈ proverRodata :=
  mem_constants (by decide +kernel)

private theorem lookups_list : ∀ l ∈ lookupLabels, (l, Field.Inv.spillBytes) ∈ proverConstants ∨
    (l, Field.Inv.spillBytes) ∈ ProverAsm.Statement.Commit.X64.standardPools := by
  decide +kernel

/-- The hints' callees' lookups (`F64::inv`'s, `.LCPI747_0`, among `standard`'s pools). -/
theorem lookup_mem {l : Label} (hl : l ∈ lookupLabels) : (l, Field.Inv.spillBytes) ∈ proverRodata := by
  rcases lookups_list l hl with h | h
  · exact mem_constants h
  · refine mem_standard ?_
    unfold ProverAsm.Statement.Commit.X64.standardTables
    exact List.mem_append_left _ h

/-- `FROBENIUS`. -/
theorem frob_mem :
    (Field.Inv.frobLabel, ProverAsm.Statement.Commit.X64.frobeniusBytes) ∈ proverRodata := by
  refine mem_standard ?_
  unfold ProverAsm.Statement.Commit.X64.standardTables ProverAsm.Statement.Commit.X64.frobeniusTables
  exact List.mem_append_right _ List.mem_cons_self

/-- `String`'s `fmt::Write` table, whole: `strWriteVtBytes` are its first 32 bytes. -/
def strWriteVtItems : List RelroItem :=
  [.sym stringDropLabel, .bytes [24, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0], .sym writeStrLabel,
    .sym "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write10write_char",
    .sym "_RNvYNtNtCsgFX3jaOk65H_5alloc6string6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_fmtB6_"]

/-- **The constants the error paths read** (`errConsts`) are tables of the image, not empty, but for `String`'s
`fmt::Write` table: that one is relocated (`strWriteVt_relro`). -/
theorem errConst_cases [Kraken.Labels] {t : Label × List UInt8} (ht : t ∈ errConsts) :
    (t ∈ proverRodata ∧ 0 < t.2.length) ∨ t = (strWriteVtLabel, strWriteVtBytes) := by
  simp only [errConsts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨mem_constants (by decide +kernel), Nat.zero_lt_succ _⟩
  · exact .inl ⟨mem_constants (by decide +kernel), Nat.zero_lt_succ _⟩
  · exact .inl ⟨mem_constants (by decide +kernel), Nat.zero_lt_succ _⟩
  · exact .inl ⟨mem_constants (by decide +kernel), Nat.zero_lt_succ _⟩
  · exact .inl ⟨mem_constants (by decide +kernel), Nat.zero_lt_succ _⟩
  · exact .inl ⟨mem_constants (by decide +kernel), Nat.lt_of_lt_of_eq (by decide) fmtDigits_length.symm⟩
  · exact .inr rfl

private theorem runRoData_list : ∀ t ∈ runRoData, t ∈ proverConstants ∧ 0 < t.2.length := by
  decide +kernel

/-- `segments::run`'s constant pools. -/
theorem runRoData_mem {t : Label × List UInt8} (ht : t ∈ runRoData) :
    t ∈ proverRodata ∧ 0 < t.2.length :=
  ⟨mem_constants (runRoData_list t ht).1, (runRoData_list t ht).2⟩

private theorem argsConsts_list : ∀ t ∈ SegRun.Args.argsConsts,
    t ∈ proverConstants ∧ t.2.length = 16 := by
  decide +kernel

/-- `Prediction::args`' constants. -/
theorem argsConst_mem {t : Label × List UInt8} (ht : t ∈ SegRun.Args.argsConsts) :
    t ∈ proverRodata ∧ t.2.length = 16 := by
  obtain ⟨h, hl⟩ := argsConsts_list t ht
  exact ⟨mem_constants h, hl⟩

/-- hashbrown's static empty group, sixteen `EMPTY` bytes. -/
theorem emptyGroup_mem :
    (SegRun.Args.emptyGroupLabel, List.replicate 16 (0xFF : UInt8)) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-- The seeds' `reserve_rehash`'s pool, sixteen `DELETED` bytes. -/
theorem seedsPool_mem :
    (SegRun.Args.seedsPoolLabel, List.replicate 16 (0x80 : UInt8)) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-- `Prediction::own`'s `LOW`. -/
theorem ownLow_mem : (SegRun.ownLowLabel, [0, 0, 1, 0]) ∈ proverRodata :=
  mem_constants (by decide +kernel)

private theorem segPools_list :
    ∀ t ∈ [(SegWalk.overPoolLabel, SegWalk.poolBytes), (SegWalk.linkPoolLabel, SegWalk.poolBytes)] ++
        (SegWalk.cachePools ++ SegWalk.segConsts),
      t ∈ proverConstants ∧ t.2.length = 16 := by
  decide +kernel

/-- The segment workers' pools but `Cell::UNWRITTEN`. -/
theorem segPool_mem {t : Label × List UInt8}
    (ht : t ∈ [(SegWalk.overPoolLabel, SegWalk.poolBytes), (SegWalk.linkPoolLabel, SegWalk.poolBytes)] ++
      (SegWalk.cachePools ++ SegWalk.segConsts)) : t ∈ proverRodata ∧ t.2.length = 16 := by
  obtain ⟨h, hl⟩ := segPools_list t ht
  exact ⟨mem_constants h, hl⟩

/-- `Cell::UNWRITTEN`, 32 zero bytes. -/
theorem unwritten_mem : (SegWalk.unwrittenLabel, List.replicate 32 (0 : UInt8)) ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  refine ⟨ProverAsm.Statement.Build.X64.unwrittenCellTables, List.mem_of_getElem? (i := 34) rfl, ?_⟩
  unfold ProverAsm.Statement.Build.X64.unwrittenCellTables
  exact List.mem_cons_self

/-! ## `KECCAK`'s handler's -/

/-- Keccak-f's round constants. -/
theorem rc_mem :
    (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  refine ⟨ProverAsm.Statement.Keccak.keccakFTables, List.mem_of_getElem? (i := 11) rfl, ?_⟩
  unfold ProverAsm.Statement.Keccak.keccakFTables
  exact List.mem_cons_self

/-- The absent cell's word, 24 zero bytes. -/
theorem zeroWord_mem : (zeroWordLabel, List.replicate 24 (0 : UInt8)) ∈ proverRodata :=
  mem_constants (by decide +kernel)

private theorem placeValue_list :
    ∀ t ∈ SegWalk.placeValueTables, t ∈ proverConstants ∧ 0 < t.2.length := by
  decide +kernel

/-- `isa::keccak::place_value`'s constant pools. -/
theorem placeValue_mem {t : Label × List UInt8} (ht : t ∈ SegWalk.placeValueTables) :
    t ∈ proverRodata ∧ 0 < t.2.length :=
  ⟨mem_constants (placeValue_list t ht).1, (placeValue_list t ht).2⟩

/-- A word's 8 bytes, little-endian. -/
def leWord8 (v : Nat) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

/-- `cell_parts`' table: each of `keccakCells`' 17 entries, its operand's index and its step. -/
def keccakCellBytes : List UInt8 :=
  ProverAsm.Model.Execute.keccakCells.flatMap fun q ↦ leWord8 q.1 ++ leWord8 q.2

theorem keccakCellBytes_length : keccakCellBytes.length = 272 := by decide +kernel

theorem cellParts_mem : (cellPartsLabel, keccakCellBytes) ∈ proverRodata :=
  mem_constants (by decide +kernel)

/-! ## Relocated tables -/

/-- The table at place `j` of the `i`th of `proverRelro`'s five lists is a table of `proverRelro`. -/
theorem mem_relro {i j : Nat} {L : List (Label × List RelroItem)} {t : Label × List RelroItem}
    (hL : [proverRelro0, proverRelro1, proverRelro2, proverRelro3, proverRelro4][i]? = some L)
    (ht : L[j]? = some t) : t ∈ proverRelro := by
  rw [proverRelro, List.mem_flatten]
  exact ⟨L, List.mem_of_getElem? hL, List.mem_of_getElem? ht⟩

/-- `String`'s `fmt::Write` table is a relocated table of the image. -/
theorem strWriteVt_relro : (strWriteVtLabel, strWriteVtItems) ∈ proverRelro :=
  mem_relro (i := 1) (j := 21) (L := proverRelro1) rfl rfl

/-- A closure's vtable's first 24 bytes: no drop, size `8`, alignment `8`. -/
def vtHead : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]

/-- A `dyn Fn` vtable's items: its head, `call_once`, `call_mut` and `call`. -/
def vtItems (once call : Label) : List RelroItem := [.bytes vtHead, .sym once, .sym call, .sym call]

/-- The segment worker's job's vtable. -/
theorem segWorkerVt_relro : (SegRun.segWorkerVt,
    vtItems ExecuteRunShim.entryLabel ExecuteRunClosure0.entryLabel) ∈ proverRelro :=
  mem_relro (i := 3) (j := 16) (L := proverRelro3) rfl rfl

/-- The fixups' job's vtable. -/
theorem fixVt_relro : (fixVt, vtItems finishFixupsCallOnce finishFixupsTrampoline) ∈ proverRelro :=
  mem_relro (i := 3) (j := 27) (L := proverRelro3) rfl rfl

/-- The count pass's job's vtable. -/
theorem cntVt_relro : (cntVt, vtItems finishCountsCallOnce finishCountsTrampoline) ∈ proverRelro :=
  mem_relro (i := 3) (j := 30) (L := proverRelro3) rfl rfl

/-- `RowSet::append`'s six dispatches' vtables. -/
theorem appendVts_relro {v : Label × RowKind} (hv : v ∈ appendVts) :
    (v.1, vtItems v.2.callOnce v.2.trampoline) ∈ proverRelro := by
  simp only [appendVts, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_relro (i := 4) (j := 8) (L := proverRelro4) rfl rfl
  · exact mem_relro (i := 4) (j := 9) (L := proverRelro4) rfl rfl
  · exact mem_relro (i := 4) (j := 5) (L := proverRelro4) rfl rfl
  · exact mem_relro (i := 3) (j := 31) (L := proverRelro3) rfl rfl
  · exact mem_relro (i := 4) (j := 0) (L := proverRelro4) rfl rfl
  · exact mem_relro (i := 4) (j := 1) (L := proverRelro4) rfl rfl

/-- `TABLE`'s closure's vtable, 40 bytes: `call_mut`, the closure, at `32`. -/
theorem tableVt_relro : ∃ once : Label,
    (vtableLabel, [RelroItem.bytes vtHead, .sym once, .sym tableClosureLabel]) ∈ proverRelro :=
  ⟨_, mem_relro (i := 4) (j := 21) (L := proverRelro4) rfl rfl⟩

/-- hashbrown's empty `RawTable`: the static empty group's address, then 24 zero bytes. -/
theorem emptyTable_relro : (SegRun.Args.emptyTableLabel,
    [RelroItem.sym SegRun.Args.emptyGroupLabel, .bytes (List.replicate 24 0)]) ∈ proverRelro :=
  mem_relro (i := 1) (j := 25) (L := proverRelro1) rfl rfl

/-- The hints' names' offsets, sixteen relative words. -/
theorem hintNamesRel_relro : ∃ items : List RelroItem,
    (hintNamesRelLabel, items) ∈ proverRelro ∧ (items.map RelroItem.size).sum = 64 :=
  ⟨_, mem_relro (i := 4) (j := 26) (L := proverRelro4) rfl rfl, rfl⟩

/-! ## Jump tables -/

/-- `walk::<Mem>`'s jump tables' targets, the ingested labels of `.LJTI484_<t>`'s entries. -/
def memJt : Nat → List Label
  | 0 =>
    [".LExecuteMem_50", ".LExecuteMem_28", ".LExecuteMem_28", ".LExecuteMem_28", ".LExecuteMem_28",
      ".LExecuteMem_128", ".LExecuteMem_154", ".LExecuteMem_100", ".LExecuteMem_183",
      ".LExecuteMem_71", ".LExecuteMem_176", ".LExecuteMem_43", ".LExecuteMem_63",
      ".LExecuteMem_146", ".LExecuteMem_36", ".LExecuteMem_83"]
  | 1 => [".LExecuteMem_29", ".LExecuteMem_405", ".LExecuteMem_79", ".LExecuteMem_93"]
  | _ => [".LExecuteMem_548", ".LExecuteMem_548", ".LExecuteMem_584", ".LExecuteMem_567",
      ".LExecuteMem_595", ".LExecuteMem_586"]

theorem memJt_length : ∀ t < 3, (memJt t).length = jtSize t := by decide +kernel

/-- Each target's directive in the walk's code is its label. -/
theorem memJt_code : ∀ t < 3, ∀ j < jtSize t,
    ExecuteMem.code[jtTarget t j]? = some (Kraken.Directive.label ((memJt t).getD j "")) := by
  decide +kernel

theorem memJt_relro : ∀ t < 3, (jtLabel t, (memJt t).map RelroItem.rel32) ∈ proverRelro
  | 0, _ => mem_relro (i := 0) (j := 18) (L := proverRelro0) rfl rfl
  | 1, _ => mem_relro (i := 0) (j := 19) (L := proverRelro0) rfl rfl
  | 2, _ => mem_relro (i := 0) (j := 20) (L := proverRelro0) rfl rfl
  | _ + 3, h => absurd h (by omega)

/-- The fixups' jump table. -/
theorem fixupsJT_relro : (fixupsJT, fixupsArms.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 21) (L := proverRelro0) rfl rfl

/-! ## `IN_TASK`'s `tls_index` and `bounded_dlog`'s `TABLE` -/

theorem inTaskTlsld_mem : inTaskTlsld ∈ tlsIndexSyms :=
  List.mem_of_getElem? (i := 0) rfl

/-- `TABLE` is one of the program's statics, 664 bytes. -/
theorem table_mem : ∃ t ∈ proverData, t.1 = tableLabel ∧
    (t.2.map RelroItem.size).sum = tableBytes := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
