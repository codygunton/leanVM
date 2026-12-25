module

public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.Rodata

/-!
# What the relative words of the image's tables name

Every 4-byte word `.rel32 l` of a table of `proverRelro` names a label of the ingested code (a relative jump
table's entries) or a read-only table (the hints' names' offsets): `rel32_defined`. The linked host resolves
both (`X64ElfLayout.rel32_near`, `Elf/X64/Rel32.lean`).

A label is found in its function's code in a window of a few directives, so that each kernel check reads
little of it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)

@[expose] public section

/-- The label `l` is one of an ingested function's. -/
def InCode (l : Label) : Prop := ∃ f ∈ proverFunctions, Kraken.Directive.label l ∈ f.2

/-- The `i`th function of a list of `proverDirs` is ingested. -/
theorem fn_mem {d : List (String × Program)} (hd : d ∈ proverDirs) {i : Nat} (hi : i < d.length) :
    ∃ f ∈ proverFunctions, f.2 = d[i].2 :=
  ⟨d[i], List.mem_flatten.2 ⟨d, hd, List.getElem_mem hi⟩, rfl⟩

/-- By `isLabel`: `∈` on directives has no `Decidable` instance, their derived `BEq` having no `LawfulBEq`. -/
theorem inCode_of_row {F : Program} {w : Nat} {row : List (Label × Nat)}
    (hF : ∃ f ∈ proverFunctions, f.2 = F)
    (h : row.all (fun q ↦ ((F.drop q.2).take w).any (·.isLabel q.1)) = true) : ∀ q ∈ row, InCode q.1 := by
  obtain ⟨f, hf, rfl⟩ := hF
  intro q hq
  obtain ⟨d, hd, hl⟩ := List.any_eq_true.1 (List.all_eq_true.1 h q hq)
  obtain rfl := Kraken.Directive.isLabel_iff.1 hl
  exact ⟨f, hf, List.mem_of_mem_drop (List.mem_of_mem_take hd)⟩

/-! ## The jump tables' labels, by function -/

/-- The labels of `Isa.LinuxHashmapRandomKeys`'s relative words, each with a directive a little before it. -/
def linuxHashmapRandomKeysRow : List (Label × Nat) :=
  [(".LLinuxHashmapRandomKeys_8", 42), (".LLinuxHashmapRandomKeys_10", 164),
    (".LLinuxHashmapRandomKeys_12", 46), (".LLinuxHashmapRandomKeys_16", 51),
    (".LLinuxHashmapRandomKeys_19", 76), (".LLinuxHashmapRandomKeys_24", 106),
    (".LLinuxHashmapRandomKeys_26", 99)]

private theorem linuxHashmapRandomKeysRow_ok : ∀ q ∈ linuxHashmapRandomKeysRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code) (w := 7)
    (fn_mem (d := isaFns) (List.mem_of_getElem? (i := 4) rfl) (i := 25) (by decide))
    (by decide +kernel)

/-- The labels of `Verifier.LayoutValueColumn`'s relative words, each with a directive a little before it. -/
def layoutValueColumnRow : List (Label × Nat) :=
  [(".LLayoutValueColumn_5", 24), (".LLayoutValueColumn_9", 74), (".LLayoutValueColumn_14", 42),
    (".LLayoutValueColumn_17", 58), (".LLayoutValueColumn_20", 66), (".LLayoutValueColumn_23", 34),
    (".LLayoutValueColumn_26", 50), (".LLayoutValueColumn_29", 88)]

private theorem layoutValueColumnRow_ok : ∀ q ∈ layoutValueColumnRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Verifier.LayoutValueColumn.code) (w := 5)
    (fn_mem (d := verifierFns) (List.mem_of_getElem? (i := 13) rfl) (i := 52) (by decide))
    (by decide +kernel)

/-- The labels of `Isa.IsaRHintHashMap`'s relative words, each with a directive a little before it. -/
def isaRHintHashMapRow : List (Label × Nat) :=
  [(".LIsaRHintHashMap_8", 54), (".LIsaRHintHashMap_9", 70), (".LIsaRHintHashMap_11", 61)]

private theorem isaRHintHashMapRow_ok : ∀ q ∈ isaRHintHashMapRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Isa.IsaRHintHashMap.code) (w := 8)
    (fn_mem (d := isaFns) (List.mem_of_getElem? (i := 4) rfl) (i := 19) (by decide))
    (by decide +kernel)

/-- The labels of `Isa.IsaRHintRHint`'s relative words, each with a directive a little before it. -/
def isaRHintRHintRow : List (Label × Nat) :=
  [(".LIsaRHintRHint_1", 11), (".LIsaRHintRHint_2", 4), (".LIsaRHintRHint_3", 6)]

private theorem isaRHintRHintRow_ok : ∀ q ∈ isaRHintRHintRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Isa.IsaRHintRHint.code) (w := 5)
    (fn_mem (d := isaFns) (List.mem_of_getElem? (i := 4) rfl) (i := 23) (by decide))
    (by decide +kernel)

/-- The labels of `Isa.ProgramNew`'s relative words, each with a directive a little before it. -/
def programNewRow : List (Label × Nat) :=
  [(".LProgramNew_19", 120), (".LProgramNew_27", 163), (".LProgramNew_34", 203),
    (".LProgramNew_39", 241), (".LProgramNew_46", 288), (".LProgramNew_53", 328),
    (".LProgramNew_102", 637), (".LProgramNew_104", 644), (".LProgramNew_121", 699),
    (".LProgramNew_126", 765)]

private theorem programNewRow_ok : ∀ q ∈ programNewRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Isa.ProgramNew.code) (w := 5)
    (fn_mem (d := isaFns) (List.mem_of_getElem? (i := 4) rfl) (i := 30) (by decide))
    (by decide +kernel)

/-- The labels of `Prove.LeanvmProverPinDecodeHint`'s relative words, each with a directive a little before it. -/
def leanvmProverPinDecodeHintRow : List (Label × Nat) :=
  [(".LLeanvmProverPinDecodeHint_2", 15), (".LLeanvmProverPinDecodeHint_4", 25),
    (".LLeanvmProverPinDecodeHint_6", 35), (".LLeanvmProverPinDecodeHint_10", 48),
    (".LLeanvmProverPinDecodeHint_19", 99), (".LLeanvmProverPinDecodeHint_29", 141),
    (".LLeanvmProverPinDecodeHint_35", 163), (".LLeanvmProverPinDecodeHint_37", 173),
    (".LLeanvmProverPinDecodeHint_41", 196), (".LLeanvmProverPinDecodeHint_43", 206),
    (".LLeanvmProverPinDecodeHint_49", 240), (".LLeanvmProverPinDecodeHint_54", 264),
    (".LLeanvmProverPinDecodeHint_64", 297), (".LLeanvmProverPinDecodeHint_66", 316),
    (".LLeanvmProverPinDecodeHint_70", 334), (".LLeanvmProverPinDecodeHint_77", 372),
    (".LLeanvmProverPinDecodeHint_81", 388), (".LLeanvmProverPinDecodeHint_110", 511),
    (".LLeanvmProverPinDecodeHint_116", 540)]

private theorem leanvmProverPinDecodeHintRow_ok : ∀ q ∈ leanvmProverPinDecodeHintRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code) (w := 6)
    (fn_mem (d := proveFns) (List.mem_of_getElem? (i := 9) rfl) (i := 6) (by decide))
    (by decide +kernel)

/-- The labels of `Isa.IsaCompiledProgramCompiledProgram`'s relative words, each with a directive a little before it. -/
def isaCompiledProgramCompiledProgramRow : List (Label × Nat) :=
  [(".LIsaCompiledProgramCompiledProgram_10", 60), (".LIsaCompiledProgramCompiledProgram_11", 76),
    (".LIsaCompiledProgramCompiledProgram_13", 67)]

private theorem isaCompiledProgramCompiledProgramRow_ok : ∀ q ∈ isaCompiledProgramCompiledProgramRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code) (w := 8)
    (fn_mem (d := isaFns) (List.mem_of_getElem? (i := 4) rfl) (i := 15) (by decide))
    (by decide +kernel)

/-- The labels of `Prove.LeanvmProverPinDecodeOp`'s relative words, each with a directive a little before it. -/
def leanvmProverPinDecodeOpRow : List (Label × Nat) :=
  [(".LLeanvmProverPinDecodeOp_2", 99), (".LLeanvmProverPinDecodeOp_8", 12),
    (".LLeanvmProverPinDecodeOp_10", 76), (".LLeanvmProverPinDecodeOp_15", 28),
    (".LLeanvmProverPinDecodeOp_18", 42), (".LLeanvmProverPinDecodeOp_20", 57)]

private theorem leanvmProverPinDecodeOpRow_ok : ∀ q ∈ leanvmProverPinDecodeOpRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code) (w := 6)
    (fn_mem (d := proveFns) (List.mem_of_getElem? (i := 9) rfl) (i := 7) (by decide))
    (by decide +kernel)

/-- The labels of `KeccakGkr.SkipClmulSkipBlockClosure1`'s relative words, each with a directive a little before it. -/
def skipClmulSkipBlockClosure1Row : List (Label × Nat) :=
  [(".LSkipClmulSkipBlockClosure1_120", 1420), (".LSkipClmulSkipBlockClosure1_121", 1399),
    (".LSkipClmulSkipBlockClosure1_122", 1378), (".LSkipClmulSkipBlockClosure1_124", 1461),
    (".LSkipClmulSkipBlockClosure1_138", 1794), (".LSkipClmulSkipBlockClosure1_139", 1775),
    (".LSkipClmulSkipBlockClosure1_141", 1812), (".LSkipClmulSkipBlockClosure1_142", 1761)]

private theorem skipClmulSkipBlockClosure1Row_ok : ∀ q ∈ skipClmulSkipBlockClosure1Row, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code) (w := 21)
    (fn_mem (d := keccakGkrFns) (List.mem_of_getElem? (i := 6) rfl) (i := 46) (by decide))
    (by decide +kernel)

/-- The labels of `Prove.LeanvmProverProve`'s relative words, each with a directive a little before it. -/
def leanvmProverProveRow : List (Label × Nat) :=
  [(".LLeanvmProverProve_26", 85), (".LLeanvmProverProve_48", 167),
    (".LLeanvmProverProve_49", 170), (".LLeanvmProverProve_50", 164),
    (".LLeanvmProverProve_51", 173)]

private theorem leanvmProverProveRow_ok : ∀ q ∈ leanvmProverProveRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Prove.LeanvmProverProve.code) (w := 8)
    (fn_mem (d := proveFns) (List.mem_of_getElem? (i := 9) rfl) (i := 10) (by decide))
    (by decide +kernel)

/-- The labels of `Bus.LeafPushTerms`'s relative words, each with a directive a little before it. -/
def leafPushTermsRow : List (Label × Nat) :=
  [(".LLeafPushTerms_1", 125), (".LLeafPushTerms_2", 53), (".LLeafPushTerms_3", 89),
    (".LLeafPushTerms_4", 50), (".LLeafPushTerms_7", 130), (".LLeafPushTerms_8", 152),
    (".LLeafPushTerms_11", 15)]

private theorem leafPushTermsRow_ok : ∀ q ∈ leafPushTermsRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Bus.LeafPushTerms.code) (w := 5)
    (fn_mem (d := busFns) (List.mem_of_getElem? (i := 0) rfl) (i := 74) (by decide))
    (by decide +kernel)

/-- The labels of `Bus.LeafAccumulateForm`'s relative words, each with a directive a little before it. -/
def leafAccumulateFormRow : List (Label × Nat) :=
  [(".LLeafAccumulateForm_1", 106), (".LLeafAccumulateForm_4", 181),
    (".LLeafAccumulateForm_5", 48), (".LLeafAccumulateForm_8", 13),
    (".LLeafAccumulateForm_11", 152), (".LLeafAccumulateForm_14", 64)]

private theorem leafAccumulateFormRow_ok : ∀ q ∈ leafAccumulateFormRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Bus.LeafAccumulateForm.code) (w := 6)
    (fn_mem (d := busFns) (List.mem_of_getElem? (i := 0) rfl) (i := 41) (by decide))
    (by decide +kernel)

/-- The labels of `Witness.LayoutOffsetCoords`'s relative words, each with a directive a little before it. -/
def layoutOffsetCoordsRow : List (Label × Nat) :=
  [(".LLayoutOffsetCoords_3", 57), (".LLayoutOffsetCoords_5", 27), (".LLayoutOffsetCoords_6", 50),
    (".LLayoutOffsetCoords_7", 54), (".LLayoutOffsetCoords_8", 61)]

private theorem layoutOffsetCoordsRow_ok : ∀ q ∈ layoutOffsetCoordsRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Witness.LayoutOffsetCoords.code) (w := 6)
    (fn_mem (d := witnessFns) (List.mem_of_getElem? (i := 15) rfl) (i := 17) (by decide))
    (by decide +kernel)

/-- The labels of `Execute.ExecuteMem`'s relative words, each with a directive a little before it. -/
def executeMemRow : List (Label × Nat) :=
  [(".LExecuteMem_28", 266), (".LExecuteMem_29", 274), (".LExecuteMem_36", 308),
    (".LExecuteMem_43", 339), (".LExecuteMem_50", 370), (".LExecuteMem_63", 441),
    (".LExecuteMem_71", 479), (".LExecuteMem_79", 512), (".LExecuteMem_83", 529),
    (".LExecuteMem_93", 592), (".LExecuteMem_100", 623), (".LExecuteMem_128", 773),
    (".LExecuteMem_146", 887), (".LExecuteMem_154", 922), (".LExecuteMem_176", 1048),
    (".LExecuteMem_183", 1079), (".LExecuteMem_405", 2433), (".LExecuteMem_548", 3267),
    (".LExecuteMem_567", 3364), (".LExecuteMem_584", 3466), (".LExecuteMem_586", 3473),
    (".LExecuteMem_595", 3565)]

private theorem executeMemRow_ok : ∀ q ∈ executeMemRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Execute.ExecuteMem.code) (w := 30)
    (fn_mem (d := executeFns) (List.mem_of_getElem? (i := 2) rfl) (i := 16) (by decide))
    (by decide +kernel)

/-- The labels of `Execute.ExecuteRunClosure02`'s relative words, each with a directive a little before it. -/
def executeRunClosure02Row : List (Label × Nat) :=
  [(".LExecuteRunClosure02_19", 142), (".LExecuteRunClosure02_25", 226),
    (".LExecuteRunClosure02_29", 188), (".LExecuteRunClosure02_36", 203),
    (".LExecuteRunClosure02_40", 165), (".LExecuteRunClosure02_44", 251)]

private theorem executeRunClosure02Row_ok : ∀ q ∈ executeRunClosure02Row, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Execute.ExecuteRunClosure02.code) (w := 9)
    (fn_mem (d := executeFns) (List.mem_of_getElem? (i := 2) rfl) (i := 28) (by decide))
    (by decide +kernel)

/-- The labels of `Execute.SegmentsSegment`'s relative words, each with a directive a little before it. -/
def segmentsSegmentRow : List (Label × Nat) :=
  [(".LSegmentsSegment_32", 264), (".LSegmentsSegment_38", 305), (".LSegmentsSegment_45", 342),
    (".LSegmentsSegment_52", 379), (".LSegmentsSegment_60", 418), (".LSegmentsSegment_68", 462),
    (".LSegmentsSegment_76", 502), (".LSegmentsSegment_77", 507), (".LSegmentsSegment_87", 552),
    (".LSegmentsSegment_92", 577), (".LSegmentsSegment_125", 751), (".LSegmentsSegment_132", 794),
    (".LSegmentsSegment_138", 834), (".LSegmentsSegment_146", 877),
    (".LSegmentsSegment_173", 1026), (".LSegmentsSegment_180", 1063),
    (".LSegmentsSegment_809", 4467), (".LSegmentsSegment_829", 4558),
    (".LSegmentsSegment_838", 4605), (".LSegmentsSegment_845", 4643),
    (".LSegmentsSegment_855", 4734)]

private theorem segmentsSegmentRow_ok : ∀ q ∈ segmentsSegmentRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Execute.SegmentsSegment.code) (w := 58)
    (fn_mem (d := executeFns) (List.mem_of_getElem? (i := 2) rfl) (i := 66) (by decide))
    (by decide +kernel)

/-- The labels of `Ntt.RunClosure0`'s relative words, each with a directive a little before it. -/
def runClosure0Row : List (Label × Nat) :=
  [(".LRunClosure0_20", 175), (".LRunClosure0_55", 446), (".LRunClosure0_56", 448)]

private theorem runClosure0Row_ok : ∀ q ∈ runClosure0Row, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Ntt.RunClosure0.code) (w := 16)
    (fn_mem (d := nttFns) (List.mem_of_getElem? (i := 7) rfl) (i := 19) (by decide))
    (by decide +kernel)

/-- The labels of `Whir.ProjectClosure0`'s relative words, each with a directive a little before it. -/
def projectClosure0Row : List (Label × Nat) :=
  [(".LProjectClosure0_61", 398), (".LProjectClosure0_109", 1284), (".LProjectClosure0_159", 1946),
    (".LProjectClosure0_209", 2608)]

private theorem projectClosure0Row_ok : ∀ q ∈ projectClosure0Row, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Whir.ProjectClosure0.code) (w := 40)
    (fn_mem (d := whirFns) (List.mem_of_getElem? (i := 14) rfl) (i := 38) (by decide))
    (by decide +kernel)

/-- The labels of `Runtime.FsExists`'s relative words. -/
def fsExistsRow : List (Label × Nat) := List.map (·, 0)
  [".LFsExists_2", ".LFsExists_3", ".LFsExists_4", ".LFsExists_5"]

private theorem fsExistsRow_ok : ∀ q ∈ fsExistsRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Runtime.FsExists.code) (w := 400)
    (fn_mem (d := runtimeFns) (List.mem_of_getElem? (i := 10) rfl) (i := 27) (by decide))
    (by decide +kernel)

/-- The labels of `Runtime.FmtPad`'s relative words. -/
def fmtPadRow : List (Label × Nat) := List.map (·, 0)
  [".LFmtPad_30", ".LFmtPad_31", ".LFmtPad_32"]

private theorem fmtPadRow_ok : ∀ q ∈ fmtPadRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Runtime.FmtPad.code) (w := 400)
    (fn_mem (d := runtimeFns) (List.mem_of_getElem? (i := 10) rfl) (i := 17) (by decide))
    (by decide +kernel)

/-- The labels of `Runtime.FmtPadIntegral`'s relative words. -/
def fmtPadIntegralRow : List (Label × Nat) := List.map (·, 0)
  [".LFmtPadIntegral_12", ".LFmtPadIntegral_20", ".LFmtPadIntegral_21"]

private theorem fmtPadIntegralRow_ok : ∀ q ∈ fmtPadIntegralRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Runtime.FmtPadIntegral.code) (w := 400)
    (fn_mem (d := runtimeFns) (List.mem_of_getElem? (i := 10) rfl) (i := 18) (by decide))
    (by decide +kernel)

/-- The labels of `Runtime.PathComponentEq`'s relative words. -/
def pathComponentEqRow : List (Label × Nat) := List.map (·, 0)
  [".LPathComponentEq_3", ".LPathComponentEq_11", ".LPathComponentEq_12"]

private theorem pathComponentEqRow_ok : ∀ q ∈ pathComponentEqRow, InCode q.1 :=
  inCode_of_row (F := ProverX64V3Clmul.Runtime.PathComponentEq.code) (w := 400)
    (fn_mem (d := runtimeFns) (List.mem_of_getElem? (i := 10) rfl) (i := 37) (by decide))
    (by decide +kernel)

/-! ## Every relative word -/

/-- `proverRelro0`'s rows: the labels of its 29 jump tables' functions, none for its other tables. -/
def jtRows : List (List (Label × Nat)) :=
  [fsExistsRow, linuxHashmapRandomKeysRow, linuxHashmapRandomKeysRow, layoutValueColumnRow,
    isaRHintHashMapRow, isaRHintRHintRow, programNewRow, programNewRow, leanvmProverPinDecodeHintRow,
    leanvmProverPinDecodeHintRow, isaCompiledProgramCompiledProgramRow, leanvmProverPinDecodeOpRow,
    skipClmulSkipBlockClosure1Row, skipClmulSkipBlockClosure1Row, leanvmProverProveRow,
    leafPushTermsRow, leafAccumulateFormRow, layoutOffsetCoordsRow, executeMemRow, executeMemRow,
    executeMemRow, executeRunClosure02Row, segmentsSegmentRow, segmentsSegmentRow, runClosure0Row,
    projectClosure0Row, fmtPadRow, fmtPadIntegralRow, pathComponentEqRow, [], [], []]

private theorem row_cons {r : List (Label × Nat)} {rs : List (List (Label × Nat))}
    (h : ∀ q ∈ r, InCode q.1) (hs : ∀ r ∈ rs, ∀ q ∈ r, InCode q.1) :
    ∀ r' ∈ r :: rs, ∀ q ∈ r', InCode q.1 :=
  List.forall_mem_cons.2 ⟨h, hs⟩

private theorem nil_ok : ∀ q ∈ ([] : List (Label × Nat)), InCode q.1 :=
  fun _ h ↦ absurd h List.not_mem_nil

private theorem jtRows_ok : ∀ r ∈ jtRows, ∀ q ∈ r, InCode q.1 := by
  unfold jtRows
  exact
    row_cons fsExistsRow_ok <|
    row_cons linuxHashmapRandomKeysRow_ok <|
    row_cons linuxHashmapRandomKeysRow_ok <|
    row_cons layoutValueColumnRow_ok <|
    row_cons isaRHintHashMapRow_ok <|
    row_cons isaRHintRHintRow_ok <|
    row_cons programNewRow_ok <|
    row_cons programNewRow_ok <|
    row_cons leanvmProverPinDecodeHintRow_ok <|
    row_cons leanvmProverPinDecodeHintRow_ok <|
    row_cons isaCompiledProgramCompiledProgramRow_ok <|
    row_cons leanvmProverPinDecodeOpRow_ok <|
    row_cons skipClmulSkipBlockClosure1Row_ok <|
    row_cons skipClmulSkipBlockClosure1Row_ok <|
    row_cons leanvmProverProveRow_ok <|
    row_cons leafPushTermsRow_ok <|
    row_cons leafAccumulateFormRow_ok <|
    row_cons layoutOffsetCoordsRow_ok <|
    row_cons executeMemRow_ok <|
    row_cons executeMemRow_ok <|
    row_cons executeMemRow_ok <|
    row_cons executeRunClosure02Row_ok <|
    row_cons segmentsSegmentRow_ok <|
    row_cons segmentsSegmentRow_ok <|
    row_cons runClosure0Row_ok <|
    row_cons projectClosure0Row_ok <|
    row_cons fmtPadRow_ok <|
    row_cons fmtPadIntegralRow_ok <|
    row_cons pathComponentEqRow_ok <|
    row_cons nil_ok <|
    row_cons nil_ok <|
    row_cons nil_ok <|
    fun _ h ↦ absurd h List.not_mem_nil

/-- The labels a table's relative words name. -/
def relTargets (items : List RelroItem) : List Label :=
  items.filterMap fun
    | .rel32 l => some l
    | _ => none

theorem mem_relTargets {l : Label} {items : List RelroItem} (h : RelroItem.rel32 l ∈ items) :
    l ∈ relTargets items :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

private theorem relro0_len : proverRelro0.length = jtRows.length := by decide +kernel

private theorem relro0_rows : ∀ p ∈ proverRelro0.zip jtRows, ∀ l ∈ relTargets p.1.2,
    l ∈ p.2.map (·.1) := by
  decide +kernel

private theorem relro0_inCode {t : Label × List RelroItem} (ht : t ∈ proverRelro0) {l : Label}
    (hl : RelroItem.rel32 l ∈ t.2) : InCode l := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  have hr : j < jtRows.length := Nat.lt_of_lt_of_eq hj relro0_len
  have hz : (proverRelro0[j], jtRows[j]) ∈ proverRelro0.zip jtRows :=
    List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hj, hr⟩, List.getElem_zip⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (relro0_rows _ hz l (mem_relTargets hl))
  exact jtRows_ok _ (List.getElem_mem hr) q hq

private theorem relroRest_targets :
    ∀ t ∈ proverRelro1 ++ proverRelro2 ++ proverRelro3 ++ proverRelro4, ∀ l ∈ relTargets t.2,
      l ∈ proverRelroTargets.map (·.1) := by
  decide +kernel

private theorem relroRest_rodata {t : Label × List RelroItem}
    (ht : t ∈ proverRelro1 ++ proverRelro2 ++ proverRelro3 ++ proverRelro4) {l : Label}
    (hl : RelroItem.rel32 l ∈ t.2) : ∃ r ∈ proverRodata, r.1 = l := by
  obtain ⟨r, hr, e⟩ := List.mem_map.1 (relroRest_targets t ht l (mem_relTargets hl))
  refine ⟨r, ?_, e⟩
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨proverRelroTargets, List.mem_of_getElem? (i := 37) rfl, hr⟩

/-- **What each relative word of the image names**: a label of the ingested code or a read-only table. -/
theorem rel32_defined {t : Label × List RelroItem} (ht : t ∈ proverRelro) {l : Label}
    (hl : RelroItem.rel32 l ∈ t.2) :
    (∃ f ∈ proverFunctions, Kraken.Directive.label l ∈ f.2) ∨ ∃ r ∈ proverRodata, r.1 = l := by
  rw [proverRelro, List.mem_flatten] at ht
  obtain ⟨L, hL, ht⟩ := ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl
  · exact .inl (relro0_inCode ht hl)
  · exact .inr (relroRest_rodata (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ht))) hl)
  · exact .inr (relroRest_rodata (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ht))) hl)
  · exact .inr (relroRest_rodata (List.mem_append_left _ (List.mem_append_right _ ht)) hl)
  · exact .inr (relroRest_rodata (List.mem_append_right _ ht) hl)

end

end ProverX64V3Clmul.Execute.ExecOnce
