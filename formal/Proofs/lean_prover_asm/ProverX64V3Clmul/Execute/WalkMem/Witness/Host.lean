module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostSecs
public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostLabels

/-!
# A host that places `walk::<Mem>`

`whost`: the `Host` that `mkX64Host` builds from `HostLayout`'s `spec` and `lay`: the witness's C
library, rustc's `memcpy` and `memset` (`LibcWitness.spec`), `ExecuteMem.code` at `0x400000`, the
segment worker (`ExecuteRunClosure0.code` at `0x500000`), `walk::<Segment>` (`SegmentsSegment.code`
at `0x480000`) and the read-only sections, section `j` at `roAddr j`. The runtime's GOT slots are
`LibcWitness.lay`'s.

The labels' addresses come from the layout (`host_ro`), never from evaluating it. The jump tables'
entries are offsets the layout fixes (`jtVal`, `segJtVal`); `HostJt` and `HostSegJt` check that
they reach their targets' labels, `HostGot` the GOT slots (`host_got`), each in a module of its own.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

/-- The layout passes `mkX64Host`'s checks, through `structuralOk_of_linear` (each section walked
once, no radix tree): its parts checked by the kernel in `HostSecs` and `HostLabels`. -/
theorem lay_structuralOk : lay.structuralOk spec = true :=
  structuralOk_of_linear spec lay (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (Nat.le_trans lay_flatLen (by decide)) lay_linearSecs lay_labels

/-- **The witness host.** It takes precedence over `LibcWitness.host` where both are imported. -/
instance (priority := high) whost : Host := mkX64Host spec lay lay_structuralOk

/-- `walk::<Mem>` is placed. -/
theorem host_placed : ∃ k, Placed ExecuteMem.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by decide)

/-- **Section `j`'s label is at `roAddr j`.** -/
theorem host_ro {j : Nat} (hj : j < roSecs.length) :
    addrOf roSecs[j].1 = BitVec.ofNat 64 (roAddr j) := by
  have hl : 3 + j < spec.rodataSecs.length := by
    simp only [spec, staticSecs, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    omega
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 (3 + j) hl
  have e1 : spec.rodataSecs[3 + j].1 = roSecs[j].1 := by
    simp only [spec]
    rw [List.getElem_append_left (by
      simp only [staticSecs, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega)]
    rw [List.getElem_append_right (by simp [staticSecs])]
    simp [staticSecs]
  have e2 : lay.rodataAddrs.getD (3 + j) 0 = roAddr j := by
    simp only [lay, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
        List.length_nil]
      omega)]
    rw [List.getElem?_append_right (by simp)]
    simp [hj]
  unfold addrOf
  rw [← e1, h, e2]
  rfl

/-- **A section's label is at its address in the layout.** -/
theorem host_sec {i : Nat} (hl : i < spec.rodataSecs.length) :
    addrOf spec.rodataSecs[i].1 = BitVec.ofNat 64 (lay.rodataAddrs.getD i 0) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 i hl
  unfold addrOf
  rw [h]
  rfl

/-- `place_value`'s pools (`placeValueRoLabels`), the sections after `roSecs`, at `pvAddr`. -/
theorem addr_pv0 : addrOf ".LCPI195_0" = BitVec.ofNat 64 (pvAddr 0) :=
  host_sec (i := 40) (by decide)
theorem addr_pv1 : addrOf ".LCPI195_1" = BitVec.ofNat 64 (pvAddr 1) :=
  host_sec (i := 41) (by decide)
theorem addr_pv2 : addrOf ".LCPI195_2" = BitVec.ofNat 64 (pvAddr 2) :=
  host_sec (i := 42) (by decide)
theorem addr_pv3 : addrOf ".LCPI195_3" = BitVec.ofNat 64 (pvAddr 3) :=
  host_sec (i := 43) (by decide)
theorem addr_pv4 : addrOf ".LCPI195_4" = BitVec.ofNat 64 (pvAddr 4) :=
  host_sec (i := 44) (by decide)
theorem addr_pv5 : addrOf ".LCPI195_5" = BitVec.ofNat 64 (pvAddr 5) :=
  host_sec (i := 45) (by decide)

theorem addr_jt {t : Nat} (ht : t < 3) : addrOf (jtLabel t) = BitVec.ofNat 64 (roAddr t) := by
  match t, ht with
  | 0, _ => exact host_ro (j := 0) (by decide)
  | 1, _ => exact host_ro (j := 1) (by decide)
  | 2, _ => exact host_ro (j := 2) (by decide)

theorem addr_names : addrOf hintNamesLabel = BitVec.ofNat 64 (roAddr 3) := host_ro (j := 3) (by decide)
theorem addr_namesRel : addrOf hintNamesRelLabel = BitVec.ofNat 64 (roAddr 4) :=
  host_ro (j := 4) (by decide)
theorem addr_lcpi0 : addrOf lcpi0Label = BitVec.ofNat 64 (roAddr 5) := host_ro (j := 5) (by decide)
theorem addr_lcpi1 : addrOf lcpi1Label = BitVec.ofNat 64 (roAddr 6) := host_ro (j := 6) (by decide)
theorem addr_cellParts : addrOf cellPartsLabel = BitVec.ofNat 64 (roAddr 7) :=
  host_ro (j := 7) (by decide)
theorem addr_rc : addrOf ProverAsm.Statement.Keccak.rcLabel = BitVec.ofNat 64 (roAddr 8) :=
  host_ro (j := 8) (by decide)
theorem addr_zeroWord : addrOf zeroWordLabel = BitVec.ofNat 64 (roAddr 9) :=
  host_ro (j := 9) (by decide)
theorem addr_frob : addrOf Field.Inv.frobLabel = BitVec.ofNat 64 (roAddr 17) :=
  host_ro (j := 17) (by decide)
theorem addr_vtable : addrOf vtableLabel = BitVec.ofNat 64 (roAddr 18) :=
  host_ro (j := 18) (by decide)
theorem addr_table : addrOf tableLabel = BitVec.ofNat 64 (roAddr 19) := host_ro (j := 19) (by decide)
theorem addr_unknownFn : addrOf unknownFnLabel = BitVec.ofNat 64 (roAddr 20) :=
  host_ro (j := 20) (by decide)
theorem addr_lineTemplate : addrOf lineTemplateLabel = BitVec.ofNat 64 (roAddr 21) :=
  host_ro (j := 21) (by decide)

/-- The hints' callees' lookups are sections `10` to `16`. -/
theorem addr_lookup {l : Label} (hl : l ∈ lookupLabels) :
    ∃ i < 7, addrOf l = BitVec.ofNat 64 (roAddr (10 + i)) := by
  simp only [lookupLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, host_ro (j := 10) (by decide)⟩
  · exact ⟨1, by decide, host_ro (j := 11) (by decide)⟩
  · exact ⟨2, by decide, host_ro (j := 12) (by decide)⟩
  · exact ⟨3, by decide, host_ro (j := 13) (by decide)⟩
  · exact ⟨4, by decide, host_ro (j := 14) (by decide)⟩
  · exact ⟨5, by decide, host_ro (j := 15) (by decide)⟩
  · exact ⟨6, by decide, host_ro (j := 16) (by decide)⟩

/-! ## The jump tables -/

/-- The targets' labels (`.LBB484_<n>`, ingested as `.LExecuteMem_<n>`), as `.LJTI484_<t>` lists
them; literal strings, so the kernel compares them without printing a number. -/
def jtTgtL : Nat → List Label
  | 0 =>
    [".LExecuteMem_50", ".LExecuteMem_28", ".LExecuteMem_28", ".LExecuteMem_28", ".LExecuteMem_28",
      ".LExecuteMem_128", ".LExecuteMem_154", ".LExecuteMem_100", ".LExecuteMem_183",
      ".LExecuteMem_71", ".LExecuteMem_176", ".LExecuteMem_43", ".LExecuteMem_63",
      ".LExecuteMem_146", ".LExecuteMem_36", ".LExecuteMem_83"]
  | 1 => [".LExecuteMem_29", ".LExecuteMem_405", ".LExecuteMem_79", ".LExecuteMem_93"]
  | _ => [".LExecuteMem_548", ".LExecuteMem_548", ".LExecuteMem_584", ".LExecuteMem_567",
      ".LExecuteMem_595", ".LExecuteMem_586"]

/-- Table `t`'s entry `j`'s target's label. -/
def jtTgt (t j : Nat) : Label := (jtTgtL t).getD j ""

/-- Table `t`'s entry `j`'s target's address: `ExecuteMem.code`'s address plus the bytes of the
directives before the target (`codeOffset`, as `structuralOk_addrOf` places them). -/
def jtAddr (t j : Nat) : Nat :=
  lay.codeAddrs.getD 3 0 + codeOffset spec.codeFns[3].2 (lay.instrSizes.getD 3 []) (jtTarget t j)

/-- Table `t`'s entry `j`: its target's offset from the table, as an `i32`. -/
def jtVal (t j : Nat) : BitVec 32 :=
  (BitVec.ofNat 64 (jtAddr t j) - BitVec.ofNat 64 (roAddr t)).setWidth 32

/-! ## The segment worker -/

/-- `walk::<Segment>` is placed. -/
theorem host_placedSeg : ∃ k, Placed SegmentsSegment.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)

/-- The segment worker is placed. -/
theorem host_placedWorker : ∃ k, Placed ExecuteRunClosure0.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by decide)

theorem addr_segJt {t : Nat} (ht : t < 2) :
    addrOf (SegRun.segJtLabel t) = BitVec.ofNat 64 (roAddr (22 + t)) := by
  match t, ht with
  | 0, _ => exact host_ro (j := 22) (by decide)
  | 1, _ => exact host_ro (j := 23) (by decide)

theorem addr_emptyTable : addrOf SegRun.Args.emptyTableLabel = BitVec.ofNat 64 (roAddr 24) :=
  host_ro (j := 24) (by decide)
theorem addr_emptyGroup : addrOf SegRun.Args.emptyGroupLabel = BitVec.ofNat 64 (roAddr 25) :=
  host_ro (j := 25) (by decide)
theorem addr_mulLookup : addrOf SegRun.Args.mulLookupLabel = BitVec.ofNat 64 (roAddr 26) :=
  host_ro (j := 26) (by decide)
theorem addr_lanesLookup : addrOf SegRun.Args.lanesLookupLabel = BitVec.ofNat 64 (roAddr 27) :=
  host_ro (j := 27) (by decide)
theorem addr_step : addrOf SegRun.Args.stepLabel = BitVec.ofNat 64 (roAddr 28) :=
  host_ro (j := 28) (by decide)
theorem addr_seedsPool : addrOf SegRun.Args.seedsPoolLabel = BitVec.ofNat 64 (roAddr 29) :=
  host_ro (j := 29) (by decide)
theorem addr_ownLow : addrOf SegRun.ownLowLabel = BitVec.ofNat 64 (roAddr 30) :=
  host_ro (j := 30) (by decide)
theorem addr_overPool : addrOf SegWalk.overPoolLabel = BitVec.ofNat 64 (roAddr 31) :=
  host_ro (j := 31) (by decide)
theorem addr_linkPool : addrOf SegWalk.linkPoolLabel = BitVec.ofNat 64 (roAddr 32) :=
  host_ro (j := 32) (by decide)
theorem addr_unwritten : addrOf SegWalk.unwrittenLabel = BitVec.ofNat 64 (roAddr 33) :=
  host_ro (j := 33) (by decide)
theorem addr_cachePool : addrOf SegWalk.cachePoolLabel = BitVec.ofNat 64 (roAddr 34) :=
  host_ro (j := 34) (by decide)
theorem addr_cacheRehashPool : addrOf SegWalk.cacheRehashPoolLabel = BitVec.ofNat 64 (roAddr 35) :=
  host_ro (j := 35) (by decide)
theorem addr_segConst : addrOf ".LCPI520_1" = BitVec.ofNat 64 (roAddr 36) :=
  host_ro (j := 36) (by decide)

/-! ## `walk::<Segment>`'s jump tables -/

/-- Table `t`'s entries' targets: the indices of their labels' directives in `SegmentsSegment.code`,
the ingestion's offsets of `.LSegmentsSegment_<n>` (`segJt_label` checks them), as literals for the
kernel (rule 19: no search of the code). -/
def segJtTargetL : Nat → List Nat
  | 0 =>
    [SegmentsSegment.label_32Offset, SegmentsSegment.label_125Offset,
      SegmentsSegment.label_76Offset, SegmentsSegment.label_87Offset,
      SegmentsSegment.label_52Offset, SegmentsSegment.label_132Offset,
      SegmentsSegment.label_146Offset, SegmentsSegment.label_92Offset,
      SegmentsSegment.label_180Offset, SegmentsSegment.label_68Offset,
      SegmentsSegment.label_173Offset, SegmentsSegment.label_45Offset,
      SegmentsSegment.label_60Offset, SegmentsSegment.label_138Offset,
      SegmentsSegment.label_38Offset, SegmentsSegment.label_77Offset]
  | _ =>
    [SegmentsSegment.label_809Offset, SegmentsSegment.label_809Offset,
      SegmentsSegment.label_838Offset, SegmentsSegment.label_829Offset,
      SegmentsSegment.label_855Offset, SegmentsSegment.label_845Offset]

/-- Table `t`'s entry `j`'s target: the index of its label's directive in `SegmentsSegment.code`. -/
def segJtTarget (t j : Nat) : Nat := (segJtTargetL t).getD j 0

/-- Table `t`'s entry `j`'s target's address: `walk::<Segment>`'s address plus the bytes of the
directives before the target (`codeOffset`, as `structuralOk_addrOf` places them). -/
def segJtAddr (t j : Nat) : Nat :=
  lay.codeAddrs.getD 4 0 + codeOffset spec.codeFns[4].2 (lay.instrSizes.getD 4 []) (segJtTarget t j)

/-- `walk::<Segment>`'s table `t`'s entry `j`: its target's offset from the table, as an `i32`. -/
def segJtVal (t j : Nat) : BitVec 32 :=
  (BitVec.ofNat 64 (segJtAddr t j) - BitVec.ofNat 64 (roAddr (22 + t))).setWidth 32

/-! ## `segments::run`'s and `finish`'s read-only objects -/

theorem addr_segWorkerVt : addrOf SegRun.segWorkerVt = BitVec.ofNat 64 (srAddr 0) :=
  host_sec (i := 46) (by decide)
theorem addr_fixVt : addrOf fixVt = BitVec.ofNat 64 (srAddr 1) := host_sec (i := 47) (by decide)
theorem addr_cntVt : addrOf cntVt = BitVec.ofNat 64 (srAddr 2) := host_sec (i := 48) (by decide)
theorem addr_fixupsJT : addrOf fixupsJT = BitVec.ofNat 64 (srAddr 3) :=
  host_sec (i := 49) (by decide)
theorem addr_run0 : addrOf ".LCPI485_0" = BitVec.ofNat 64 (srAddr 4) :=
  host_sec (i := 50) (by decide)
theorem addr_run1 : addrOf ".LCPI485_1" = BitVec.ofNat 64 (srAddr 5) :=
  host_sec (i := 51) (by decide)
theorem addr_run2 : addrOf ".LCPI485_2" = BitVec.ofNat 64 (srAddr 6) :=
  host_sec (i := 52) (by decide)
/-- `RowSet::append`'s vtables (`appendVts`, in order) and `IN_TASK`'s TLS descriptor. -/
theorem addr_appVt0 : addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.27" = BitVec.ofNat 64 (srAddr 7) :=
  host_sec (i := 53) (by decide)
theorem addr_appVt1 : addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.28" = BitVec.ofNat 64 (srAddr 8) :=
  host_sec (i := 54) (by decide)
theorem addr_appVt2 : addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.26" = BitVec.ofNat 64 (srAddr 9) :=
  host_sec (i := 55) (by decide)
theorem addr_appVt3 : addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.23" = BitVec.ofNat 64 (srAddr 10) :=
  host_sec (i := 56) (by decide)
theorem addr_appVt4 : addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.24" = BitVec.ofNat 64 (srAddr 11) :=
  host_sec (i := 57) (by decide)
theorem addr_appVt5 : addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.25" = BitVec.ofNat 64 (srAddr 12) :=
  host_sec (i := 58) (by decide)
theorem addr_inTaskTlsld : addrOf inTaskTlsld = BitVec.ofNat 64 (srAddr 13) :=
  host_sec (i := 59) (by decide)

/-! ## `Stream::pop`'s templates -/

theorem addr_popMiss : addrOf popMissingLabel = BitVec.ofNat 64 (popAddr 0) :=
  host_sec (i := 60) (by decide)
theorem addr_popExh : addrOf popExhaustedLabel = BitVec.ofNat 64 (popAddr 1) :=
  host_sec (i := 61) (by decide)
theorem addr_popLen : addrOf popLengthLabel = BitVec.ofNat 64 (popAddr 2) :=
  host_sec (i := 62) (by decide)

/-! ## `format_inner`'s constants -/

theorem addr_fmtDigits : addrOf fmtDigitsLabel = BitVec.ofNat 64 (fmtAddr 0) :=
  host_sec (i := 63) (by decide)
theorem addr_strWriteVt : addrOf strWriteVtLabel = BitVec.ofNat 64 (fmtAddr 1) :=
  host_sec (i := 64) (by decide)

/-! ## `Mem::link`'s pool, the links' and the overlay's `reserve_rehash`'s -/

theorem addr_memLinkPool : addrOf memLinkPoolLabel = BitVec.ofNat 64 (linkAddr 0) :=
  host_sec (i := 65) (by decide)
theorem addr_linksRehashPool :
    addrOf HashTable.linksPoolLabel = BitVec.ofNat 64 (linkAddr 1) :=
  host_sec (i := 66) (by decide)
theorem addr_overRehashPool : addrOf SegWalk.overRehashPoolLabel = BitVec.ofNat 64 (linkAddr 2) :=
  host_sec (i := 67) (by decide)

/-- The fixups' trampoline is placed. -/
theorem host_placedFix : ∃ k, Placed ExecuteRunClosure02.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 6 (by decide)

/-- The fixups' jump table's targets (`fixupsArms`): the indices of their labels' directives in
`ExecuteRunClosure02.code` (`fixJt_label` checks them), as literals. -/
def fixJtTargetL : List Nat :=
  [ExecuteRunClosure02.label_19Offset, ExecuteRunClosure02.label_25Offset,
    ExecuteRunClosure02.label_29Offset, ExecuteRunClosure02.label_36Offset,
    ExecuteRunClosure02.label_40Offset, ExecuteRunClosure02.label_44Offset]

/-- Entry `i`'s target: the index of its label's directive in `ExecuteRunClosure02.code`. -/
def fixJtTarget (i : Nat) : Nat := fixJtTargetL.getD i 0

/-- Entry `i`'s target's address (`codeOffset`, as `structuralOk_addrOf` places it). -/
def fixJtAddr (i : Nat) : Nat :=
  lay.codeAddrs.getD 6 0 + codeOffset spec.codeFns[6].2 (lay.instrSizes.getD 6 []) (fixJtTarget i)

/-- The fixups' jump table's entry `i`: its target's offset from the table, as an `i32`. -/
def fixJtVal (i : Nat) : BitVec 32 :=
  (BitVec.ofNat 64 (fixJtAddr i) - BitVec.ofNat 64 (srAddr 3)).setWidth 32

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
