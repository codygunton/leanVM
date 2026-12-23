module

public import ProverAsm.Runtime.LibcWitness.Host
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.ErrConsts
public import Elf.X64.Linear
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public meta import ProverAsm.Runtime.LibcWitness.Host
public meta import ProverX64V3Clmul.Execute.WalkMem.Contract
public meta import ProverX64V3Clmul.Execute.ErrConsts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public meta import ProverAsm.Runtime.LibcWitness.Code
public meta import Bridge.NativeRustcX64.Code.Common.Memcpy
public meta import Bridge.NativeRustcX64.Code.Common.Memset
public meta import Bridge.ProverAsm.Statement.Runtime.Pool

-- `SegRun.segJtTargets`' labels (`s!".LSegmentsSegment_{n}"`), reduced by the kernel.
import all Init.Data.Repr

/-!
# A host that places `walk::<Mem>`

`whost`: the `Host` that `mkX64Host` builds from the witness's C library, rustc's `memcpy` and
`memset` (`LibcWitness.spec`), `ExecuteMem.code` at `0x400000`, and the read-only objects
`walk::<Mem>`'s precondition names as sections (`roSecs`): the jump tables, the hints' names'
tables, the product's lookups, the Keccak handler's tables, the hints' callees' lookups,
`FROBENIUS`, the closure's vtable and `TABLE`, section `j` at `roAddr j`; and the segment worker
(`ExecuteRunClosure0.code` at `0x500000`), `walk::<Segment>` (`SegmentsSegment.code` at `0x480000`)
and their read-only sections (`workerSecs`). The runtime's GOT slots
are `LibcWitness.lay`'s.

The labels' addresses come from the layout (`host_ro`, `host_got`), never from evaluating it. The
jump tables' entries are offsets the layout fixes: `jtVal t j` is table `t`'s entry `j`, and
`jt_val` checks that it reaches its target's label, which `jt_label` checks is the directive
`jtTarget t j` of the code. `walk::<Segment>`'s tables likewise: `segJtVal`, `segJt_val`.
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
`20`, `21` the strings `ExecError::new` reads (`errConsts`), `22` to `36` the segment worker's
(`workerSecs`). -/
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

/-- `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT`, as in `LibcWitness.spec`. -/
def staticSecs : List (Label × List UInt8) :=
  [(topologyLabel, List.replicate 24 0), (poolLabel, List.replicate 16 0),
    (globalPanicCountLabel, List.replicate 8 0)]

/-- The witness's functions and sections: `LibcWitness.spec`'s, `ExecuteMem.code`, `walk::<Segment>`
(`SegmentsSegment.code`), the segment worker (`ExecuteRunClosure0.code`), `roSecs`. -/
def spec : X64ElfSpec where
  codeFns := [("libc", libc), (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code), (ExecuteMem.entryLabel, ExecuteMem.code),
    (SegmentsSegment.entryLabel, SegmentsSegment.code),
    (ExecuteRunClosure0.entryLabel, ExecuteRunClosure0.code)]
  rodataSecs := staticSecs ++ roSecs.map fun s ↦ (s.1, List.replicate s.2 0)
  gotSyms := []
  hiddenSyms := []

/-- The functions at `0x100000` to `0x400000` (`ExecuteMem.code` the last of these), `walk::<Segment>`
at `0x480000` and the segment worker at `0x500000`, every instruction,
alignment and no-op 4 bytes; the sections at `roAddr`; `LibcWitness.lay`'s GOT. -/
def lay : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000, 0x300000, 0x400000, 0x480000, 0x500000]
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := [0x8000, 0x8800, 0x9800] ++ (List.range roSecs.length).map roAddr
  gotAddrs := runtimeSyms.zipIdx.map fun (l, j) ↦ (l, gotW.toNat + 8 * j)

/-- The layout passes `mkX64Host`'s checks, by the kernel through `structuralOk_of_linear` (each
section walked once, no radix tree). -/
theorem lay_structuralOk : lay.structuralOk spec = true := by
  apply structuralOk_of_linear <;> decide +kernel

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
    rw [List.getElem_append_right (by simp [staticSecs])]
    simp [staticSecs]
  have e2 : lay.rodataAddrs.getD (3 + j) 0 = roAddr j := by
    simp only [lay, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp [hj]
  unfold addrOf
  rw [← e1, h, e2]
  rfl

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

/-- Each target is its label's directive in the code. -/
theorem jt_label : ∀ t < 3, ∀ j < jtSize t,
    spec.codeFns[3].2[jtTarget t j]? = some (Kraken.Directive.label (jtTgt t j)) := by
  decide +kernel

/-- Each entry's offset from its table reaches its target's address. -/
theorem jt_arith : ∀ t < 3, ∀ j < jtSize t,
    BitVec.ofNat 64 (roAddr t) + (jtVal t j).signExtend 64 = (Int64.ofNat (jtAddr t j)).toBitVec := by
  decide +kernel

/-- Each entry reaches its target's label from its table. -/
theorem jt_val (t : Nat) (ht : t < 3) (j : Nat) (hj : j < jtSize t) :
    BitVec.ofNat 64 (roAddr t) + (jtVal t j).signExtend 64 = (Kraken.label! (jtTgt t j)).toBitVec := by
  obtain ⟨k, hP, hA⟩ :=
    X64ElfLayout.structuralOk_addrOf spec lay lay_structuralOk (i := 3) (by decide)
  have hl := jt_label t ht j hj
  have hle : jtTarget t j ≤ spec.codeFns[3].2.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hl).1
  rw [(Placed.label hP hl).trans (hA _ hle)]
  exact jt_arith t ht j hj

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

/-- Each target is its label's directive in the code. -/
theorem segJt_label : ∀ t < 2, ∀ j < (SegRun.segJtTargets t).length,
    spec.codeFns[4].2[segJtTarget t j]? =
      some (Kraken.Directive.label ((SegRun.segJtTargets t).getD j "")) := by
  decide +kernel

/-- Each entry's offset from its table reaches its target's address. -/
theorem segJt_arith : ∀ t < 2, ∀ j < (SegRun.segJtTargets t).length,
    BitVec.ofNat 64 (roAddr (22 + t)) + (segJtVal t j).signExtend 64 =
      (Int64.ofNat (segJtAddr t j)).toBitVec := by
  decide +kernel

/-- Each of `walk::<Segment>`'s entries reaches its target's label from its table. -/
theorem segJt_val (t : Nat) (ht : t < 2) (j : Nat) (hj : j < (SegRun.segJtTargets t).length) :
    BitVec.ofNat 64 (roAddr (22 + t)) + (segJtVal t j).signExtend 64 =
      (Kraken.label! ((SegRun.segJtTargets t).getD j "")).toBitVec := by
  obtain ⟨k, hP, hA⟩ :=
    X64ElfLayout.structuralOk_addrOf spec lay lay_structuralOk (i := 4) (by decide)
  have hl := segJt_label t ht j hj
  have hle : segJtTarget t j ≤ spec.codeFns[4].2.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hl).1
  rw [(Placed.label hP hl).trans (hA _ hle)]
  exact segJt_arith t ht j hj

/-! ## The GOT -/

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `gotW + 8 j`. -/
theorem host_got : ∀ l ∈ runtimeSyms,
    gotAddr l = gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec =
      gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (lay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
