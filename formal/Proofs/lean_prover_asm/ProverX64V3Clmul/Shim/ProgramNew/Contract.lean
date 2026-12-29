module

public import ProverX64V3Clmul.Shim.AllocStop
public import ProverX64V3Clmul.Shim.Spec
public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverAsm.Model.End.Entry
public import ProverAsm.Model.End.Repr
public import ProverAsm.Model.End.Layout
public import ProverAsm.Model.Shim.StackLen
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Bus.Layout

/-!
# `isa::Program::new`'s contract, and its callees'

`Program::new(out, compiled)` (`crates/isa/src/program.rs`, `.Lfunc_begin188` of
`rustc_prover/shim/asm/prover-x86v3clmul.s`), which `start` calls at `.LBB19_133`: RDI the 216-byte
`Result<Program, VerifierError>`, RSI the 128-byte `CompiledProgram` it takes by value. It stacks the
instructions' tuples (`encode`, through `g_pow`), checks them (`Bytecode::new`'s
`is_valid_encoding_of_a_leanisa_program`), hashes the IV (`keccak_hash`) and cuts the stacked words
into blocks (a `BTreeMap<u64, Vec<u16>>` per block, collected and sorted by `driftsort_main`).

* `ProgramNewSpec`: on a `CompiledProgram` holding `prog` and `hints` (`CompiledAt`, its blocks `cbl`
  live), the result is `programNewE prog`: its failure as the niche `-1` and `BytecodeShape` (`24`),
  the compiled program dropped (`cbl` given back); or the program, its first 124 bytes the compiled
  program's, the rest the stacked bytecode (`StackedAt`) with the blocks `nbl` it adds
  (`stackedBlocks`), handed out by the call. The run may also stop on an allocation
  failure (`SpecOrAlloc`).
  `g_pow`'s `TABLES` may be built on the way (`GPowTablesAt` before and after).
* `GPowSpec`: `g_pow(e)` returns `(g^e).lane` (`Model.Shim.gPowWord`), building `TABLES` if needed,
  or stops on an allocation failure (`SpecOrAlloc`), as its initializer (`GPowInitAllocSpec`).
* `KeccakHashSpec`: `keccak_hash(out, data, len)` writes Keccak-256 of the `len` bytes at `data`.
* `DriftsortBcSpec`: `driftsort_main` on a slice of `(K, Vec<u16>)` (32 bytes) by its `Vec`'s length:
  the slice ends a permutation of itself, or the run stops on an allocation failure (`SpecOrAlloc`).
* `CompiledDropSpec`: `drop_glue::<CompiledProgram>` gives the compiled program's blocks back.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Model.End
open ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)

@[expose] public section

/-! ## Labels -/

/-- `<isa::program::Program>::new`. -/
def programNewLabel : Label := "_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new"

/-- `isa::program::g_pow`. -/
def gPowLabel : Label := "_RNvNtCsd8h9mZOP97a_3isa7program5g_pow"

/-- `verifier::hash::keccak_hash`. -/
def keccakHashLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier4hash11keccak_hash"

/-- `driftsort_main::<(K, Vec<u16>), _, Vec<(K, Vec<u16>)>>` for `Bytecode::new`'s
`members.sort_by_key(|(_, at)| at.len())`. -/
def driftsortBcLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTNtNtCs2L9M1WNSt1a_8verifier5field1KINtNtCsgFX3jaOk65H_5alloc3vec3VectEENCINvMNtB1E_5sliceSBZ_11sort_by_keyjNCNCNvMNtB14_8bytecodeNtB2Q_8Bytecode3news_0s0_0E0IB1A_BZ_EEB14_"

/-- `core::ptr::drop_glue::<isa::CompiledProgram>`. -/
def compiledDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtCsd8h9mZOP97a_3isa15CompiledProgramEBD_"

/-! ## The model -/

/-- `Program::new` on the instructions `prog`: `programNew`, which consults no allocation oracle
(its allocations' failures stop the run). -/
def programNewE (prog : List Op) : Except Nat (Array Nat) :=
  (ProverAsm.Model.Shim.programNew prog).run' []

/-- **`Program::new` succeeds only on a power of two of at most `2^30` instructions**, the stacked
bytecode `2^BUS_BITS` words per instruction (`Bytecode::new`'s length check,
`ProverAsm.Model.Shim.programNew_ok_len`): what refutes `log2_strict_usize`'s panic on the program's
length downstream. -/
theorem programNewE_ok_len {prog : List Op} {s : Array Nat} (h : programNewE prog = .ok s) :
    prog.length.isPowerOfTwo ∧ prog.length ≤ 2 ^ 30 ∧
      s.size = prog.length <<< ProverAsm.Model.Shim.busBits := by
  unfold programNewE at h
  rw [StateT.run'_eq] at h
  cases hr : (ProverAsm.Model.Shim.programNew prog).run [] with
  | error e => rw [hr] at h; cases h
  | ok p =>
    rw [hr] at h
    cases h
    exact ProverAsm.Model.Shim.programNew_ok_len hr

/-- `VerifierError::BytecodeShape`'s discriminant, word `1` of a failed result. -/
def bytecodeShape : Nat := 24

section
variable [Kraken.Labels]

/-! ## The constants the callees read -/

/-- `TABLES` (56 bytes at `gPowTablesLabel`). -/
def tablesRegion : BitVec 64 × Nat := (addrOf gPowTablesLabel, 56)

/-- The read-only data `Program::new`'s callees read: `clmul`'s (`g_pow`, `TABLES`' initializer)
and `keccak_f`'s round constants (`keccak_hash`), at their labels (`TablesAt`), none of the
runtime's and apart from the regions `rs`. -/
def ConstsOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ ts ∈ [Bus.clmulRodata, Keccak.keccakFTables], TablesAt m S ts ∧
    RegionsApart (tableRegions ts) rs ∧ ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- **The GOT slot of `__errno_location`**, which `Once::call` loads (`OnceErrnoSlot`): none of the runtime's, apart from
`TABLES` and from the regions `rs`. `RtPre` does not speak of this slot: the loaded image gives it. -/
def ErrnoSlotOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  OnceErrnoSlot S m ∧ (∀ i < 8, ¬ σ.own (gotAddr "__errno_location" + BitVec.ofNat 64 i)) ∧
    Apart tablesRegion.1 56 (gotAddr "__errno_location") 8 ∧ RegionsApart [(gotAddr "__errno_location", 8)] rs

/-- `g_pow`'s `TABLES` built or not (`GPowTablesAt`), off the stack, apart from the runtime's GOT
slots, from the regions `rs` and from every live block (its buffers among them); its initializer's
vtable holding the closure, its slot off the stack, none of the runtime's, apart from `TABLES` and
from the regions `rs`; the GOT slot that the initializer's `Once::call` loads (`ErrnoSlotOk`). -/
def TablesOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  GPowTablesAt σ m.dmem ∧ OffStack m S tablesRegion.1 56 ∧ GotApart tablesRegion.1 56 ∧
    RegionsApart [tablesRegion] rs ∧ (∀ b ∈ σ.live, Apart b.1 b.2 tablesRegion.1 56) ∧
    GPowInitVtableAt m.dmem ∧
    OffStack m S (addrOf gPowInitVtableLabel + 32#64) 8 ∧
    (∀ i < 8, ¬ σ.own (addrOf gPowInitVtableLabel + 32#64 + BitVec.ofNat 64 i)) ∧
    Apart (addrOf gPowInitVtableLabel + 32#64) 8 tablesRegion.1 56 ∧
    RegionsApart [(addrOf gPowInitVtableLabel + 32#64, 8)] rs ∧ ErrnoSlotOk σ m S rs

/-- `Program::new`'s jump tables: `.LJTI188_0` on the `Op`'s tag (`encode`'s arms) and `.LJTI188_1`
on the opcode's index (`is_valid_encoding_of_a_leanisa_program`'s), each `.long target - table`;
the targets by the names the ingestion gives the function's local labels (`.LBB188_19` is
`.LProgramNew_19`). -/
def jumpTables : List (Label × List Label) :=
  [(".LJTI188_0", [".LProgramNew_19", ".LProgramNew_27", ".LProgramNew_34", ".LProgramNew_39",
      ".LProgramNew_46", ".LProgramNew_53"]),
   (".LJTI188_1", [".LProgramNew_102", ".LProgramNew_102", ".LProgramNew_104", ".LProgramNew_126",
      ".LProgramNew_102", ".LProgramNew_121"])]

/-- **The jump table `t`** (its label, its targets) as the linker writes it: its `4 j` bytes data memory,
not wrapping around, its `j`th `i32` the offset of target `j`'s address from the table; none of its
bytes the runtime's, on the call's stack or in the regions `rs`. It may share bytes with other
read-only data. -/
def JumpTableOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat))
    (t : Label × List Label) : Prop :=
  let a := (Kraken.label! t.1).toBitVec
  OffStack m S a (4 * t.2.length) ∧ Mapped m.dmem a (4 * t.2.length) ∧
    RegionsApart [(a, 4 * t.2.length)] rs ∧ (∀ i < 4 * t.2.length, ¬ σ.own (a + BitVec.ofNat 64 i)) ∧
    ∀ j (h : j < t.2.length), ∃ v : BitVec 32,
      BytesAt m.dmem (a + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
      a + v.signExtend 64 = (Kraken.label! t.2[j]).toBitVec

/-- **`Program::new`'s jump tables** (`JumpTableOk`). -/
def JumpTablesOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ t ∈ jumpTables, JumpTableOk σ m S rs t

/-- `drop_glue::<CompiledProgram>`'s jump table on an `RHint`'s tag, `.LJTI191_0`: `AllocArm` (4),
`WitnessStack` and `WitnessHeap` (6, 7) to the free of the `Vec` at byte `16`, `Print` (15) to that of
the `String` at byte `8`, the rest to the next `RHint`. A literal list: a label built by string
concatenation does not reduce in the kernel. -/
def compiledDropJt : Label × List Label :=
  (".LJTI191_0", [".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
    ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
    ".LIsaCompiledProgramCompiledProgram_11", ".LIsaCompiledProgramCompiledProgram_13",
    ".LIsaCompiledProgramCompiledProgram_11", ".LIsaCompiledProgramCompiledProgram_11",
    ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
    ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
    ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
    ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_10"])

/-- **The drop glue's jump table** (`JumpTableOk`), apart from the runtime's GOT slots. Producer, at
`start`'s call: `StartStatics` (`Shim/Start/Statics.lean`), which holds the table and places it. -/
def DropJtOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  JumpTableOk σ m S rs compiledDropJt ∧
    GotApart (Kraken.label! compiledDropJt.1).toBitVec (4 * compiledDropJt.2.length)

/-- **`TABLES` across a call**, its 56 bytes from `d` to `d'`: as they were, or not built (the `Once` word `3`) and now
built (the word `0`). -/
def TabSince (d d' : DataMem) : Prop :=
  (∀ i < 56, d'.get? (tablesRegion.1 + BitVec.ofNat 64 i) = d.get? (tablesRegion.1 + BitVec.ofNat 64 i)) ∨
    WordAt d (tablesRegion.1 + 48#64) 4 3 ∧ WordAt d' (tablesRegion.1 + 48#64) 4 0

/-- The blocks live at `σ'` but not at `σ` are among `bl` or `TABLES`' buffers. -/
def NewLiveIn (σ σ' : RtState) (d' : DataMem) (bl : List HeapBlock) : Prop :=
  ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ bl ∨ b ∈ gPowBlocks d'

/-! ## `Program::new` -/

/-- `Program::new(out, compiled)`'s precondition (RDI, RSI), the runtime at `σ`: the runtime's, the
direction flag clear, RSP `8` modulo `16`, the stack off the live blocks (`TABLES`' buffers among
them); RSI's 128 bytes `cbs` holding the instructions `prog` and the hint map `hints`
(`CompiledAt`, read through the restriction to its blocks `cbl`, `compiledBlocks`), `cbl` live and
pairwise distinct; the slot, the compiled program and `cbl` data memory, apart from the runtime's
memory, the call's stack, the GOT slots and each other; `TABLES`, the callees' constants and the
jump tables; fewer than `2^56` instructions (the caller's bound: the stacked bytecode's `128 n`
bytes then fit a Rust allocation, and `Program::new`'s capacity check, a panic, is dead); the jump
table of `drop_glue::<CompiledProgram>`, which a failure calls (`DropJtOk`), and the hint map's table well formed (`HintsTableOk`), which that drop glue
scans. -/
def ProgramNewPre (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (hints : List (Nat × List RHint)) (cbl : List HeapBlock) (m : MachineData) : Prop :=
  let res := reg m .rdi; let cp := reg m .rsi
  let objs := [(res, 216), (cp, 128)] ++ cbl
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ cbs.length = 128 ∧ BytesAt m.dmem cp cbs ∧
    cbl = compiledBlocks cbs (restrict m.dmem cbl) ∧ CompiledAt (restrict m.dmem cbl) cbs prog hints ∧
    cbl.Nodup ∧ (∀ b ∈ cbl, b ∈ σ.live) ∧
    CallerObjs σ m S objs ∧ TranscriptTier.Disjoint objs ∧ GotApart res 216 ∧ GotApart cp 128 ∧
    TablesOk σ m S objs ∧ (∀ b ∈ cbl, b ∉ gPowBlocks m.dmem) ∧
    (∀ b ∈ gPowBlocks m.dmem, Apart b.1 b.2 res 216) ∧ ConstsOk σ m S (tablesRegion :: objs) ∧
    JumpTablesOk σ m S (tablesRegion :: objs) ∧ prog.length < 2 ^ 56 ∧
    DropJtOk σ m S (tablesRegion :: objs) ∧ HintsTableOk m.dmem (cp + 72#64)

/-- `Program::new`'s return: the runtime at some `σ'`, the direction flag clear, `TABLES` built or
not (`GPowTablesAt`), its 56 bytes as they were if it was built at the call (`TabSince`), its buffers its buffers at the
call or blocks not live then; each newly live block handed out by the call (each byte the runtime's or not data memory at
the call); by `programNewE prog`:

* a failure: the slot's words `0` and `1` the niche `2^64 - 1` and `bytecodeShape`; memory changed
  only in the slot, the compiled program, `TABLES` and `cbl`, whose bytes `free` may unmap (`RtPostRel`), the runtime
  owning only what it owned, what was not data memory, or `cbl`'s bytes (the drop gives `cbl` back); `cbl` no longer
  live, every other live block kept, the newly live ones `TABLES`';
* the stacked bytecode `stacked`: the slot's 216 bytes `bs`, word `0` not the niche, the first 124 the
  compiled program's, the rest `StackedAt` read through the restriction to `cbl ++ nbl`, `nbl` the
  blocks it adds (`stackedBlocks`), handed out by the call (`Owned`); memory changed only in the
  slot, the compiled program and `TABLES`; every live block kept, the newly live ones `nbl`'s or
  `TABLES`'; `TABLES` built (its `Once` word `0`: `encode` reads it for each instruction), its buffers none of `nbl`.

Either way the hole is left alone (`HoleKept`). -/
def ProgramNewPost (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (cbl : List HeapBlock) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let cp := reg m .rsi
  let W := fun p ↦ InRange res 216 p ∨ InRange cp 128 p ∨ InRange tablesRegion.1 56 p
  (∃ σ', m'.df = false ∧ GPowTablesAt σ' m'.dmem ∧ TabSince m.dmem m'.dmem ∧
    (∀ b ∈ gPowBlocks m'.dmem, b ∈ gPowBlocks m.dmem ∨ b ∉ σ.live) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
    match programNewE prog with
    | .error _ =>
      RtPostRel rt S σ σ' (fun p ↦ W p ∨ InRegions cbl p) (InRegions cbl) m m' ∧
        (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions cbl p) ∧
        fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧ fieldOf m'.dmem res 1 = bytecodeShape ∧
        (∀ b ∈ cbl, b ∉ σ'.live) ∧ (∀ b ∈ σ.live, b ∉ cbl → b ∈ σ'.live) ∧ NewLiveIn σ σ' m'.dmem []
    | .ok stacked =>
      RtPostW rt S σ σ' W m m' ∧ fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧
        WordAt m'.dmem (tablesRegion.1 + 48#64) 4 0 ∧
        ∃ (bs : List UInt8) (nbl : List HeapBlock), bs.length = 216 ∧ BytesAt m'.dmem res bs ∧
          bs.take 124 = cbs.take 124 ∧ nbl = stackedBlocks bs (restrict m'.dmem (cbl ++ nbl)) ∧
          StackedAt (restrict m'.dmem (cbl ++ nbl)) bs stacked ∧ Owned σ m σ' nbl ∧ KeepsLive σ σ' ∧
          NewLiveIn σ σ' m'.dmem nbl ∧ ∀ b ∈ nbl, b ∉ gPowBlocks m'.dmem) ∧
    HoleKept m m'

end

/-- **`Program::new`'s contract**, with `S` bytes of stack, for every runtime state, compiled
program and its blocks. -/
def ProgramNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cbs prog hints cbl, SpecOrAlloc (Kraken.label! programNewLabel)
    (ProgramNewPre rt S σ cbs prog hints cbl) (ProgramNewPost rt S σ cbs prog cbl)

/-! ## `g_pow` -/

section
variable [Kraken.Labels]

/-- `g_pow(e)`'s precondition (EDI `e`): the runtime's, the direction flag clear, RSP `8` modulo
`16`, the stack off the live blocks (it reads `TABLES`' buffers); `TABLES` and `clmul`'s
constants. -/
def GPowPre (rt : Runtime) (S : Nat) (σ : RtState) (e : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ (reg m .rdi).toNat % 2 ^ 32 = e ∧
    TablesOk σ m S [] ∧ ConstsOk σ m S [tablesRegion]

/-- `g_pow`'s return: RAX `g^e`'s word; memory changed only in `TABLES` (`RtPostW`), built
(`GPowTablesAt`, its `Once` word `0`); every live block kept, the newly live ones `TABLES`',
handed out during the call (each byte the runtime's or not data memory at the call); `TABLES`'
buffers its buffers at the call or blocks not live then; `TABLES`' 56 bytes unchanged when it was
built at the call; the direction flag clear; the hole left alone (`HoleKept`). -/
def GPowPost (rt : Runtime) (S : Nat) (σ : RtState) (e : Nat) (m m' : MachineData) : Prop :=
  ∃ σ', m'.df = false ∧ RtPostW rt S σ σ' (InRange tablesRegion.1 56) m m' ∧ KeepsLive σ σ' ∧
    NewLiveIn σ σ' m'.dmem [] ∧ (∀ b ∈ gPowBlocks m'.dmem, b ∈ gPowBlocks m.dmem ∨ b ∉ σ.live) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
    GPowTablesAt σ' m'.dmem ∧
    WordAt m'.dmem (tablesRegion.1 + 48#64) 4 0 ∧
    (WordAt m.dmem (tablesRegion.1 + 48#64) 4 0 → ∀ i < 56,
      m'.dmem.get? (tablesRegion.1 + BitVec.ofNat 64 i) = m.dmem.get? (tablesRegion.1 + BitVec.ofNat 64 i)) ∧
    (reg m' .rax).toNat = ProverAsm.Model.Shim.gPowWord e ∧ HoleKept m m'

end

/-- **`g_pow`'s contract.** -/
def GPowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ e, SpecOrAlloc (Kraken.label! gPowLabel) (GPowPre rt S σ e) (GPowPost rt S σ e)

/-! ## `keccak_hash` -/

section
variable [Kraken.Labels]

/-- `keccak_hash(out, data, len)`'s precondition (RDI, RSI, RDX), the input's bytes `bs`: the
runtime's, the direction flag clear; `bs` at RSI, `len = bs.length`; the 32 bytes at RDI; both data
memory, apart from the runtime's memory, the call's stack and each other; the 32 bytes apart from the
runtime's GOT slots (`GotApart`: the return's `RtPost` states that the slots still hold their
functions); the round constants. -/
def KeccakHashPre (rt : Runtime) (S : Nat) (σ : RtState) (bs : List UInt8) (m : MachineData) :
    Prop :=
  let out := reg m .rdi; let src := reg m .rsi
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rdx).toNat = bs.length ∧ BytesAt m.dmem src bs ∧
    CallerObjs σ m S [(out, 32), (src, bs.length)] ∧ Apart out 32 src bs.length ∧ GotApart out 32 ∧
    ConstsOk σ m S [(out, 32), (src, bs.length)]

/-- `keccak_hash`'s return: the 32 bytes at RDI Keccak-256 of `bs`; memory changed only there
(`RtPostW`), every live block kept, none new; the direction flag clear; the hole left alone
(`HoleKept`). -/
def KeccakHashPost (rt : Runtime) (S : Nat) (σ : RtState) (bs : List UInt8) (m m' : MachineData) :
    Prop :=
  ∃ σ', m'.df = false ∧ RtPostW rt S σ σ' (InRange (reg m .rdi) 32) m m' ∧ KeepsLive σ σ' ∧
    (∀ b ∈ σ'.live, b ∈ σ.live) ∧
    BytesAt m'.dmem (reg m .rdi)
      (LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256 bs)) ∧
    HoleKept m m'

end

/-- **`keccak_hash`'s contract.** -/
def KeccakHashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bs, Spec (Kraken.label! keccakHashLabel) (KeccakHashPre rt S σ bs) (KeccakHashPost rt S σ bs)

/-! ## `driftsort_main` on `(K, Vec<u16>)` -/

section
variable [Kraken.Labels]

/-- `driftsort_main(v, len)`'s precondition (RDI, RSI) on the 32-byte elements `es` (each element's
bytes): the runtime's, the direction flag clear; between `1` and `2^14` elements (`drift::sort`
divides by the length; a block of `Bytecode::new` has at most `2^14` positions, which bounds the
recursion and so the stack); the slice's bytes data memory, ending strictly below `2^64`, none of the runtime's nor
the call's stack, apart from the runtime's GOT slots (`GotApart`). -/
def DriftsortBcPre (rt : Runtime) (S : Nat) (σ : RtState) (es : List (List UInt8))
    (m : MachineData) : Prop :=
  let v := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rsi).toNat = es.length ∧ 0 < es.length ∧
    es.length ≤ 2 ^ 14 ∧ (∀ e ∈ es, e.length = 32) ∧ BytesAt m.dmem v es.flatten ∧
    CallerObjs σ m S [(v, 32 * es.length)] ∧ GotApart v (32 * es.length) ∧ v.toNat + 32 * es.length < 2 ^ 64

/-- `driftsort_main`'s return: the slice's bytes a permutation of its elements; memory changed only
in the slice (`RtPostW`), every live block kept, none new; the direction flag clear; the hole left
alone (`HoleKept`). -/
def DriftsortBcPost (rt : Runtime) (S : Nat) (σ : RtState) (es : List (List UInt8))
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (es' : List (List UInt8)), m'.df = false ∧
    RtPostW rt S σ σ' (InRange (reg m .rdi) (32 * es.length)) m m' ∧
    KeepsLive σ σ' ∧ (∀ b ∈ σ'.live, b ∈ σ.live) ∧ es'.Perm es ∧
    BytesAt m'.dmem (reg m .rdi) es'.flatten ∧ HoleKept m m'

end

/-- **`driftsort_main`'s contract** on `Bytecode::new`'s blocks. Above `128` elements its scratch is
`malloc`'s, so the run may stop at `handle_error` (`SpecOrAlloc`). -/
def DriftsortBcSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ es, SpecOrAlloc (Kraken.label! driftsortBcLabel) (DriftsortBcPre rt S σ es)
    (DriftsortBcPost rt S σ es)

/-- The stack `driftsort_main`'s frames take below its return address on the deepest path, the
callee's return slots included: its own `4176`; lazy `drift::sort`'s `784`; `quicksort` at each of
the `29` limits from `2 ilog2 (2^14) = 28` down to `0`, `144` each; eager `drift::sort` from the
limit `0`, `784`. `memcpy`'s stack comes below it. -/
def driftsortBcFrames : Nat := 4176 + 784 + 29 * 144 + 784

/-! ## `drop_glue::<CompiledProgram>` -/

section
variable [Kraken.Labels]

/-- The drop glue's precondition (RDI): a `CompiledProgram` of bytes `cbs` holding `prog` and
`hints`, its blocks `cbl` live and pairwise distinct; its 128 bytes and `cbl` apart from the
runtime's memory, the call's stack and each other; the 128 bytes apart from the runtime's GOT slots;
its jump table (`DropJtOk`), apart from them all; the hint map's table well formed (`HintsTableOk`). -/
def CompiledDropPre (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (hints : List (Nat × List RHint)) (cbl : List HeapBlock) (m : MachineData) : Prop :=
  let cp := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ cbs.length = 128 ∧ BytesAt m.dmem cp cbs ∧
    cbl = compiledBlocks cbs (restrict m.dmem cbl) ∧ CompiledAt (restrict m.dmem cbl) cbs prog hints ∧
    cbl.Nodup ∧ (∀ b ∈ cbl, b ∈ σ.live) ∧ CallerObjs σ m S ((cp, 128) :: cbl) ∧
    TranscriptTier.Disjoint ((cp, 128) :: cbl) ∧ GotApart cp 128 ∧ DropJtOk σ m S ((cp, 128) :: cbl) ∧
    HintsTableOk m.dmem (cp + 72#64)

/-- The drop glue's return: `cbl` given back, every other live block kept, none new; memory changed
only in `cbl`, whose bytes `free` may unmap (`RtPostRel`); the direction flag clear; the hole left alone (`HoleKept`). -/
def CompiledDropPost (rt : Runtime) (S : Nat) (σ : RtState) (cbl : List HeapBlock)
    (m m' : MachineData) : Prop :=
  ∃ σ', m'.df = false ∧ RtPostRel rt S σ σ' (InRegions cbl) (InRegions cbl) m m' ∧ (∀ b ∈ cbl, b ∉ σ'.live) ∧
    (∀ b ∈ σ.live, b ∉ cbl → b ∈ σ'.live) ∧ (∀ b ∈ σ'.live, b ∈ σ.live) ∧ HoleKept m m'

end

/-- **`drop_glue::<CompiledProgram>`'s contract.** -/
def CompiledDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cbs prog hints cbl, Spec (Kraken.label! compiledDropLabel)
    (CompiledDropPre rt S σ cbs prog hints cbl) (CompiledDropPost rt S σ cbl)

end

end ProverX64V3Clmul.Shim.ProgramNew
