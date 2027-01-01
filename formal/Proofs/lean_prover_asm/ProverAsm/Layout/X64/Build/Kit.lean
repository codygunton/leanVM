module

public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.PoolStart
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Commit.X64.Finish.DropFacts
public import ProverAsm.Commit.X64.RegionsRo
public import ProverAsm.Runtime.X64.CallRule

/-!
# What the build fragment's cut proofs share

The fragment runs from `m0` (`BuildPre`, `proveBuildLoc`) as a function entered with `fsz = 8`: ghost 17, region 0's
base, is RSP − 8, so that frame slot `o(%rsp)` is offset `o + 8` of region 0.

- `startG`, `buildRegions`: the start's ghosts and S1's regions over them: the frame, the execution's 296 bytes and
  the steps' `Blocks` (`buildReads`), `malloc`'s GOT slot;
- `OutB`: the outer memory, what code that dispatches may write from `m0` (`DispatchMem`, `BuildPostTabs`'s frame) but
  `buildRegions`; `b_off` and `outB_own`, `outB_below`, `outB_unm`: the regions are none of the runtime's, data
  memory, and above the callees' stack, so the runtime's memory, the stack below the frame and the unmapped bytes
  are outer memory;
- `execAt_mapped`, `blocksAt_mapped`: the execution's 296 bytes are data memory, from `ExecAt`'s 37 words, and
  the `Blocks`' 24 from its `Vec`;
- `frameAligned_ok`: the frame's aligned slots (`frameAligned`) at any cut whose region 0 is the frame.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Finish (usize_mapped)
open LeanVM.Semantics
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64

@[expose] public section

/-! ## Offsets -/

theorem inR (a : BitVec 64) {j n : Nat} (h : j < n) : InRange a n (a + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A byte of a range is its base plus an offset below its size. -/
theorem inRange_eq {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ j < n, q = a + BitVec.ofNat 64 j :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## Mapped words -/

/-- Two adjacent mapped ranges are one. -/
private theorem mapped_append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (off a n) n') : Mapped d a (n + n') := fun i hi => by
  rcases Nat.lt_or_ge i n with hi' | hi'
  · exact h i hi'
  · have := h' (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

/-- A `Vec`'s 24 bytes are data memory. -/
theorem vecAt_mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) : Mapped d a 24 := by
  obtain ⟨_, h0, h8, h16, -⟩ := h
  exact mapped_append (n := 16) (mapped_append (n := 8) (usize_mapped h0) (usize_mapped h8)) (usize_mapped h16)

/-- A `Rows<T>`'s 32 bytes are data memory. -/
theorem rowsAt_mapped {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {d : DataMem}
    {a : BitVec 64} {rows : Array α} (h : RowsAt size rowAt d a rows) : Mapped d a 32 := by
  obtain ⟨-, h24, _, _, hv, -⟩ := h
  exact mapped_append (n := 24) (vecAt_mapped hv) (usize_mapped h24)

/-- A `Trace`'s 224 bytes are data memory. -/
theorem traceAt_mapped {d : DataMem} {a : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace}
    {bc : Array Nat} {n : Nat} (h : TraceAt d a tr bc n) : Mapped d a 224 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨_, ⟨_, c0, c8, c16, -⟩, -⟩, h216⟩ := h
  exact mapped_append (n := 216) (mapped_append (n := 192) (mapped_append (n := 160)
    (mapped_append (n := 128) (mapped_append (n := 96) (mapped_append (n := 64) (mapped_append (n := 32)
      (rowsAt_mapped h0) (rowsAt_mapped h1)) (rowsAt_mapped h2)) (rowsAt_mapped h3)) (rowsAt_mapped h4))
    (rowsAt_mapped h5)) (mapped_append (n := 16) (mapped_append (n := 8) (usize_mapped c0) (usize_mapped c8))
      (usize_mapped c16))) (usize_mapped h216)

/-- **The execution's 296 bytes are data memory**: its 37 words. -/
theorem execAt_mapped {d : DataMem} {e : BitVec 64} {a : BuildArgs} (h : ExecAt d e a) : Mapped d e 296 := by
  obtain ⟨⟨-, h24, hv, -⟩, -, h32, h40, h48, htr, h280, h288⟩ := h
  exact mapped_append (n := 288) (mapped_append (n := 280) (mapped_append (n := 56) (mapped_append (n := 48)
    (mapped_append (n := 40) (mapped_append (n := 32) (mapped_append (n := 24) (vecAt_mapped hv)
      (usize_mapped h24)) (usize_mapped h32)) (usize_mapped h40)) (usize_mapped h48)) (traceAt_mapped htr))
    (usize_mapped h280)) (usize_mapped h288)

/-- The steps' `Blocks`' 24 bytes are data memory. -/
theorem blocksAt_mapped {d : DataMem} {a buf : BitVec 64} {bs : Array KeccakState} (h : BlocksAt d a buf bs) :
    Mapped d a 24 :=
  vecAt_mapped h.1

/-! ## The precondition's parts -/

/-- The program's instructions are data memory. -/
theorem instrs_mapped {d : DataMem} {x : BitVec 64} {prog : Array ProverAsm.Model.Witness.Tables.Op} (h : ProgAt d x
    prog) :
    Mapped d (BitVec.ofNat 64 (wordOf d (off x 8) 8)) (48 * wordOf d (off x 16) 8) := by
  obtain ⟨_, ⟨_, -, h8, h16, -⟩, hops⟩ := h
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h8).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h16).2,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  intro j hj
  have := (hops (j / 48) (by omega)).1 (j % 48) (Nat.mod_lt _ (by decide))
  rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- The tables and the constants the fragment and its callees read, among `BuildPre`'s regions. -/
def buildRod [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions (ProverAsm.Statement.Build.X64.buildTables ++
    ProverAsm.Statement.Build.X64.blockLanesTables ++ ProverAsm.Statement.Build.X64.runRodata ++
    ProverAsm.Statement.Keccak.linearTables ++ ProverAsm.Statement.Build.X64.tableFillTables ++
    ProverAsm.Statement.Build.X64.keccakPaddingTables) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), (addrOf gPowersConst, 16)]

/-- The read-only constants of `buildRod` but the round constants: the tables and `g_powers`' constant. -/
def buildTabs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions (ProverAsm.Statement.Build.X64.buildTables ++
    ProverAsm.Statement.Build.X64.blockLanesTables ++ ProverAsm.Statement.Build.X64.runRodata ++
    ProverAsm.Statement.Keccak.linearTables ++ ProverAsm.Statement.Build.X64.tableFillTables ++
    ProverAsm.Statement.Build.X64.keccakPaddingTables) ++ [(addrOf gPowersConst, 16)]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

/-- The enclosing frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.frame
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    FragmentFrame σ pool wp cell T sc S 2888
      (proveBuildLoc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      buildReads proveBuildLoc m ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) ++
      [(addrOf gPowTablesLabel, 56)]) m (tlsIndexRegions [addrOf inTaskTlsIndexLabel]) :=
  h.2.2.1

/-- `BuildPreAt.frame` from `BuildPreCore` (`BuildPreCore.frame`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.frame
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    FragmentFrame σ pool wp cell T sc S 2888
      (proveBuildLoc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      buildReads proveBuildLoc m ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) ++
      [(addrOf gPowTablesLabel, 56)]) m (tlsIndexRegions [addrOf inTaskTlsIndexLabel]) :=
  ProverAsm.Contract.Layout.BuildPreCore.frame (h := h.core)

/-- **The calling rule at a call of the build**: RSP is a multiple of 16 at its start, and the call pushed the
return address. -/
theorem call_rule_frag (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {d : MachineData}
    (hrsp : rspOf d = Fragment.fragBase m) (hdf : d.df = false) : CallRule d :=
  .of (by
    rw [hrsp, Fragment.fragBase_toNat h.2.2.1.1]
    have : (rspOf m).toNat % 16 = 0 := h.2.1
    have := h.2.2.1.1
    omega) hdf

/-- **The calling rule at a call of the build** (`call_rule_frag`), from `BuildPreCore`: RSP is a multiple of 16 at its start, and the call pushed the
return address. -/
theorem call_rule_fragCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {d : MachineData}
    (hrsp : rspOf d = Fragment.fragBase m) (hdf : d.df = false) : CallRule d :=
  .of (by
    rw [hrsp, Fragment.fragBase_toNat h.2.2.1.1]
    have : (rspOf m).toNat % 16 = 0 := h.2.1
    have := h.2.2.1.1
    omega) hdf

/-- **`BuildPre`'s scratches are apart from its regions** (`ScratchPre`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.scratchPre (h : BuildPreCore cold rt S σ T pool wp cell tb sc
    proveBuildLoc
    a m) :
    ScratchPre T sc (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :=
  fun q hq ⟨r, hr, hin⟩ => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq ⟨r,
      List.mem_append_left _ (List.mem_append_left _ hr), hin⟩

/-- `BuildPreAt.scratchPre` from `BuildPreCore` (`BuildPreCore.scratchPre`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.scratchPre (h : BuildPreAt cold rt S σ T pool wp cell tb sc
    proveBuildLoc
    a m) :
    ScratchPre T sc (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :=
  ProverAsm.Contract.Layout.BuildPreCore.scratchPre (h := h.core)

/-- **`TABLES` is apart from `BuildPre`'s scratches.** -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.scratchTables
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {q : BitVec 64} (hq : InRegions (sc.regions T)
    q) :
    ¬ InRange (addrOf gPowTablesLabel) 56 q :=
  fun hin => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq ⟨_,
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), hin⟩

/-- **`TABLES`' buffers are apart from `BuildPre`'s scratches.** -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.scratchGPow
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {q : BitVec 64} (hq : InRegions (sc.regions T)
    q) :
    ¬ InRegions (gPowBlocks m.dmem) q :=
  fun ⟨r, hr, hin⟩ => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq ⟨r, List.mem_append_right _ hr, hin⟩

/-- `g_pow`'s `TABLES`. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.gpow
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : GPowTablesAt σ m.dmem :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **`TABLES` holds no byte of the runtime's GOT slots.** -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.gotTables
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : GotApart (addrOf gPowTablesLabel) 56 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The layout's shifts fit in 64 bits (`ShiftsFit`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.shape
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : ShiftsFit a.layout :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Each table's placed columns are over its height (`TableVars`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.tableVars
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : TableVars a.layout :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `split_stack` carves the stack (`CarveOk`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.carveOk
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : CarveOk a.layout :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The bytecode counters' window is within `bytecode_count` (`BytecodeWindowFits`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.bytecodeWindow
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : BytecodeWindowFits a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Each cell's count is below `build`'s `span` (`CountsBelowSpan`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.counts
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : CountsBelowSpan a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `BuildPreAt.counts` from `BuildPreCore` (`BuildPreCore.counts`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.counts
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : CountsBelowSpan a :=
  ProverAsm.Contract.Layout.BuildPreCore.counts (h := h.core)

/-- Each bytecode counter is below the run's `counts` (`BytecodeCountsBelow`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.bytecodeCounts
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : BytecodeCountsBelow a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The fills' read-only data placed as `Table::fill` asks (`FillRodataPlaced`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.rodataPlaced
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : FillRodataPlaced :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Each table's trace rows fit its height (`RowsFitTaus`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.rowsFit
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : RowsFitTaus a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `TABLES`' buffers hold no byte of the pool's memory. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.gbPool
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    BlocksOffPool σ pool wp T sc.tbs m.dmem (gPowBlocks m.dmem) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The trace's heap blocks hold no byte of the pool's memory. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.tbPool
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    BlocksOffPool σ pool wp T sc.tbs m.dmem (traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The layout's placements' buffer: data memory, not wrapping, its bytes inputs off the frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.placements
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    Mapped m.dmem (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).1
        (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).2 ∧
      NoWrap (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).1
        (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).2 ∧
      ∀ p, InRange (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).1
        (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).2 p →
      a.inputs p ∧ ¬ InRange (rspOf m) proveBuildLoc.frameBytes p :=
  have h := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- `BuildPreAt.placements` from `BuildPreCore` (`BuildPreCore.placements`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.placements
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    Mapped m.dmem (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).1
        (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).2 ∧
      NoWrap (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).1
        (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).2 ∧
      ∀ p, InRange (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).1
        (vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24).2 p →
      a.inputs p ∧ ¬ InRange (rspOf m) proveBuildLoc.frameBytes p :=
  ProverAsm.Contract.Layout.BuildPreCore.placements (h := h.core)

/-- **`KECCAK`'s height is at least `2^9`**: its fill has 16 tasks or more, so it dispatches. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.keccakTau
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    LeanVM.Protocol.Verifier.keccakMinStepsLog ≤ a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.2.2.1

/-- `g_pow`'s `TABLES` is built. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.tablesBuilt
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : TablesBuilt m.dmem :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.2.2.2.1

/-- The layout's heap bytes are off the frame and off the blocks that the build frees. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.layoutOff
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : LayoutOff proveBuildLoc a m :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.2.2.2.2.1

/-- No byte of the hole is data memory. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.hole
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) : HoleUnmapped m.dmem :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.2.2.2.2.2

/-- The runtime. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.rtPre
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    RtPre rt S σ m :=
  h.2.2.2.1

/-- `BuildPreAt.rtPre` from `BuildPreCore` (`BuildPreCore.rtPre`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.rtPre
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    RtPre rt S σ m :=
  ProverAsm.Contract.Layout.BuildPreCore.rtPre (h := h.core)

/-- The arguments. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.args
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    a.AtStart proveBuildLoc m m.dmem :=
  h.2.2.2.2.2.2.2.2.2.1

/-- `BuildPreAt.args` from `BuildPreCore` (`BuildPreCore.args`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.args
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    a.AtStart proveBuildLoc m m.dmem :=
  ProverAsm.Contract.Layout.BuildPreCore.args (h := h.core)

/-- The execution, the `Blocks`, `IN_TASK` and the blocks: off the stack, none of the runtime's, pairwise apart; the
read-only data (the vtables, the `tls_index`, the tables and constants) off the stack, none of the runtime's, apart from
them, but they may share bytes with each other (`RegionsRo`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.regions
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    RegionsRo σ m S
      (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `BuildPreAt.regions` from `BuildPreCore` (`BuildPreCore.regions`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.regions
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    RegionsRo σ m S
      (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :=
  ProverAsm.Contract.Layout.BuildPreCore.regions (h := h.core)

/-- **A region of `BuildPre`'s**, the read-only ones among them: off the stack, none of the runtime's, apart from
the GOT slots. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.entry
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  h.regions.entry hr

/-- `BuildPreAt.entry` from `BuildPreCore` (`BuildPreCore.entry`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.entry
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  ProverAsm.Contract.Layout.BuildPreCore.entry (h := h.core) (hr := hr)

/-- `buildReads`, `IN_TASK`, the blocks the fragment frees and the trace's blocks: pairwise apart. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.front_pw
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1
          r'.2 :=
  h.regions.pw

/-- `BuildPreAt.front_pw` from `BuildPreCore` (`BuildPreCore.front_pw`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.front_pw
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1
          r'.2 :=
  ProverAsm.Contract.Layout.BuildPreCore.front_pw (h := h.core)

/-- **A region of `buildReads`, `IN_TASK`, the blocks the fragment frees or the trace's blocks and a read-only one**
(a vtable, the `tls_index`, a table or a constant) are apart. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.front_apart
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {x r : BitVec 64 × Nat}
    (hx : x ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :
    Apart x.1 x.2 r.1 r.2 :=
  h.regions.cross' hx hr

/-- `BuildPreAt.front_apart` from `BuildPreCore` (`BuildPreCore.front_apart`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.front_apart
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {x r : BitVec 64 × Nat}
    (hx : x ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :
    Apart x.1 x.2 r.1 r.2 :=
  ProverAsm.Contract.Layout.BuildPreCore.front_apart (h := h.core) (hx := hx) (hr := hr)

/-- The execution, the `Blocks`, the blocks and the vtables are apart from the frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.apartFrame
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    RegionsApart [(rspOf m, 2888)]
      (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `BuildPreAt.apartFrame` from `BuildPreCore` (`BuildPreCore.apartFrame`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.apartFrame
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    RegionsApart [(rspOf m, 2888)]
      (buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :=
  ProverAsm.Contract.Layout.BuildPreCore.apartFrame (h := h.core)

/-- A region of `buildReads` or `IN_TASK`'s byte: off the stack, none of the runtime's, apart from the GOT slots
and the frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.read
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 ∧
      RegionsApart [(rspOf m, 2888)] [r] := by
  have hr' : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  obtain ⟨h1, h2, h3⟩ := h.entry hr'
  exact ⟨h1, h2, h3, fun p hp hq => h.apartFrame p hp (by
    obtain ⟨q, hq, hin⟩ := hq
    exact ⟨q, by rw [List.mem_singleton.mp hq]; exact hr', hin⟩)⟩

/-- `BuildPreAt.read` from `BuildPreCore` (`BuildPreCore.read`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.read
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 ∧
      RegionsApart [(rspOf m, 2888)] [r] :=
  ProverAsm.Contract.Layout.BuildPreCore.read (h := h.core) (hr := hr)

/-- The execution's, the `Blocks`', the program's header's and instructions' and `IN_TASK`'s bytes are data
memory. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.read_mapped
    (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)])
        : Mapped m.dmem r.1 r.2 := by
  obtain ⟨hex, ⟨pb, hpv, hops⟩, hbl, -⟩ := h.args
  simp only [buildReads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact execAt_mapped hex
  · exact hbl.1
  · exact vecAt_mapped hpv
  · exact instrs_mapped ⟨pb, hpv, hops⟩
  · exact h.2.2.2.2.2.2.2.2.1.1

/-- `BuildPreAt.read_mapped` from `BuildPreCore` (`BuildPreCore.read_mapped`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.read_mapped
    (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)])
        : Mapped m.dmem r.1 r.2 :=
  ProverAsm.Contract.Layout.BuildPreCore.read_mapped (h := h.core) (hr := hr)

/-! ## The read-only data at their labels (`labR`) -/

/-- What a region of `labR` at the start is: not wrapping, data memory, apart from the frame and `IN_TASK`, none
of the runtime's, off the stack. -/
def LabOk (σ : RtState) (S : Nat) (it : BitVec 64) (m : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped m.dmem b n ∧ RegionsApart [(rspOf m - BitVec.ofNat 64 8, 2896), (it, 1)] [(b, n)] ∧
    ∀ i < n, ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (b + BitVec.ofNat 64 i)

omit [Kraken.Labels] in
/-- A region's bytes off `rs`, each, are apart from `rs` as a whole. -/
theorem regionsApart_of_bytes {rs : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ¬ InRegions rs (b + BitVec.ofNat 64 i)) : RegionsApart rs [(b, n)] := by
  rintro p hp ⟨_, hm, hq⟩
  rw [List.mem_singleton.mp hm] at hq
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  exact h j hj hp

/-- **A region among `BuildPre`'s read-only ones** (the vtables, the `tls_index`, the tables and constants), its
bytes data memory, is a `LabOk` one. -/
theorem lab_rodCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
        buildRod)
    (hmap : Mapped m.dmem r.1 r.2) : LabOk σ S (tb + addrOf inTaskDtpoffLabel) m r.1 r.2 := by
  have hF := h.frame
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hnwF : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hr' : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
          := List.mem_append_right _ hr
  obtain ⟨⟨hnw, hap⟩, hno, -⟩ := h.entry hr'
  have hnwS : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
  have hIN : Apart (tb + addrOf inTaskDtpoffLabel) 1 r.1 r.2 :=
    h.front_apart
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))) hr
  obtain ⟨⟨hnwI, -⟩, -⟩ := h.entry
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self))) : (tb + addrOf inTaskDtpoffLabel,
          1) ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod))
  refine ⟨hnw, hmap, regionsApart_of_bytes fun i hi hp => ?_, fun i hi =>
    ⟨hno i hi, fun hs => Fragment.not_apart hnw hnwS (inR _ hi) hs hap⟩⟩
  obtain ⟨q, hq, hpq⟩ := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hp := inR r.1 hi
  rcases hq with rfl | rfl
  · have hnwf : NoWrap (rspOf m - BitVec.ofNat 64 8) 2896 := hF.noWrap
    have hfb := Fragment.fragBase_toNat (m := m) hF.1
    rw [inRange_iff hnwf] at hpq
    rw [show (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 from hfb] at hpq
    by_cases hlt : (rspOf m).toNat ≤ (r.1 + BitVec.ofNat 64 i).toNat
    · exact h.apartFrame _ ⟨_, List.mem_singleton_self _, (inRange_iff hnwF).mpr ⟨hlt, by omega⟩⟩ ⟨r, hr', hp⟩
    · refine Fragment.not_apart hnw hnwS hp ?_ hap
      rw [inRange_iff hnwS, hsub]
      omega
  · exact Fragment.not_apart hnwI hnw hpq hp hIN

/-- `lab_rod` from `BuildPreCore` (`lab_rodCore`). -/
theorem lab_rod (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
        buildRod)
    (hmap : Mapped m.dmem r.1 r.2) : LabOk σ S (tb + addrOf inTaskDtpoffLabel) m r.1 r.2 :=
  lab_rodCore (h := h.core) (hS := hS) (hr := hr) (hmap := hmap)

/-- **The statics a dispatch reads** (`TOPOLOGY`'s 20 bytes, `POOL`'s 12, `WORKER_ID`, `GLOBAL_PANIC_COUNT`): none of
the runtime's, off the stack, apart from the frame and `IN_TASK` (`SharedApart`). -/
theorem lab_staticCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {x : BitVec 64}
    (hx : InRange (addrOf topologyLabel) topoBytes x ∨ InRange (addrOf poolLabel) poolStaticBytes x ∨
      InRange cell 8 x ∨ InRange (addrOf globalPanicCountLabel) 8 x) :
    ¬ σ.own x ∧ ¬ scratchRet m S x ∧ ¬ InRegions [(rspOf m - BitVec.ofNat 64 8, 2896),
        (tb + addrOf inTaskDtpoffLabel, 1)] x := by
  obtain ⟨hret, hown, -, hreg⟩ := h.frame.sharedApart.2.2.2.1 x (.inl (.inr hx))
  refine ⟨hown, hret, fun ⟨q, hq, hin⟩ => hreg ⟨q, ?_, hin⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))))))

/-- `lab_static` from `BuildPreCore` (`lab_staticCore`). -/
theorem lab_static (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {x : BitVec 64}
    (hx : InRange (addrOf topologyLabel) topoBytes x ∨ InRange (addrOf poolLabel) poolStaticBytes x ∨
      InRange cell 8 x ∨ InRange (addrOf globalPanicCountLabel) 8 x) :
    ¬ σ.own x ∧ ¬ scratchRet m S x ∧ ¬ InRegions [(rspOf m - BitVec.ofNat 64 8, 2896),
        (tb + addrOf inTaskDtpoffLabel, 1)] x :=
  lab_staticCore (h := h.core) (hx := hx)

/-- **`.LCPI325_0`**, the first of `buildTables`: its bytes `nibbleReduceBytes` at its label, apart from the stack,
16-byte aligned. -/
theorem lcpi0_tableCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    ProverAsm.Statement.TableAt m S (".LCPI325_0", nibbleReduceBytes) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      List.mem_cons_self)))))))

/-- `lcpi0_table` from `BuildPreCore` (`lcpi0_tableCore`). -/
theorem lcpi0_table (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    ProverAsm.Statement.TableAt m S (".LCPI325_0", nibbleReduceBytes) :=
  lcpi0_tableCore (h := h.core)

/-- **`.LCPI325_0`'s 16 bytes** are a `LabOk` region. -/
theorem lcpi0_okCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) (hS : 8 ≤ S) :
    LabOk σ S (tb + addrOf inTaskDtpoffLabel) m (addrOf ".LCPI325_0") 16 := by
  have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
  have hrod : (addrOf ".LCPI325_0", nibbleReduceBytes.length) ∈ buildRod :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
      ((Kraken.label! t.1).toBitVec, t.2.length)) hts)
  exact lab_rodCore h hS (List.mem_append_right _ hrod) (lcpi0_tableCore h).2.1

/-- `lcpi0_ok` from `BuildPreCore` (`lcpi0_okCore`). -/
theorem lcpi0_ok (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) (hS : 8 ≤ S) :
    LabOk σ S (tb + addrOf inTaskDtpoffLabel) m (addrOf ".LCPI325_0") 16 :=
  lcpi0_okCore (h := h.core) (hS := hS)

omit [Kraken.Labels] in
theorem inRange_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') : InRange a n' q :=
  Nat.lt_of_lt_of_le h hn

/-- **A region of `labR` at the start** is a `LabOk` one. -/
theorem lab_okCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) (hS : 8 ≤ S)
    {q : Label × Nat × Nat} (hq : q ∈ labR) :
    LabOk σ S (tb + addrOf inTaskDtpoffLabel) m (addrOf q.1) q.2.2 := by
  have hpool := h.2.2.2.2.1
  have stat : ∀ (b : BitVec 64) (n : Nat),
      (∀ i < n, InRange (addrOf topologyLabel) topoBytes (b + BitVec.ofNat 64 i) ∨
        InRange (addrOf poolLabel) poolStaticBytes (b + BitVec.ofNat 64 i) ∨ InRange cell 8 (b + BitVec.ofNat 64 i) ∨
        InRange (addrOf globalPanicCountLabel) 8 (b + BitVec.ofNat 64 i)) →
      NoWrap b n → Mapped m.dmem b n → LabOk σ S (tb + addrOf inTaskDtpoffLabel) m b n := fun b n hd hnw hmap =>
    ⟨hnw, hmap, regionsApart_of_bytes fun i hi => (lab_staticCore h (hd i hi)).2.2,
      fun i hi => ⟨(lab_staticCore h (hd i hi)).1, (lab_staticCore h (hd i hi)).2.1⟩⟩
  have vt : ∀ l, l ∈ [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel] →
      LabOk σ S (tb + addrOf inTaskDtpoffLabel) m (addrOf l) 56 := fun l hl => by
    have hv : (addrOf l, 56) ∈ vtableRegions buildVtables :=
      List.mem_map_of_mem (f := fun v : Label × Nat => (addrOf v.1, v.2))
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l => (l, 56)) hl)))
    exact lab_rodCore h hS (List.mem_append_left _ (List.mem_append_left _ hv))
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hv)))).1
  simp only [labR, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stat _ 20 (fun i hi => .inl (inR _ hi)) h.frame.sharedApart.2.1
      (hpool.topoMapped)
  · exact stat _ 12 (fun i hi => .inr (.inl (inR _ hi))) h.frame.sharedApart.2.2.1 hpool.mapped
  · -- `GLOBAL_PANIC_COUNT`: `PanicFree`'s word not wrapping, the pool's mapped word, `SharedApart`
    obtain ⟨⟨hnw, -⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact stat _ 8 (fun i hi => .inr (.inr (.inr (inR _ hi)))) hnw hpool.noPanic.1
  · -- `GLOBAL_COLUMN_BASES`: one of the tables
    have ht : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
        buildTables :=
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hts : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
        buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
          tableFillTables ++ keccakPaddingTables :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ht))))
    have hlen : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
    have hrod : (addrOf globalColumnBasesLabel, 48) ∈ buildRod := by
      rw [← hlen]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
        ((Kraken.label! t.1).toBitVec, t.2.length)) hts)
    have hmap := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hts)).2.1
    rw [hlen] at hmap
    exact lab_rodCore h hS (List.mem_append_right _ hrod) hmap
  all_goals exact vt _ (by simp)

/-- `lab_ok` from `BuildPreCore` (`lab_okCore`). -/
theorem lab_ok (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) (hS : 8 ≤ S)
    {q : Label × Nat × Nat} (hq : q ∈ labR) :
    LabOk σ S (tb + addrOf inTaskDtpoffLabel) m (addrOf q.1) q.2.2 :=
  lab_okCore (h := h.core) (hS := hS) (hq := hq)

end

/-! ## The start's ghosts and regions -/

section
variable [Kraken.Labels]

/-- The ghosts at the start `m`, `IN_TASK` at `it`: the fixed ones; the bases of the execution (18), the `Blocks`
(19) and `malloc`'s GOT slot (20); the program's length, the frame word `112` (21); `IN_TASK`'s base (56); the GOT
slots of `gotS1` (57, 58, 59, 70); `labR`'s labels (71 to 76, 80 to 82). -/
def startG (it : BitVec 64) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => proveBuildLoc.exec m
  | 19 => proveBuildLoc.blocks m
  | 20 => gotAddr "malloc"
  | 21 => word m.dmem (frameAt m 112)
  | 56 => it
  | 57 => gotAddr "free"
  | 58 => gotAddr "syscall"
  | 59 => gotAddr "memset"
  | 70 => gotAddr "memcpy"
  | 71 => addrOf arithVtableLabel
  | 72 => addrOf setVtableLabel
  | 73 => addrOf derefVtableLabel
  | 74 => addrOf jumpVtableLabel
  | 75 => addrOf keccakVtableLabel
  | 76 => addrOf globalColumnBasesLabel
  | 80 => addrOf topologyLabel
  | 81 => addrOf poolLabel
  | 82 => addrOf globalPanicCountLabel
  | _ => 0

/-- S1's regions at the start `m`, `IN_TASK` at `it`: the frame from RSP − 8, the execution, the `Blocks`,
`malloc`'s GOT slot, `IN_TASK`'s byte, the GOT slots of `gotS1`, `labR`'s regions, the program's header. -/
def buildRegions (it : BitVec 64) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 8, 2896), (proveBuildLoc.exec m, 296), (proveBuildLoc.blocks m, 24)] ++
    [(gotAddr "malloc", 8), (it, 1)] ++ gotS1.map (fun l => (gotAddr l, 8)) ++
    labR.map (fun q => (addrOf q.1, q.2.2)) ++ [(proveBuildLoc.program m, 24)]

theorem c0_regions (it : BitVec 64) (m : MachineData) : c0.regions (startG it m) = buildRegions it m := rfl

/-- The fragment's outer memory, `IN_TASK` at `it`: what code that dispatches may write from `m0`, but S1's
regions. -/
def OutB (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (it : BitVec 64)
    (m0 : MachineData) (p : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 p ∧ ¬ InRegions (buildRegions it m0) p

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **S1's regions at the start** are none of the runtime's, data memory, and above the `S - 8` bytes of stack
below the frame that the fragment's callees use. -/
theorem b_offCore (h : BuildPreCore cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  have hF := h.frame
  have hRt := h.rtPre
  have hstk := hRt.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hl := (rspOf m0).isLt
  obtain ⟨r, hr, hin⟩ := hp
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  have rd : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
      1)] → InRange r.1 r.2 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
    intro r hr hin
    obtain ⟨hoff, hno, -, -⟩ := h.read hr
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hoff.1 hin
    refine ⟨hno i hi, h.read_mapped hr i hi, fun hb => ?_⟩
    have hin' := (inRange_iff hoff.1).mp hin
    have hap := hoff.2
    unfold Apart at hap
    rw [hsub] at hap
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
    omega
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
    intro l hl hin
    obtain ⟨hw, hnw, hno⟩ := hRt.2.2.2.2.1.1 _ hl
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
    refine ⟨hno i hi, hw.1 i hi, fun hb => hRt.2.2.2.2.2 _ hl i hi ?_⟩
    unfold scratchRet InRange at *
    omega
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨q, hq, rfl⟩) | rfl)
  · have hfr : Fragment.InFrag m0 2888 p := hin
    exact ⟨(hF.byte hfr).1, hF.isSome hstk hS hfr, hF.not_below hstk hfr⟩
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rd (List.mem_append_right _ List.mem_cons_self) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · obtain ⟨-, hmap, -, hby⟩ := lab_okCore h hS hq
    obtain ⟨i, hi, rfl⟩ := inRange_eq hin
    refine ⟨(hby i hi).1, hmap i hi, fun hb => (hby i hi).2 (inRange_mono hb (by omega))⟩
  · exact rd (by simp [buildReads]) hin

/-- `b_off` from `BuildPreCore` (`b_offCore`). -/
theorem b_off (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p :=
  b_offCore (h := h.core) (hS := hS) (hp := hp)

/-- The runtime's memory at the start is outer memory. -/
theorem outB_own (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : σ0.own p) : OutB S σ0 pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 p :=
  ⟨.inr (.inl hp), fun hk => (b_off h hS hk).1 hp⟩

/-- The stack below the frame is outer memory. -/
theorem outB_below (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p) :
    OutB S σ0 pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 p :=
  ⟨.inl (Nat.lt_of_lt_of_le hp (Nat.sub_le S 8)), fun hk => (b_off h hS hk).2.2 hp⟩

/-- What was not data memory at the start is outer memory. -/
theorem outB_unm (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : (m0.dmem.get? p).isNone) : OutB S σ0 pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 p := by
  refine ⟨.inr (.inr (.inl hp)), fun hk => ?_⟩
  have := (b_off h hS hk).2.1
  rw [Option.isNone_iff_eq_none.mp hp] at this
  cases this

end

/-! ## The frame's aligned slots -/

/-- **The frame's aligned slots** (`frameAligned`) at any cut whose region 0 is the frame, from RSP `0` modulo
`16`. -/
theorem frameAligned_ok [Kraken.Labels] {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat)
    (hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64) (h16 : (rspOf m0).toNat % 16 = 0) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 8, 2896)) :
    ∀ q ∈ frameAligned, (q.1.eval env).toNat < q.2 := by
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have one : ∀ o, 8 ≤ o → o < 2896 → (o - 8) % 16 = 0 →
      ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := fun o h1 h2 h3 => by
    show (BinOp.apply .and .W64 ((Sym.ptr 0 (o : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr h0 o]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  intro q hq
  simp only [frameAligned, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact one 168 (by omega) (by omega) (by omega)
  · exact one 696 (by omega) (by omega) (by omega)
  · exact one 1352 (by omega) (by omega) (by omega)

end

end ProverAsm.Layout.X64.Build
