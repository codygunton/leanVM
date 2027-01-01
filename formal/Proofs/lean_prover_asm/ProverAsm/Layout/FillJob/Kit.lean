module

public import ProverAsm.Contract.Layout.FillStops
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.X64.CallRule

/-!
# The fills' jobs: the shared kit

The five `FillCtx::runs` trampolines (`tableFillVtables`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`,
`KECCAK`) publish one job each (`fillJob`): task `t` fills rows `[32 t, min (32 (t + 1)) height)` of every window of
the height (`fillEff`, a chunked word fill, `wordsEff` of `RUN = 32` words a chunk). This module states what the
five share, apart from the machine:

- the effect as a chunked word fill (`fillEff_eq`) over the windows' addresses (`fillAddrs`) and the model's words
  (`fillVal`), each claim's footprint its rows (`fillW`) inside the windows (`fillW_windows`), apart from those of a
  claim of a disjoint range (`fillW_apart`), the claims confined to it (`fill_confined`);
- what the claims read (`FillRd`) and the job's bytes (`FillBytes`), `TABLES`' buffers (`gPowBlocks`, a function of
  `TABLES`' 56 bytes, `gPowBlocks_congr`) included;
- a block's rows (`blockOut`) and the contract of a trampoline's inlined block closure (`FillBlockIn`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The addresses of the windows of the height, the ones a fill writes. -/
def fillAddrs (kind : TableKind) (a : FillArgs) : List (BitVec 64) := (fillCols kind a).map (·.1)

/-- The words a fill writes: word `j` of window `c` of the height, the model's column's row `j`. -/
def fillVal (kind : TableKind) (a : FillArgs) : Nat → Nat → BitVec 64 := fun c j ↦ kWord
    (((fillCols kind a).getD c default).2.getD j 0)

/-- **A fill's effect is a chunked word fill** of `RUN` words a chunk. -/
theorem fillEff_eq (kind : TableKind) (a : FillArgs) : fillEff kind a = wordsEff (fillAddrs kind a) runRows a.height
    (fillVal kind a) := rfl

/-- A claim's footprint: its rows of every window of the height. -/
def fillW (kind : TableKind) (a : FillArgs) : Claim → BitVec 64 → Prop := wordsW (fillAddrs kind a) runRows a.height

/-- The windows of the height's bytes. -/
def fillWindows (kind : TableKind) (a : FillArgs) : List (BitVec 64 × Nat) := (fillCols kind a).map fun x ↦ (x.1,
    8 * a.height)

/-- The windows of the height's layout, as `FillInv`'s `ColumnsOut` states it: none wraps around, pairwise
apart. -/
structure FillLayout (kind : TableKind) (a : FillArgs) : Prop where
  noWrap : ∀ c ∈ fillAddrs kind a, NoWrap c (8 * a.height)
  apart : ((fillAddrs kind a).map fun c ↦ (c, 8 * a.height)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)

variable {kind : TableKind} {a : FillArgs}

theorem FillLayout.of_columnsOut {d : DataMem}
    (h : ColumnsOut d (fillAddrs kind a) a.height []) : FillLayout kind a :=
  ⟨fun c hc ↦ (h.1 c hc).2, h.2.1⟩

theorem fillWindows_eq : fillWindows kind a = (fillAddrs kind a).map fun c ↦ (c, 8 * a.height) := by
  simp [fillWindows, fillAddrs]

/-- **A claim's footprint is in the windows of the height.** -/
theorem fillW_windows {c : Claim} {p : BitVec 64} (h : fillW kind a c p) : InRegions (fillWindows kind a) p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨((fillAddrs kind a).getD k 0, 8 * a.height), ?_, hk.inRange (Nat.min_le_right _ _)⟩
  rw [fillWindows_eq]
  exact List.mem_map.mpr ⟨_, getD_mem hk.1, rfl⟩

/-- **The claims are confined to their rows**, read nothing, and leave `WORKER_ID`'s word, off the windows. -/
theorem fill_confined (hl : FillLayout kind a) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i)) :
    Confined (fillEff kind a) (fillW kind a) (fun _ _ ↦ False) cell :=
  words_confined hl.noWrap hl.apart fun c hc i hi h ↦
    hcell i hi ⟨(c, 8 * a.height), by rw [fillWindows_eq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, h⟩

/-- **Claims of disjoint ranges write disjoint rows.** -/
theorem fillW_apart (hl : FillLayout kind a) {c c' : Claim} (hc : RangesApart c c') {p : BitVec 64}
    (h : fillW kind a c p) : ¬ fillW kind a c' p :=
  wordsW_apart hl.noWrap hl.apart hc h

/-- **A claim leaves the bytes off its rows.** -/
theorem fillEff_get?_not (hl : FillLayout kind a) (c : Claim) (d : DataMem) {p : BitVec 64}
    (h : ¬ fillW kind a c p) : (fillEff kind a c d).get? p = d.get? p :=
  get?_wordsEff_not hl.noWrap c d fun k hk ↦ h ⟨k, hk⟩

/-- **The effect reads nothing**: on the claim's rows it writes the same bytes from any memory, elsewhere it keeps
the memory's. -/
theorem fillEff_get?_congr (hl : FillLayout kind a) (c : Claim) {d d' : DataMem} {p : BitVec 64}
    (h : fillW kind a c p ∨ d.get? p = d'.get? p) :
    (fillEff kind a c d).get? p = (fillEff kind a c d').get? p := by
  by_cases hw : fillW kind a c p
  · obtain ⟨k, hk⟩ := hw
    rw [fillEff_eq kind a, get?_wordsEff_of hl.noWrap hl.apart c d hk, get?_wordsEff_of hl.noWrap hl.apart c d' hk]
  · rw [fillEff_get?_not hl c d hw, fillEff_get?_not hl c d' hw]
    exact h.resolve_left hw

end

/-! ## `TABLES`' buffers -/

@[expose] public section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Byte `i < n` from `a` is in the `n` bytes from `a`. -/
theorem inRange_off (a : BitVec 64) {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- `gPowBlocks` by its `Once` word. -/
theorem _root_.ProverAsm.Statement.Build.X64.gPowBlocks_eq (d : DataMem) : gPowBlocks d =
    if wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 then
      (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8)
    else [] := rfl

/-- **`TABLES`' buffers read only `TABLES`' 56 bytes.** -/
theorem gPowBlocks_congr {d d' : DataMem}
    (h : ∀ p, InRange (addrOf gPowTablesLabel) 56 p → d.get? p = d'.get? p) : gPowBlocks d = gPowBlocks d' := by
  have hw : ∀ o n, o + n ≤ 56 → wordOf d (off (addrOf gPowTablesLabel) o) n =
      wordOf d' (off (addrOf gPowTablesLabel) o) n := fun o n hon ↦
    wordOf_congr fun i hi ↦ h _ (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ (by omega))
  have h48 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = wordOf d' (addrOf gPowTablesLabel + 48#64) 4 :=
    hw 48 4 (by decide)
  have hblk : ((List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8)) =
      (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d' (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d' (off (addrOf gPowTablesLabel) (24 * k)) 8) :=
    List.map_congr_left fun k hk ↦ by
      have hk2 : k < 2 := List.mem_range.mp hk
      rw [hw (24 * k + 8) 8 (by omega), hw (24 * k) 8 (by omega)]
  rw [gPowBlocks_eq, gPowBlocks_eq]
  simp only [h48, hblk]

/-- **Whether `TABLES` is built reads only `TABLES`' 56 bytes.** -/
theorem tablesBuilt_congr {d d' : DataMem}
    (h : ∀ p, InRange (addrOf gPowTablesLabel) 56 p → d.get? p = d'.get? p) : TablesBuilt d ↔ TablesBuilt d' := by
  unfold TablesBuilt
  rw [wordOf_congr fun i hi ↦ h _ (by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off _ (by omega))]

/-- **What a fill's claims read**: the job's fixed bytes (`FillReads`), `TABLES`' buffers `tb`, `memcpy`'s GOT slot.
-/
def FillRd (kind : TableKind) (y : FillEnv) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop :=
  FillReads kind y a p ∨ InRegions tb p ∨ CallGot p

/-- **A fill's job's bytes**: the windows, what the claims read at fixed places, `TABLES`' buffers `tb`. -/
def FillBytes (kind : TableKind) (y : FillEnv) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop :=
  FillJ kind y a p ∨ InRegions tb p

end


/-! ## A block's rows: the trampolines' inlined `cols` closures

Each trampoline runs, for each task `t`, one block of `RUN` rows: it copies the padding row into a buffer of its frame
(`[[F64; RUN]; N]`, column `c`'s words at `256 c`), runs the table's block closure (`FillCtx::cols`' closure for
`XOR`, `MUL`, `SET`, `DEREF`, `JumpTable::fill`'s, `KeccakTable::fill`'s, inlined), then streams each column into its
window. `FillBlockIn` is the contract of the inlined block closure, a piece of the trampoline's code between two of
its directives: the buffer becomes the model's block (`blockOut`); each step reads only what a claim reads (`FillRd`),
the stack and the frame, and writes only the stack and the frame. `TABLES` is built (`FillInv`), so the piece does not
call `OnceLock::initialize`. -/

@[expose] public section
open ProverAsm.Model.Witness.Tables (FillCtx Buf colsBlock arithRow setRowOf derefRow jumpBlock keccakBlock)
open ProverAsm.Statement.Commit (KsAt)

/-- The table's block closure (`TableKind.fill`'s `f` for `FillCtx.runs`). -/
def fillBlockFn (kind : TableKind) (ctx : FillCtx) :
    Nat → Nat → Buf kind.nCommittedColumns → Buf kind.nCommittedColumns :=
  match kind with
  | .arith isXor => colsBlock fun x ↦ arithRow ctx ((if isXor then ctx.trace.xor else ctx.trace.mul).getD x default)
  | .set => colsBlock fun x ↦ setRowOf ctx (ctx.trace.set.getD x default)
  | .deref => colsBlock fun x ↦ derefRow ctx (ctx.trace.deref.getD x default)
  | .jump => jumpBlock ctx
  | .keccak => keccakBlock ctx

/-- The padding block: column `c` the padding row's `c`, `RUN` times (`FillCtx.runs`' `padding`). -/
def padBuf (kind : TableKind) : Buf kind.nCommittedColumns :=
  Vector.ofFn fun c ↦ Vector.replicate runRows (kind.padding.getD c.val 0)

/-- **Block `t`'s buffer** as `fillBlock` streams it: the padding block, its trace rows written by the closure. -/
def blockOut (kind : TableKind) (a : FillArgs) (t : Nat) : Buf kind.nCommittedColumns :=
  let start := t * runRows
  let len := min runRows (a.height - start)
  let nRows := fillRows kind a.trace
  if start < nRows then fillBlockFn kind (a.ctx kind) start (min len (nRows - start)) (padBuf kind)
  else padBuf kind

/-- A block's buffer at `b`: column `c`'s `RUN` words at `b + 256 c`. -/
def BufAt {N : Nat} (d : DataMem) (b : BitVec 64) (buf : Buf N) : Prop :=
  ∀ c (h : c < N), KsAt d (b + BitVec.ofNat 64 (8 * runRows * c)) buf[c].toList

/-- The frame's word at offset `o` holds `v`. -/
def slotAt (m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) 8 v

variable [Kraken.Labels]

/-- What the block closure's piece starts from, at state `m`: the trampoline's frame at RSP (`FrameAt`, the kind's
live slots: the environment's words, the task), the job's invariant, the padding block in the buffer at `bufOff`, a
task of the height, `S` bytes of stack below the frame, the direction flag clear; the frame and the stack apart from
the job's bytes, the frame mapped and not wrapping; RSP 16-byte aligned (each trampoline is entered with RSP `8`
modulo
`16`, then pushes 48 bytes and subtracts `8` modulo `16` more: `4096 + 88`, `2328`, `4096 + 72`, `3928`; `KECCAK`'s
aligns RSP down to `32`). -/
def FillBlockPre (S frameSize bufOff : Nat) (kind : TableKind)
    (FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop) (y : FillEnv) (a : FillArgs)
    (tb : List (BitVec 64 × Nat)) (t : Nat) (m : MachineData) : Prop :=
  FrameAt y a t m ∧ FillInv kind y a tb m.dmem ∧
    BufAt m.dmem (rspOf m + BitVec.ofNat 64 bufOff) (padBuf kind) ∧ t * runRows < a.height ∧
    StackOk m S ∧ m.df = false ∧
    (∀ p, scratchRet m S p ∨ InRange (rspOf m) frameSize p → ¬ FillBytes kind y a tb p) ∧
    Mapped m.dmem (rspOf m) frameSize ∧ NoWrap (rspOf m) frameSize ∧ (rspOf m).toNat % 16 = 0

/-- Where the block closure's piece ends, from `m` to `m'`: RSP and the direction flag as before, memory kept
mapped; block `t` in the buffer (`blockOut`); the frame's live slots `keep` (offsets and byte counts) and the
registers live across the piece's end `regs` as before; memory changed only on the stack and in the frame. -/
def FillBlockPost (S frameSize bufOff : Nat) (keep : List (Nat × Nat)) (regs : List Reg64) (kind : TableKind)
    (a : FillArgs) (t : Nat) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ m'.df = false ∧ Kept m.dmem m'.dmem ∧
    BufAt m'.dmem (rspOf m + BitVec.ofNat 64 bufOff) (blockOut kind a t) ∧
    (∀ o ∈ keep, ∀ i < o.2, m'.dmem.get? (rspOf m + BitVec.ofNat 64 (o.1 + i)) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 (o.1 + i))) ∧ (∀ r ∈ regs, reg m' r = reg m r) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ scratch m S p ∨ InRange (rspOf m) frameSize p)

/-- The stack of the block closure's piece: `S` bytes below its frame, and the frame. -/
def BlockStk (S frameSize : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  scratchRet m S p ∨ InRange (rspOf m) frameSize p

/-- **The block closure's contract**, a table's: the piece of its trampoline (placed at `k`) from directive `hd`
(the buffer just filled with the padding block) to directive `tl` (the streaming of the buffer into the windows),
or to a stop of `Stp` (`FillStop`), with a frame of `frameSize` bytes from RSP, the buffer at `bufOff`, the live slots
`keep`, the registers `regs`
live across `tl` and the frame's layout `FrameAt`, on every job and task; each step reads what a claim reads and the
piece's stack, and writes only its stack. -/
def FillBlockIn [Host] (rt : Runtime) (S : Nat) (kind : TableKind) (k hd tl frameSize bufOff : Nat)
    (keep : List (Nat × Nat)) (regs : List Reg64) (FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop) :
    Prop :=
  ∀ y a tb t m Stp, FillStop a.trace a.prog Stp → FillBlockPre S frameSize bufOff kind FrameAt y a tb t m →
    Eventually (RunStepIn Host.exe rt.loose (fun p ↦ FillRd kind y a tb p ∨ BlockStk S frameSize m p)
        (BlockStk S frameSize m))
      (fun st ↦ (st.pc = Host.addrOf (k + tl) ∧ FillBlockPost S frameSize bufOff keep regs kind a t m st.data) ∨
        Stp st) ⟨m, Host.addrOf (k + hd)⟩

end

end ProverAsm.Contract.Layout
