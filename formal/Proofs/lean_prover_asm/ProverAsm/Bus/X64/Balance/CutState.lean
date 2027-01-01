module

public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Contract.Bus.LeafLayout
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks
public import ProverAsm.Model.Bus.Leaves.Phase

/-!
# The machine at the cuts of `leaf::prove_balance` (x86-64)

The full state at the places where the proof of `prove_balance` is cut, one structure for each, so that each stretch is a theorem of its own: from one structure to the next.

| Cut | Directive | State |
| --- | --- | --- |
| the entry | 0 | `AtEntry` |
| the seventeen challenges are drawn | 776 | `AtDrawn` |
| the sides' `LeafBlock`s are built | 1195 | `AtBlocks` |
| the nine levels have their buffers | 1584 | `AtLevels` |
| the groups are built, the first call of the tasks' `next` | 2280 | `AtGroups` |
| the tasks are collected, the dispatch starts | 2457 | `AtTasks` |
| the dispatch is over, `IN_TASK` is clear again | 2588 | `AtFilled` |
| the serial pass is over, every leaf and every product is written | 3089 | `AtLeaves` |
| the entry of `prove_products_with`, which directive 3466 calls | | `AtProducts` |
| its return | 3467 | `AtPoint` |
| the forms of `l` sides are made (`l` is 1 or 2) | 3871, 4367 | `AtForms` |
| the head of the loop over the sides, `l` sides are decomposed | 4805 | `AtSide` |
| the end of that loop | 5321 | `AtClaims` |
| the head of the share's loop, `r` rounds are done | 5576 | `AtRound` |
| the end of that loop | 5907 | `AtFolded` |
| the return to the caller | | `AtReturn` |

**An offset is the assembly's**: `bf m0 o` is the address that the code writes as `o(%rsp)`.

**The heap blocks of the frame are one explicit list**: the `ProverState`'s blocks, then those of the objects that the structure names (`...blocks`). `OwnOk` says of the list that its blocks are live, pairwise apart and off the
stack, so two objects never share a buffer, and the block that a `free` takes is in the list with the address and the size of its allocation.

**What is dead is not stated.** A word that no field names may have any value: the code writes it before it reads it, or a callee that gets its address writes it, or it is moved and never used, as the fields of an
iterator that is `None`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus.BalanceCallees (TasksIt TasksItAt)
open ProverAsm.Contract.Bus.Callees (LeafBlockAt SlotsAt)
open ProverAsm.Statement.Whir (VecUsizesAt)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Bus.X64.Balance.Decompose (push pull count sideBlks sideLay sideBeta forms0 sidesRun)
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim dot)

@[expose] public section

/-! ## The call -/

/-- The call `a` of `prove_balance`, entered at `m0` with `S` bytes of stack, the runtime at `σ`, the pool and the scratches. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  tb : BitVec 64
  cell : BitVec 64
  sc : Scratches
  a : BalanceArgs
  m0 : MachineData

/-- **The entry.** Besides the row's premise (`call`):

- `bytecode`: the stacked bytecode is the slice of a `Vec<u64>`, so its address is aligned and not null. `LeafBlock::fill` reads the bytecode's columns as it reads the committed ones, and asks this of each.
- `inputsOff`, `vtablesOff`: the inputs and the jobs' vtables are none of the bytes that the pool and its threads use, and not `IN_TASK`: a dispatch writes such bytes. -/
structure AtEntry [Kraken.Labels] (c : Call) : Prop where
  call : BalanceCall c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0
  bytecode : BitVec.ofNat 64 (stackArg c.m0 4) ≠ 0 ∧ (BitVec.ofNat 64 (stackArg c.m0 4)).toNat % 8 = 0
  inputsOff : ∀ q, c.a.inputs q → ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q) ∧ q ≠ c.tb + addrOf inTaskDtpoffLabel
  vtablesOff : ∀ q, InRegions (vtableRegions (dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables))) q →
    ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q) ∧ q ≠ c.tb + addrOf inTaskDtpoffLabel

/-! ## Memory -/

/-- The frame's word at `o(%rsp)` is `v`. -/
abbrev FW (c : Call) (m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (bf c.m0 o) 8 v

/-- The block of a `Vec` with the buffer `b` (address, capacity), `n` bytes an element: none at capacity `0`. -/
def vb (n : Nat) (b : BitVec 64 × Nat) : List (BitVec 64 × Nat) := if b.2 = 0 then [] else [(b.1, n * b.2)]

/-- The header of a `Vec` at `a`: the buffer `b` (address, capacity) and `len` elements. -/
def VecOf (d : DataMem) (a : BitVec 64) (b : BitVec 64 × Nat) (len : Nat) : Prop := VecAt d a b.1 len ∧ UsizeAt d a b.2

/-- **The transcript**: the `ProverState` of the call, with the sponge `sp`, the proof longer by `bytes` and in the buffer `pv`, no grind's challenge waiting. -/
def Sent (c : Call) (pv : VecHdr) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (m : MachineData) : Prop :=
  sp.ground = none ∧ TranscriptTier.ProverStateAt σ' m.dmem (balancePs c.m0) sp (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv }

/-- The heap blocks of the `ProverState`, with the proof in the buffer `pv`. -/
def psBlocks (c : Call) (pv : VecHdr) : List (BitVec 64 × Nat) := ({ c.a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks

/-- **What each cut keeps of the call**, RSP `δ` below the body's, the blocks `own` held: what a cut in any such function keeps (`CallKept`; the function may take the `ProverState`'s blocks), and that no byte of the
hole got mapped. That the inputs are as at the entry follows (`Body.inputs`). -/
structure Body [Kraken.Labels] (c : Call) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (δ : Nat) (m : MachineData) : Prop where
  call : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc (2456 + δ) c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines own m
  hole : HoleKept c.m0 m

/-! ## The weights, the bytecode's columns and the layouts -/

/-- The blocks that the function makes first and frees last: `w`, the slices of the bytecode's columns (`public`), the count side's weights, and for each side its layout's offsets. -/
structure Fix where
  w : BitVec 64
  pub : BitVec 64
  cw : BitVec 64
  offs : Nat → BitVec 64

/-- The blocks of `w`, of `public` and of the layouts. -/
def Fix.blocks0 (F : Fix) (a : BalanceArgs) : List (BitVec 64 × Nat) :=
  [(F.w, 384), (F.pub, 256)] ++ (List.range 3).flatMap fun l ↦ vb 8 (F.offs l, (sideBlks a l).length)

/-- These and the count side's weights. -/
def Fix.blocks (F : Fix) (a : BalanceArgs) : List (BitVec 64 × Nat) := (F.cw, 384) :: F.blocks0 a

/-- The stacked bytecode's sixteen columns. -/
def pubCols (a : BalanceArgs) : List (List K) := (ProverAsm.Model.Bus.Leaves.publicCols a.L.bytecode.toArray).toList.map Array.toList

/-- Where they are. -/
def pubBufs (c : Call) : List (BitVec 64) := (List.range (2 ^ busBits)).map fun s ↦ off (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * (s * 2 ^ c.a.L.logBytecode))

/-- **The words that the cuts up to the share's loop have**: the addresses of `public`, of the `ProverState`'s sponge and of the result, the layouts' offsets, and what `public` holds. -/
structure Words0 (c : Call) (F : Fix) (m : MachineData) : Prop where
  pub : FW c m 600 F.pub.toNat
  sponge : FW c m 1104 (off (balancePs c.m0) 8).toNat
  out : FW c m 1288 (reg c.m0 .rdi).toNat
  offs : ∀ l < 3, VecOf m.dmem (bf c.m0 (1296 + 32 * l)) (F.offs l, (sideBlks c.a l).length) (sideBlks c.a l).length ∧
    VecUsizesAt m.dmem (bf c.m0 (1296 + 32 * l)) (F.offs l) (sideLay c.a l).offsets
  pubAt : ColsAt m.dmem F.pub (pubBufs c) (pubCols c.a)

/-- The push side's blocks, which the share's search walks: their number, their address, their bytes. -/
structure WordsP (c : Call) (m : MachineData) : Prop where
  len : FW c m 56 (push c.a).length
  ptr : FW c m 208 (reg c.m0 .rsi).toNat
  bytes : FW c m 728 (40 * (push c.a).length)

/-- Side `l`'s blocks, as the call gives them: the address. -/
def sidePtr (c : Call) : Nat → BitVec 64
  | 0 => reg c.m0 .rsi
  | 1 => reg c.m0 .rcx
  | _ => reg c.m0 .r9

/-- The weights' buffer of side `l`. -/
def Fix.sideW (F : Fix) (l : Nat) : BitVec 64 := if l = 2 then F.cw else F.w

/-- **The array of the three sides** at `1680`, 64 bytes each: the blocks, the layout's address, the weights, `β`. And what it leads to: the layouts' depth, which is the push side's for all three, the sixteen drawn weights
`w` and the count side's. -/
structure SidesOk (c : Call) (F : Fix) (w : List E) (beta : E) (m : MachineData) : Prop where
  wPtr : FW c m 592 F.w.toNat
  cwPtr : FW c m 240 F.cw.toNat
  blocks : ∀ l < 3, FW c m (1680 + 64 * l) (sidePtr c l).toNat ∧ FW c m (1688 + 64 * l) (sideBlks c.a l).length
  layout : ∀ l < 3, FW c m (1696 + 64 * l) (bf c.m0 (1296 + 32 * l)).toNat ∧ FW c m (1320 + 32 * l) (sideLay c.a l).mu
  weights : ∀ l < 3, FW c m (1704 + 64 * l) (F.sideW l).toNat ∧ FW c m (1712 + 64 * l) 16 ∧ EsAt m.dmem (F.sideW l) (Decompose.sideW w l) ∧ (Decompose.sideW w l).length = 16
  betas : ∀ l < 3, BytesAt m.dmem (bf c.m0 (1720 + 64 * l)) (sideBeta beta l).toBytes

/-- **The challenges are drawn** (directive 776). R12 has the weights, R13 the number of the bytecode's columns, R14 the push side's depth, R15 and RBP the pull side's blocks. The word at `64` is the most elements of 16 bytes
that an allocation takes. The count side's depth is its own here, and only at most the push side's. -/
structure AtDrawn [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (c.a.ps.heap.blocks ++ F.blocks0 c.a) 0 m
  sent : Sent c c.a.ps.heap.proof sp [] σ' m
  drawn : transcriptRun (busAt c.a.L c.a.colsA 0) c.a.ps.sponge = some (s, sp, [])
  r12 : reg m .r12 = F.w
  r13 : (reg m .r13).toNat = 16
  r14 : (reg m .r14).toNat = (sideLay c.a 0).mu
  r15 : reg m .r15 = reg c.m0 .rcx
  rbp : (reg m .rbp).toNat = (pull c.a).length
  words0 : Words0 c F m
  wordsP : WordsP c m
  count : FW c m 16 (reg c.m0 .r9).toNat
  limit : FW c m 64 (2 ^ 59 - 1)
  mu : ∀ l < 2, FW c m (1320 + 32 * l) (sideLay c.a l).mu
  w : EsAt m.dmem F.w s.w ∧ s.w.length = 16
  beta : BytesAt m.dmem (bf c.m0 1216) s.beta.toBytes

/-! ## The leaves -/

/-- The three sides as the model of `build_leaves` takes them, at the draws of `s`. -/
def sidesM (a : BalanceArgs) (s : BusState) : List ProverAsm.Model.Bus.Leaves.Side :=
  ProverAsm.Model.Bus.Leaves.busSides ((push a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock) ((pull a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock)
    ((count a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock) s.w.toArray s.beta

/-- The sides' `LeafBlock`s, all in one list. -/
def lbsOf (a : BalanceArgs) (s : BusState) : List LeafBlock := ProverAsm.Model.Bus.Leaves.leafBlocks (sidesM a s) a.cols.length

/-- The number of leaves that side `l` stores. -/
def lenOf (a : BalanceArgs) (s : BusState) (l : Nat) : Nat := ProverAsm.Model.Bus.Leaves.sideLen ((sidesM a s).getD l default)

/-- The shapes of the blocks of 16 rows or more. -/
def shapesM (a : BalanceArgs) (s : BusState) : List (Nat × Nat) := ProverAsm.Model.Bus.Leaves.shapes (lbsOf a s)

/-- The group of each shape. -/
def groupsM (a : BalanceArgs) (s : BusState) : List (List LeafBlock) := (shapesM a s).map (ProverAsm.Model.Bus.Leaves.group (lbsOf a s))

/-- The tasks of the dispatch. -/
def tasksM (a : BalanceArgs) (s : BusState) : List (Nat × Nat × Nat) := ProverAsm.Model.Bus.Leaves.tasks (shapesM a s) (groupsM a s)

/-- The committed columns and then the bytecode's, which a term reads. -/
def allCols (a : BalanceArgs) : Array (Array K) := a.colsA ++ ProverAsm.Model.Bus.Leaves.publicCols a.L.bytecode.toArray

/-- Level `k` of side `l`: the leaves, the products of four, the products of sixteen. -/
def levelAt (v : Levels) : Nat → Nat → Array (Option E)
  | 0 => v.values
  | 1 => v.fours
  | _ => v.sixteens

/-- The levels before any write. -/
def levels0 (a : BalanceArgs) (s : BusState) : Levels :=
  ⟨fun l ↦ Array.replicate (lenOf a s l) none, fun l ↦ Array.replicate ((lenOf a s l + 3) / 4) none, fun l ↦ Array.replicate ((lenOf a s l + 15) / 16) none⟩

/-- The levels after the dispatch. -/
def levels1 (a : BalanceArgs) (s : BusState) : Levels := (tasksM a s).foldl (ProverAsm.Model.Bus.Leaves.runTask (allCols a) (groupsM a s)) (levels0 a s)

/-- What `build_leaves` gives for side `l`. -/
def treeM (a : BalanceArgs) (s : BusState) (l : Nat) : ProverAsm.Model.Bus.Leaves.TreeLeaves :=
  ProverAsm.Model.Bus.Leaves.buildLeaves (sidesM a s) a.colsA (ProverAsm.Model.Bus.Leaves.publicCols a.L.bytecode.toArray) l

/-- The levels after the serial pass: every slot is written. -/
def levels2 (a : BalanceArgs) (s : BusState) : Levels := ⟨fun l ↦ (treeM a s l).values, fun l ↦ (treeM a s l).fours, fun l ↦ (treeM a s l).sixteens⟩

/-- The blocks of `build_leaves`: `cols ++ public`; the `LeafBlock`s' buffer, and of each block its terms' (address, capacity). -/
structure Blk where
  cols : BitVec 64
  buf : BitVec 64 × Nat
  terms : Nat → BitVec 64 × Nat

/-- The buffers of a list of `n` `LeafBlock`s: their own and their terms'. -/
def lbBlocks (buf : BitVec 64 × Nat) (terms : Nat → BitVec 64 × Nat) (n : Nat) : List (BitVec 64 × Nat) := vb 88 buf ++ (List.range n).flatMap fun j ↦ vb 48 (terms j)

def Blk.blocks (B : Blk) (a : BalanceArgs) (s : BusState) : List (BitVec 64 × Nat) := vb 16 (B.cols, a.cols.length + 16) ++ lbBlocks B.buf B.terms (lbsOf a s).length

/-- A `Vec<LeafBlock>` of `bs` at `p`, in the buffers `buf` and `terms`. -/
def LeafBlocksAt (d : DataMem) (p : BitVec 64) (buf : BitVec 64 × Nat) (terms : Nat → BitVec 64 × Nat) (bs : List LeafBlock) : Prop :=
  VecOf d p buf bs.length ∧ NoWrap buf.1 (88 * buf.2) ∧
    ∀ j (h : j < bs.length), LeafBlockAt d (off buf.1 (88 * j)) (terms j).1 bs[j] ∧ UsizeAt d (off buf.1 (88 * j)) (terms j).2 ∧ bs[j].terms.size ≤ (terms j).2

/-- **The sides' `LeafBlock`s in memory**: `cols ++ public` at `872`, the blocks at `648`, the sides' numbers of leaves at `1112`, the sides' numbers of blocks at `1896`, the number of the bytecode's columns at `1096`. -/
structure BlocksOk (c : Call) (s : BusState) (B : Blk) (m : MachineData) : Prop where
  cols : VecOf m.dmem (bf c.m0 872) (B.cols, c.a.cols.length + 16) (c.a.cols.length + 16)
  colsAt : ColsAt m.dmem B.cols (c.a.colBufs ++ pubBufs c) (c.a.cols ++ pubCols c.a)
  blocks : LeafBlocksAt m.dmem (bf c.m0 648) B.buf B.terms (lbsOf c.a s)
  lens : ∀ l < 3, FW c m (1112 + 8 * l) (lenOf c.a s l)
  counts : ∀ l < 3, FW c m (1896 + 64 * l) (sideBlks c.a l).length
  nPub : FW c m 1096 16

/-- What the cuts from 1195 to the products' call share: the draws, the sides, the frame's first words. The transcript is as the draws left it. -/
structure Base [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (bl : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  body : Body c σ' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ bl) 0 m
  sent : Sent c c.a.ps.heap.proof sp [] σ' m
  drawn : transcriptRun (busAt c.a.L c.a.colsA 0) c.a.ps.sponge = some (s, sp, [])
  words0 : Words0 c F m
  wordsP : WordsP c m
  sides : SidesOk c F s.w s.beta m

/-- **The sides' blocks are built** (directive 1195). The word at `16` is their number. -/
structure AtBlocks [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s) m
  blocks : BlocksOk c s B m
  nBlocks : FW c m 16 (lbsOf c.a s).length

/-- The buffer of level `k` of side `l`. -/
abbrev Lev := Nat → Nat → BitVec 64

/-- A level's capacity: its size, to a multiple of four. -/
def levCap (v : Levels) (k l : Nat) : Nat := ((levelAt v k l).size + 3) / 4 * 4

def levBlocks (V : Lev) (v : Levels) : List (BitVec 64 × Nat) := (List.range 3).flatMap fun k ↦ (List.range 3).flatMap fun l ↦ vb 24 (V k l, levCap v k l)

/-- Where the frame has the three `Vec`s of level `k`. -/
def levOff : Nat → Nat
  | 0 => 896
  | 1 => 736
  | _ => 976

/-- **The nine levels** `v`, each a `Vec` in the frame; a slot that `v` has as `none` may hold anything. -/
def LevelsOk (c : Call) (V : Lev) (v : Levels) (m : MachineData) : Prop :=
  ∀ k < 3, ∀ l < 3, VecOf m.dmem (bf c.m0 (levOff k + 24 * l)) (V k l, levCap v k l) (levelAt v k l).size ∧ SlotsAt m.dmem (V k l) (levelAt v k l)

/-- **The levels have their buffers** (directive 1584, the head of the scan for the first shape). R12 is the first `LeafBlock`, R13 the end of their buffer, RAX the bytes between. -/
structure AtLevels [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels0 c.a s)) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V (levels0 c.a s) m
  r12 : reg m .r12 = B.buf.1
  r13 : reg m .r13 = off B.buf.1 (88 * (lbsOf c.a s).length)
  rax : (reg m .rax).toNat = 88 * (lbsOf c.a s).length

/-- The buffers of the shapes and of the groups: the groups' own, each group's, each block's terms. -/
structure Grp where
  shapes : BitVec 64 × Nat
  buf : BitVec 64 × Nat
  bufs : Nat → BitVec 64 × Nat
  terms : Nat → Nat → BitVec 64 × Nat

def Grp.blocks (G : Grp) (gs : List (List LeafBlock)) : List (BitVec 64 × Nat) :=
  vb 16 G.shapes ++ vb 24 G.buf ++ (List.range gs.length).flatMap fun g ↦ lbBlocks (G.bufs g) (G.terms g) (gs.getD g []).length

/-- **The shapes and the groups**: the shapes' capacity at `640` and address at `672`, the groups' `Vec` at `816`. No group is empty, and the first block of each is one to fill alone (the model says both). -/
structure GroupsOk (c : Call) (G : Grp) (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (m : MachineData) : Prop where
  shapesCap : FW c m 640 G.shapes.2
  shapesPtr : FW c m 672 G.shapes.1.toNat
  shapes : shs.length ≤ G.shapes.2 ∧ PairsAt m.dmem G.shapes.1 shs
  groups : VecOf m.dmem (bf c.m0 816) G.buf gs.length ∧ NoWrap G.buf.1 (24 * G.buf.2)
  each : ∀ g (h : g < gs.length), LeafBlocksAt m.dmem (off G.buf.1 (24 * g)) (G.bufs g) (G.terms g) gs[g]

/-- **The groups are built** (directive 2280, the first call of the tasks' `next`). RDI is the place of its result, RSI the iterator, which is at its start. -/
structure AtGroups [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s)) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V (levels0 c.a s) m
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  rdi : reg m .rdi = bf c.m0 1136
  rsi : reg m .rsi = bf c.m0 1392
  iter : TasksItAt m.dmem (bf c.m0 1392) (shapesM c.a s) (groupsM c.a s) ⟨G.shapes.1, G.buf.1, 0, none⟩

/-- **The tasks** in the `Vec` at `848`, their buffer `ts`: of each its group, its first row and the row after its last. -/
def TasksOk (c : Call) (ts : BitVec 64 × Nat) (xs : List (Nat × Nat × Nat)) (m : MachineData) : Prop :=
  VecOf m.dmem (bf c.m0 848) ts xs.length ∧ NoWrap ts.1 (24 * ts.2) ∧
    ∀ i (h : i < xs.length), UsizeAt m.dmem (off ts.1 (24 * i)) xs[i].1 ∧ UsizeAt m.dmem (off ts.1 (24 * i + 8)) xs[i].2.1 ∧ UsizeAt m.dmem (off ts.1 (24 * i + 16)) xs[i].2.2

/-- **The tasks are collected** (directive 2457, before `__tls_get_addr`). R12 is their number. The job's environment is ready: at `2080` the address of its captures at `272`, which are the addresses of the tasks', of the
groups' and of the columns' `Vec`s and of the table of the levels' buffers at `1136`. -/
structure AtTasks [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V (levels0 c.a s) m
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  tasks : TasksOk c ts (tasksM c.a s) m
  r12 : (reg m .r12).toNat = (tasksM c.a s).length
  env : FW c m 2080 (bf c.m0 272).toNat
  captures : FW c m 272 (bf c.m0 848).toNat ∧ FW c m 280 (bf c.m0 816).toNat ∧ FW c m 288 (bf c.m0 872).toNat ∧ FW c m 296 (bf c.m0 1136).toNat
  table : ∀ k < 3, ∀ l < 3, FW c m (1136 + 24 * k + 8 * l) (V k l).toNat

/-- **The dispatch is over** (directive 2588), and `IN_TASK` is clear again. Every slot that a task writes is written. -/
structure AtFilled [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels1 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V (levels1 c.a s) m
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  tasks : TasksOk c ts (tasksM c.a s) m

/-- **Every leaf and every product is written** (directive 3089). The words at `32`, `64`, `224` and `232` are the `LeafBlock`s' number, end, bytes and address. -/
structure AtLeaves [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels2 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V (levels2 c.a s) m
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  tasks : TasksOk c ts (tasksM c.a s) m
  nBlocks : FW c m 32 (lbsOf c.a s).length
  stop : FW c m 64 (off B.buf.1 (88 * (lbsOf c.a s).length)).toNat
  bytes : FW c m 224 (88 * (lbsOf c.a s).length)
  first : FW c m 232 B.buf.1.toNat

/-! ## The product trees -/

/-- **The entry of `prove_products_with`**, which directive 3466 calls. `g` are its arguments: the three trees of the specification's leaves at the draws. The blocks of `build_leaves` are freed but those of `g`. -/
structure AtProducts [Host] (k : Nat) (c : Call) (F : Fix) (g : ProductsArgs) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! proveProductsLabel
  back : retOf st.data = Host.addrOf (k + 3467)
  body : Body c σ' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken) 8 st.data
  sent : Sent c c.a.ps.heap.proof sp [] σ' st.data
  drawn : transcriptRun (busAt c.a.L c.a.colsA 0) c.a.ps.sponge = some (s, sp, [])
  words0 : Words0 c F st.data
  wordsP : WordsP c st.data
  sides : SidesOk c F s.w s.beta st.data
  nPub : FW c st.data 1096 16
  call : ProductsCall c.rt (c.S - 2464) σ' c.T c.pool c.wp c.tb c.cell { c.sc with lines := lines } g st.data
  depth : g.D = busDepth c.a.L ∧ 0 < g.D
  leaves : g.P = sideLeaves c.a.L c.a.colsA s.w s.beta
  ps : g.ps = { c.a.ps with sponge := sp }
  rdi : reg st.data .rdi = bf c.m0 1392
  rsi : reg st.data .rsi = bf c.m0 272
  rdx : reg st.data .rdx = balancePs c.m0

/-- **The point** `ζ` in the `Vec` at `1392`, its buffer `z`. -/
def PointOk (c : Call) (z : BitVec 64 × Nat) (zeta : List E) (m : MachineData) : Prop := VecOf m.dmem (bf c.m0 1392) z zeta.length ∧ EsAt m.dmem z.1 zeta

/-- **The return of `prove_products_with`** (directive 3467): the point is given, and its tree's values too, which no code reads. -/
structure AtPoint [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (psBlocks c pv ++ F.blocks c.a ++ vb 24 z) 0 m
  sent : Sent c pv sp bytes σ' m
  walked : transcriptRun (busAt c.a.L c.a.colsA 1) c.a.ps.sponge = some (s, sp, bytes)
  words0 : Words0 c F m
  wordsP : WordsP c m
  sides : SidesOk c F s.w s.beta m
  nPub : FW c m 1096 16
  point : PointOk c z s.point m

/-! ## The decomposition -/

/-- The buffers of a side's six forms: their own of 432 bytes, and of each form the coefficients' and the products' (address, capacity). -/
structure FormBufs where
  buf : BitVec 64
  coeffs : Nat → BitVec 64 × Nat
  prods : Nat → BitVec 64 × Nat

def FormBufs.blocks (B : FormBufs) : List (BitVec 64 × Nat) := (B.buf, 432) :: (List.range 6).flatMap fun t ↦ vb 24 (B.coeffs t) ++ vb 40 (B.prods t)

/-- The buffers of the sides' forms, of the first `n` sides. -/
def formBlocks (Fs : Nat → FormBufs) (n : Nat) : List (BitVec 64 × Nat) := (List.range n).flatMap fun l ↦ (Fs l).blocks

/-- A `Vec<BusForm>` of the six forms `fs` at `p`. -/
def FormsAt (d : DataMem) (p : BitVec 64) (B : FormBufs) (fs : Array BusForm) : Prop :=
  VecOf d p (B.buf, 6) 6 ∧ NoWrap B.buf 432 ∧ fs.size = 6 ∧ ∀ t (h : t < fs.size), let q := off B.buf (72 * t)
    VecOf d q (B.coeffs t) fs[t].coeffs.size ∧ EsAt d (B.coeffs t).1 fs[t].coeffs.toList ∧
      VecOf d (off q 24) (B.prods t) fs[t].prods.length ∧ ProdsAt d (B.prods t).1 fs[t].prods ∧ BytesAt d (off q 48) fs[t].constant.toBytes

/-- The buffers of the claims: their own (address, capacity), and of each claim its point's. -/
structure ClaimBufs where
  buf : BitVec 64 × Nat
  points : Nat → BitVec 64

def ClaimBufs.blocks (B : ClaimBufs) (cs : List ColumnClaim) : List (BitVec 64 × Nat) := vb 56 B.buf ++ (List.range cs.length).flatMap fun i ↦ vb 24 (B.points i, (cs.getD i default).point.length)

/-- A `Vec<ColumnClaim>` of `cs` at `p`. -/
def ClaimsAt (d : DataMem) (p : BitVec 64) (B : ClaimBufs) (cs : List ColumnClaim) : Prop :=
  VecOf d p B.buf cs.length ∧ NoWrap B.buf.1 (56 * B.buf.2) ∧ ∀ i (h : i < cs.length), let q := off B.buf.1 (56 * i)
    VecOf d q (B.points i, cs[i].point.length) cs[i].point.length ∧ EsAt d (B.points i) cs[i].point ∧ UsizeAt d (off q 24) cs[i].column ∧ BytesAt d (off q 32) cs[i].value.toBytes

/-- **The forms of the first `n` sides are made, with no term yet** (directive 3871 for `n = 1`, 4367 for `n = 2`): each side's `Vec` at `272 + 24 l`. No claim yet. -/
structure AtForms [Kraken.Labels] (c : Call) (n : Nat) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (psBlocks c pv ++ F.blocks c.a ++ vb 24 z ++ formBlocks Fs n) 0 m
  sent : Sent c pv sp bytes σ' m
  walked : transcriptRun (busAt c.a.L c.a.colsA 1) c.a.ps.sponge = some (s, sp, bytes)
  words0 : Words0 c F m
  wordsP : WordsP c m
  sides : SidesOk c F s.w s.beta m
  nPub : FW c m 1096 16
  point : PointOk c z s.point m
  noClaim : FW c m 248 0 ∧ FW c m 256 8 ∧ FW c m 264 0
  forms : ∀ l < n, FormsAt m.dmem (bf c.m0 (272 + 24 * l)) (Fs l) forms0

/-- **The specification's prover in the decomposition**: the state after the product trees, then `l` sides; their forms and the claims so far. -/
def sidesAt (a : BalanceArgs) (l : Nat) : Script (BusState × List (Array BusForm) × List ColumnClaim) :=
  (busAt a.L a.colsA 1).bind fun s ↦ (sidesRun a (s.w, s.beta, s.point) l).bind fun x ↦ .ret (s, x)

/-- **`l` sides are decomposed**, with the forms `fs` and the claims `cs`: the forms at `1888 + 24 l`, those of a side to come with no term yet, the claims at `248`. -/
structure SideBody [Kraken.Labels] (c : Call) (l : Nat) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (fs : List (Array BusForm)) (cs : List ColumnClaim)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (psBlocks c pv ++ F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks cs) 0 m
  sent : Sent c pv sp bytes σ' m
  walked : transcriptRun (sidesAt c.a l) c.a.ps.sponge = some ((s, fs, cs), sp, bytes)
  words0 : Words0 c F m
  wordsP : WordsP c m
  sides : SidesOk c F s.w s.beta m
  nPub : FW c m 1096 16
  point : PointOk c z s.point m
  claims : ClaimsAt m.dmem (bf c.m0 248) Cs cs
  forms : ∀ i < 3, FormsAt m.dmem (bf c.m0 (1888 + 24 * i)) (Fs i) (if i < l then fs.getD i #[] else forms0)

/-- **The head of the loop over the sides** (directive 4805), `l` of them done. The words at `1056` and `1064` are the places that a failed bounds check would name: the code loads them, and only a panic reads them. -/
structure AtSide [Kraken.Labels] (c : Call) (l : Nat) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (fs : List (Array BusForm)) (cs : List ColumnClaim)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  side : SideBody c l F z Fs Cs pv s fs cs sp bytes σ' lines m
  range : l < 3
  offset : FW c m 224 (64 * l)
  index : FW c m 1088 l

/-- **The end of the loop over the sides** (directive 5321): all three are decomposed, and the framework's five values are sent. -/
def AtClaims [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (fs : List (Array BusForm)) (cs : List ColumnClaim)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  SideBody c 3 F z Fs Cs pv s fs cs sp bytes σ' lines m

/-! ## The bytecode's share -/

/-- **The specification's prover in the bytecode's share**: the share is sent and `r` rounds are done. The state after the framework's values, and the two tables folded at the challenges, the weights and the slots. -/
def shareAt (a : BalanceArgs) (r : Nat) : Script (BusState × Array E × Array E) :=
  (busAt a.L a.colsA 2).bind fun s ↦ let slots := bytecodeSlotsA a.L.bytecode.toArray a.L.logBytecode (s.point.take a.L.logBytecode)
    (Script.sendE (dot s.w slots.toList)).bind fun _ ↦ (sumcheckBy prodRound prodFold (List.replicate r none) (s.w.toArray, slots)).bind fun x ↦ .ret (s, x.2)

/-- What the cuts of the share have: `r` rounds are done; the tables `ws` and `ss` are in the buffers `wb` and `sb`, each as long as its capacity; the point, the claims and the forms are as the result takes them. -/
structure ShareBody [Kraken.Labels] (c : Call) (r : Nat) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (wb sb : BitVec 64) (pv : VecHdr) (s : BusState) (ws ss : Array E)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (psBlocks c pv ++ F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims ++ [(wb, 24 * ws.size), (sb, 24 * ss.size)]) 0 m
  sent : Sent c pv sp bytes σ' m
  walked : transcriptRun (shareAt c.a r) c.a.ps.sponge = some ((s, ws, ss), sp, bytes)
  size : ws.size = 2 ^ (4 - r) ∧ ss.size = 2 ^ (4 - r)
  words0 : Words0 c F m
  wPtr : FW c m 592 F.w.toNat
  cwPtr : FW c m 240 F.cw.toNat
  point : PointOk c z s.point m
  claims : ClaimsAt m.dmem (bf c.m0 248) Cs (busProofOf c.a s).claims
  forms : ∀ l < 3, FormsAt m.dmem (bf c.m0 (1888 + 24 * l)) (Fs l) (sideForms c.a s l)
  weights : EsAt m.dmem wb ws.toList
  slots : EsAt m.dmem sb ss.toList

/-- **The head of the share's loop** (directive 5576), `r` rounds done. R15 and R12 are the weights' buffer and number, RBX and RBP the slots'. The words at `208` and `16` are the two capacities, `64` the round. -/
structure AtRound [Kraken.Labels] (c : Call) (r : Nat) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (wb sb : BitVec 64) (pv : VecHdr) (s : BusState) (ws ss : Array E)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  share : ShareBody c r F z Fs Cs wb sb pv s ws ss sp bytes σ' lines m
  range : r < 4
  r15 : reg m .r15 = wb
  r12 : (reg m .r12).toNat = ws.size
  rbx : reg m .rbx = sb
  rbp : (reg m .rbp).toNat = ss.size
  weightsCap : FW c m 208 ws.size
  slotsCap : FW c m 16 ss.size
  round : FW c m 64 r

/-- **The end of the share's loop** (directive 5907): one weight and one slot are left. R13 is the weights' buffer, its capacity at `32`; the slots' buffer is at `56`, its capacity in R14 and its length in RBP. -/
structure AtFolded [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (wb sb : BitVec 64) (pv : VecHdr) (s : BusState) (ws ss : Array E)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  share : ShareBody c 4 F z Fs Cs wb sb pv s ws ss sp bytes σ' lines m
  r13 : reg m .r13 = wb
  r14 : (reg m .r14).toNat = ss.size
  rbp : (reg m .rbp).toNat = ss.size
  weightsCap : FW c m 32 ws.size
  slots : FW c m 56 sb.toNat

/-! ## The return -/

/-- **The return**: the bus is done, the result holds the claims, the point and the forms, and the blocks that are held are the `ProverState`'s and the result's.
`kept`: data memory of the entry is data memory still, but for the runtime's and the `ProverState`'s old blocks, which a `send` may give back. -/
structure AtReturn [Kraken.Labels] (c : Call) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (st : MachineState) : Prop where
  back : Back c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) c.m0 σ'
    (psBlocks c pv ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims) st
  kept : KeptOff (fun q ↦ RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions c.a.ps.heap.blocks q) c.m0.dmem st.data.dmem
  sent : Sent c pv sp bytes σ' st.data
  walked : transcriptRun (busAt c.a.L c.a.colsA 3) c.a.ps.sponge = some (s, sp, bytes)
  claims : ClaimsAt st.data.dmem (reg c.m0 .rdi) Cs (busProofOf c.a s).claims
  point : VecOf st.data.dmem (off (reg c.m0 .rdi) 24) z s.point.length ∧ EsAt st.data.dmem z.1 s.point
  forms : ∀ l < 3, FormsAt st.data.dmem (off (reg c.m0 .rdi) (48 + 24 * l)) (Fs l) (sideForms c.a s l)

end

end ProverAsm.Bus.X64.Balance.CutState
