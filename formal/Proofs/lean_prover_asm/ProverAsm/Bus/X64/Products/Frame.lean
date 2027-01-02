module

public import ProverAsm.Bus.X64.Products.RowText
import ProverAsm.Heavy

/-!
# The state of `gkr::prove_products_with` at the borders of its parts

The function has seven places where its proof is cut. A part of the proof goes from one place to the next, or to a refused allocation (`Part`).

| directive | place | state |
|---|---|---|
| 310 | head of the loop that builds the three trees' levels | `BuildHead t` |
| 1207 | the levels are built | `RootHead` |
| 1457 | head of the loop over the steps | `StepHead j` |
| 5159 | head of the loop over the rounds of a step of two levels | `RoundHead j r` |
| 2689 | the rounds are done, the children come | `ChildHead j` |
| 1358 | the walk is done | `EndHead` |

Each state has all that the code after it reads and all heap blocks that the frame owns, each block once (`OwnOk` has them apart). A word of the frame that a place does not name is not read after it, or it is read only
on the way to a panic that the proof excludes. `Fixed` and `Ends` have the words that no step changes. The addresses are those of `gf`, and all words of the frame are below 3072.

**Conditions not shown together**: no example state meets a head yet, with one thread or with more.
-/

namespace ProverAsm.Bus.X64.Products.Frame

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-! ## The heap blocks of the frame -/

/-- A `Vec`'s buffer: its address and its capacity in elements. -/
structure Buf where
  ptr : BitVec 64
  cap : Nat

/-- The heap block of the buffer, for elements of `size` bytes: none where the capacity is `0`. -/
def Buf.block (b : Buf) (size : Nat) : List (BitVec 64 × Nat) := if b.cap = 0 then [] else [(b.ptr, size * b.cap)]

/-- **A `Vec` of `n` elements at `a` with the buffer `b`**: its capacity, its pointer (not null, a multiple of `8`), its length. -/
structure Buf.At (b : Buf) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop where
  cap : UsizeAt d a b.cap
  ptr : UsizeAt d (off a 8) b.ptr.toNat
  len : UsizeAt d (off a 16) n
  le : n ≤ b.cap
  small : b.cap < 2 ^ 63
  ne : b.ptr ≠ 0
  aligned : b.ptr.toNat % 8 = 0

/-- **The buffers that the frame owns outside a step**: each tree's copy of its runs of ones, its `Vec` of levels, its levels; the proof's. -/
structure Bufs where
  runs : Fin 3 → BitVec 64
  outer : Fin 3 → Buf
  level : Fin 3 → Nat → Buf
  proof : TranscriptTier.VecHdr

/-- The blocks of the three copies of the runs. -/
def Bufs.runBlocks (B : Bufs) (g : ProductsArgs) : List (BitVec 64 × Nat) := (List.finRange 3).flatMap fun t ↦ (Buf.mk (B.runs t) (g.leaves t).ones.length).block 16

/-- The blocks of the levels of the tree `t`, with the block of their `Vec`. -/
def Bufs.treeBlocks (B : Bufs) (g : ProductsArgs) (t : Fin 3) : List (BitVec 64 × Nat) := (B.outer t).block 24 ++ (List.range (g.D + 1)).flatMap fun i ↦ (B.level t i).block 24

/-- **The blocks that the frame owns between two steps, but the point's.** -/
def Bufs.blocks (B : Bufs) (g : ProductsArgs) : List (BitVec 64 × Nat) := B.runBlocks g ++ (List.finRange 3).flatMap (B.treeBlocks g) ++ B.proof.block 1

/-- The blocks that the frame owns when the levels of the first `t` trees are built: the leaves of the others are in the caller's `Leaves` still. -/
def Bufs.blocksAt (B : Bufs) (g : ProductsArgs) (t : Nat) : List (BitVec 64 × Nat) :=
  B.runBlocks g ++ ((List.finRange 3).flatMap fun u ↦ if u.val < t then B.treeBlocks g u else (g.bufs u).blocks) ++ B.proof.block 1

/-- **A tree's buffers inside a step**: those of its `QuaternaryLayerState`, with the capacity of the runs. -/
structure TreeBufs extends LayerBufs where
  ocap : Nat

/-- The four blocks of the state, each unless its capacity is `0`. -/
def TreeBufs.blocks (b : TreeBufs) : List (BitVec 64 × Nat) := b.toLayerBufs.blocks ++ (Buf.mk b.op b.ocap).block 16

/-! ## The words that do not change -/

/-- The word at `o` of the frame is `v`. -/
abbrev FW (m0 m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (gf m0 o) 8 v

/-- The word that has the length of the copy of the runs of the tree `t`. -/
def runLenOff : Fin 3 → Nat := ![1208, 1200, 2304]

/-- The word that has the address of the copy of the runs of the tree `t`. -/
def runPtrOff : Fin 3 → Nat := ![1720, 480, 632]

/-- **The words written before the levels are built, which no later code changes**: the `ProverState`, the address of `IN_TASK`, the depth, the result's address, the three copies of the runs of ones. -/
structure Fixed [Kraken.Labels] (tb : BitVec 64) (g : ProductsArgs) (m0 : MachineData) (B : Bufs) (m : MachineData) : Prop where
  ps : FW m0 m 64 (reg m0 .rdx).toNat
  inTask : FW m0 m 72 (tb + addrOf inTaskDtpoffLabel).toNat
  depth : FW m0 m 120 g.D
  result : FW m0 m 2912 (reg m0 .rdi).toNat
  runLen : ∀ t, FW m0 m (runLenOff t) (g.leaves t).ones.length
  runPtr : ∀ t, FW m0 m (runPtrOff t) (B.runs t).toNat
  runs : ∀ t, B.runs t ≠ 0 ∧ (B.runs t).toNat % 8 = 0 ∧ RangesAt m.dmem (B.runs t) (g.leaves t).ones

/-- **The words written before the first step, which no step changes**: the byte lengths and the ends of the copies of the runs; the addresses of the hash state's first word and of the proof's `Vec`; the number of
rounds from which the point's allocation overflows; the addresses of two places of the frame, for an error's data. -/
structure Ends (g : ProductsArgs) (m0 : MachineData) (B : Bufs) (m : MachineData) : Prop where
  runBytes : ∀ t : Fin 3, FW m0 m ((![2904, 2896, 2888] : Fin 3 → Nat) t) (16 * (g.leaves t).ones.length)
  runEnd : ∀ t : Fin 3, FW m0 m ((![2928, 2600, 2920] : Fin 3 → Nat) t) (off (B.runs t) (16 * (g.leaves t).ones.length)).toNat
  sponge : FW m0 m 600 (off (reg m0 .rdx) 8).toNat
  proof : FW m0 m 592 (off (reg m0 .rdx) 240).toNat
  rounds : FW m0 m 2608 384307168202282325
  error1 : FW m0 m 640 (gf m0 672).toNat
  error2 : FW m0 m 1712 (gf m0 1472).toNat

/-! ## The levels -/

/-- **The levels of the tree `t`**, whose `Vec` is at the word `o` of the frame: `D + 1` levels, each a `Vec` in a buffer of its own. A level below `n` that the walk reads, which is an even one or the root's, is the
specification's, stored as a prefix that ones follow (`StoresLevel`). What another level holds is not said: no code reads it, and it is freed at the end. -/
structure TreeAt (g : ProductsArgs) (m0 : MachineData) (B : Bufs) (o n : Nat) (t : Fin 3) (m : MachineData) : Prop where
  outer : (B.outer t).At m.dmem (gf m0 o) (g.D + 1)
  levels : ∀ i ≤ g.D, ∃ xs, (B.level t i).At m.dmem (off (B.outer t).ptr (24 * i)) xs.length ∧ EsAt m.dmem (B.level t i).ptr xs ∧
    (i < n → i % 2 = 0 ∨ i = g.D → StoresLevel xs ((layersOf g t).getD i #[]))

/-! ## The heads -/

section heads

variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- **The head of the loop that builds the trees' levels (310)**, with `t` trees built. Those are at 672 and after it; the others are the caller's `Leaves`. Nothing was sent. The words at 576 to 2608 are functions
of the depth. -/
structure BuildHead (t : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (m : MachineData) : Prop where
  lt : t < 3
  kept : ProductsKept rt S σ T pool wp tb cell sc g m0 σ' lines (B.blocksAt g t) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  rax : reg m .rax = BitVec.ofNat 64 (96 * t)
  r15 : reg m .r15 = BitVec.ofNat 64 (2 ^ 59)
  fixed : Fixed tb g m0 B m
  index : FW m0 m 128 t
  leaves : FW m0 m 32 (reg m0 .rsi).toNat
  stored : FW m0 m 328 (g.leaves 0).values.length
  depth3 : FW m0 m 576 (3 * g.D)
  depth112 : FW m0 m 600 (g.D &&& 112)
  depth124 : FW m0 m 280 (g.D &&& 124)
  depthNeg : FW m0 m 288 (-BitVec.ofNat 64 (4 * (g.D / 4))).toNat
  outerBytes : FW m0 m 608 (24 * (g.D + 1))
  outerLen : FW m0 m 2208 (g.D + 1)
  rounds : FW m0 m 2608 384307168202282326
  built : ∀ u : Fin 3, u.val < t → TreeAt g m0 B (672 + 24 * u.val) (g.D + 1) u m
  left : ∀ u : Fin 3, t ≤ u.val → LeavesAt m.dmem (off (reg m0 .rsi) (leavesBytes * u.val)) (g.bufs u) (g.leaves u)
  transcript : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps g.ps.sponge [] B.proof

/-- **The three trees' levels are built (1207)**, at 672. Nothing was sent. -/
structure RootHead (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (m : MachineData) : Prop where
  kept : ProductsKept rt S σ T pool wp tb cell sc g m0 σ' lines (B.blocks g) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  r15 : reg m .r15 = BitVec.ofNat 64 (2 ^ 59)
  fixed : Fixed tb g m0 B m
  stored : FW m0 m 328 (g.leaves 0).values.length
  depth3 : FW m0 m 576 (3 * g.D)
  rounds : FW m0 m 2608 384307168202282326
  built : ∀ u : Fin 3, TreeAt g m0 B (672 + 24 * u.val) (g.D + 1) u m
  transcript : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps g.ps.sponge [] B.proof

/-- **What each place inside the walk has**, with `n` levels not read yet, the blocks `more` besides `Bufs.blocks`, and the transcript at `sp`, `bytes`: the words that do not change, and the levels, at 2624. -/
structure Between (n : Nat) (more : List (BitVec 64 × Nat)) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (m : MachineData) : Prop where
  kept : ProductsKept rt S σ T pool wp tb cell sc g m0 σ' lines (B.blocks g ++ more) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  fixed : Fixed tb g m0 B m
  ends : Ends g m0 B m
  trees : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) n u m
  transcript : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps sp bytes B.proof

/-- **`Between`, with R13 the constant that the code after the place reads.** The vertical kernels overwrite R13, and it is loaded again at 8493. -/
structure Walking (n : Nat) (more : List (BitVec 64 × Nat)) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (m : MachineData) : Prop extends
    Between rt S σ T pool wp tb cell sc g m0 n more sp bytes σ' lines B m where
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)

/-- **The head of the loop over the steps (1457)**, with `j` steps done and `leftAt D j` levels left, at least one. The specification's state is `s` (`productsState`): its three values are at 2944, its point in the
buffer `P`, whose length is in RBX, whose capacity and address are at 80 and 32. R14 is the number of the levels left, R12 the offset of the last of them in a `Vec` of levels; the word at 2880 is the number of rounds of a
step of two levels. -/
structure StepHead (j : Nat) (s : GkrState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P : Buf) (m : MachineData) : Prop where
  state : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j) g.ps.sponge = some (s, sp, bytes)
  more : leftAt g.D j ≠ 0
  walking : Walking rt S σ T pool wp tb cell sc g m0 (leftAt g.D j) (P.block 24) sp bytes σ' lines B m
  r14 : reg m .r14 = BitVec.ofNat 64 (leftAt g.D j)
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * leftAt g.D j - 8)
  rounds : FW m0 m 2880 (g.D + leftAt g.D j % 2 - leftAt g.D j)
  values : s.values.length = 3 ∧ EsAt m.dmem (gf m0 2944) s.values
  pointLen : s.point.length = g.D - leftAt g.D j ∧ reg m .rbx = BitVec.ofNat 64 s.point.length
  pointCap : FW m0 m 80 P.cap ∧ s.point.length ≤ P.cap ∧ P.cap < 2 ^ 63
  pointPtr : FW m0 m 32 P.ptr.toNat ∧ P.ptr ≠ 0 ∧ P.ptr.toNat % 8 = 0
  point : EsAt m.dmem P.ptr s.point

/-- **The `QuaternaryLayerState` at `p` in the buffers `b`** has the state `st`, which stands for the table `t` of `2 ^ i` rows and stores one row at least. The groups and the spare groups are at multiples of `64`. No run of ones ends after the last row. -/
structure TreeStateAt (d : DataMem) (p : BitVec 64) (b : TreeBufs) (st : Layer) (t : Array E) (i : Nat) : Prop where
  layer : LayerAt d p b.vp b.vcap st
  bufs : b.toLayerBufs.At d p
  onesCap : UsizeAt d (off p 72) b.ocap ∧ st.ones.length ≤ b.ocap
  groups : st.groups.size ≤ b.gcap ∧ 1536 * b.gcap < 2 ^ 63 ∧ b.gp ≠ 0 ∧ b.gp.toNat % 64 = 0
  spare : ∃ n, UsizeAt d (off p 64) n ∧ n ≤ b.scap ∧ 1536 * b.scap < 2 ^ 63 ∧ b.sp ≠ 0 ∧ b.sp.toNat % 64 = 0
  ok : ProverAsm.Model.Gkr.TreeOk st t i
  nones : NonesCovered st
  stored : 4 ≤ st.rows.size
  ends : ∀ r ∈ st.ones, r.2 ≤ st.logicalRows

/-- **What each place inside a step of two levels has**, after `r` rounds of the step `j`: the specification's state `x`; the point at 488 and the challenges at 2184, in the buffers `P` and `R`, and room for the
challenges of all rounds; the three values; the three layers folded at the challenges, at 1808, 1912 and 2016. The levels that the step reads are taken out of their `Vec`s. -/
structure InStep (j r : Nat) (x : RoundState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (st : Fin 3 → Layer) (m : MachineData) : Prop where
  state : transcriptRun (productsAt g j r) g.ps.sponge = some (x, sp, bytes)
  two : 2 ≤ leftAt g.D j ∧ leftAt g.D j % 2 = 0
  walking : Walking rt S σ T pool wp tb cell sc g m0 (leftAt g.D j - 2) (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks) sp bytes σ' lines B m
  left : FW m0 m 2584 (leftAt g.D j - 2)
  values : x.s.values.length = 3 ∧ EsAt m.dmem (gf m0 2944) x.s.values
  point : x.s.point.length = g.D - leftAt g.D j ∧ P.At m.dmem (gf m0 488) x.s.point.length ∧ EsAt m.dmem P.ptr x.s.point
  rs : x.rs.length = r ∧ R.At m.dmem (gf m0 2184) r ∧ EsAt m.dmem R.ptr x.rs ∧ g.D - leftAt g.D j ≤ R.cap
  trees : ∀ t : Fin 3, TreeStateAt m.dmem (gf m0 (1808 + 104 * t.val)) (L t) (st t) (ProverAsm.Model.Gkr.tbl x.fold t) (g.D - leftAt g.D j - r)

/-- The word that has the limb `i % 3` of the coefficient `i / 3 % 4` of the message of the tree `i / 12` of the next round. -/
def messageOff : List Nat :=
  [1152, 1120, 2208, 328, 2464, 2496, 216, 288, 424, 376, 2528, 448,
   528, 536, 544, 368, 552, 560, 568, 408, 416, 432, 272, 440,
   1088, 456, 280, 296, 608, 32, 576, 80, 352, 512, 304, 384]

/-- **The next round's three messages are in the frame**, the four coefficients of each tree's, limb by limb (`messageOff`): each is the message of the layer folded so far, at the point's coordinates that are left. -/
def MessagesAt (x : GkrFold) (m : MachineData) : Prop :=
  ∀ (t : Fin 3) (c : Fin 4) (l : Fin 3),
    FW m0 m (messageOff.getD (12 * t.val + 3 * c.val + l.val) 0) ((ProverAsm.Model.Gkr.msg4 (ProverAsm.Model.Gkr.treeRound (ProverAsm.Model.Gkr.tbl x t) x.rest) c).limb l).lane.toNat

/-- **The head of the loop over the rounds of a step of two levels (5159)**, with `r` rounds of the step `j` done and one to come at least. RBX is `r`; the number of the rounds is at 2288 and at 2880; the combiner is
at 2816; the next round's messages are computed (`MessagesAt`). -/
structure RoundHead (j r : Nat) (x : RoundState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (st : Fin 3 → Layer) (m : MachineData) : Prop where
  step : InStep rt S σ T pool wp tb cell sc g m0 j r x sp bytes σ' lines B P R L st m
  lt : r < g.D - leftAt g.D j
  rbx : reg m .rbx = BitVec.ofNat 64 r
  rounds : FW m0 m 2288 (g.D - leftAt g.D j) ∧ FW m0 m 2880 (g.D - leftAt g.D j)
  combiner : EsAt m.dmem (gf m0 2816) [x.c]
  messages : MessagesAt m0 x.fold m

/-- **The rounds of the step `j` are done (2689)**: each tree has one row left, its four children, and no groups. A step of two levels from the root has no round and comes here too. -/
structure ChildHead (j : Nat) (x : RoundState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (st : Fin 3 → Layer) (m : MachineData) : Prop where
  step : InStep rt S σ T pool wp tb cell sc g m0 j (g.D - leftAt g.D j) x sp bytes σ' lines B P R L st m
  rows : ∀ t, (st t).groups = #[] ∧ 4 ≤ (st t).values.size

/-- **The walk is done (1358)**: the specification's state after all steps is `s`. Its values are at 2944; its point is in the buffer `P`, whose capacity is in RAX, whose address is in R15, and its length is at 80. The
levels' blocks and the copies of the runs are not freed yet. -/
structure EndHead (s : GkrState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P : Buf) (m : MachineData) : Prop where
  state : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D ((g.D + 1) / 2)) g.ps.sponge = some (s, sp, bytes)
  kept : ProductsKept rt S σ T pool wp tb cell sc g m0 σ' lines (B.blocks g ++ P.block 24) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  fixed : Fixed tb g m0 B m
  trees : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) 0 u m
  transcript : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps sp bytes B.proof
  values : s.values.length = 3 ∧ EsAt m.dmem (gf m0 2944) s.values
  rax : reg m .rax = BitVec.ofNat 64 P.cap
  r15 : reg m .r15 = P.ptr
  pointLen : FW m0 m 80 s.point.length ∧ s.point.length ≤ P.cap ∧ P.cap < 2 ^ 63 ∧ P.ptr ≠ 0 ∧ P.ptr.toNat % 8 = 0
  point : EsAt m.dmem P.ptr s.point

end heads

/-! ## The parts -/

/-- **A part of the function**, from the directive `a` with the state `P` to one of the cuts `Q`, or to a refused allocation. -/
def Part [Host] (k a : Nat) (P : MachineData → Prop) (Q : MachineState → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k ⟨m, Host.addrOf (k + a)⟩ st) ⟨m, Host.addrOf (k + a)⟩

section parts

variable [Host] (rt : Runtime) (k S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- At the directive `o`, in a state of `P`. -/
def At (o : Nat) (P : MachineData → Prop) (st : MachineState) : Prop := st.pc = Host.addrOf (k + o) ∧ P st.data

/-- The states at 310, 1207, 1457, 5159, 2689 and 1358, with what is not fixed by the call and the numbers of steps and rounds. -/
abbrev Build (t : Nat) (m : MachineData) : Prop := ∃ σ' lines B, BuildHead rt S σ T pool wp tb cell sc g m0 t σ' lines B m

@[inherit_doc Build] abbrev Root (m : MachineData) : Prop := ∃ σ' lines B, RootHead rt S σ T pool wp tb cell sc g m0 σ' lines B m

@[inherit_doc Build] abbrev Step (j : Nat) (m : MachineData) : Prop := ∃ s sp bytes σ' lines B P, StepHead rt S σ T pool wp tb cell sc g m0 j s sp bytes σ' lines B P m

@[inherit_doc Build] abbrev Round (j r : Nat) (m : MachineData) : Prop := ∃ x sp bytes σ' lines B P R L st, RoundHead rt S σ T pool wp tb cell sc g m0 j r x sp bytes σ' lines B P R L st m

@[inherit_doc Build] abbrev Child (j : Nat) (m : MachineData) : Prop := ∃ x sp bytes σ' lines B P R L st, ChildHead rt S σ T pool wp tb cell sc g m0 j x sp bytes σ' lines B P R L st m

@[inherit_doc Build] abbrev Done (m : MachineData) : Prop := ∃ s sp bytes σ' lines B P, EndHead rt S σ T pool wp tb cell sc g m0 s sp bytes σ' lines B P m

/-- **The eight parts of `prove_products_with`**, whose proofs give the rows (`Products/Assembly.lean`): the copies of the runs; a tree's levels; the two roots; a step of one level; a step of two levels up to its first
round or, from the root, up to its children; a round; the children; the frees and the return. -/
structure Parts : Prop where
  entry : Part k 0 (fun m ↦ m = m0) (At k 310 (Build rt S σ T pool wp tb cell sc g m0 0))
  build : ∀ t < 3, Part k 310 (Build rt S σ T pool wp tb cell sc g m0 t)
    fun st ↦ if t = 2 then At k 1207 (Root rt S σ T pool wp tb cell sc g m0) st else At k 310 (Build rt S σ T pool wp tb cell sc g m0 (t + 1)) st
  root : Part k 1207 (Root rt S σ T pool wp tb cell sc g m0) fun st ↦ At k 1457 (Step rt S σ T pool wp tb cell sc g m0 0) st
  one : ∀ j, leftAt g.D j % 2 = 1 → Part k 1457 (Step rt S σ T pool wp tb cell sc g m0 j)
    fun st ↦ if leftAt g.D j = 1 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st
  two : ∀ j, leftAt g.D j % 2 = 0 → Part k 1457 (Step rt S σ T pool wp tb cell sc g m0 j)
    fun st ↦ if leftAt g.D j = g.D then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5159 (Round rt S σ T pool wp tb cell sc g m0 j 0) st
  round : ∀ j r, Part k 5159 (Round rt S σ T pool wp tb cell sc g m0 j r)
    fun st ↦ if r + 1 = g.D - leftAt g.D j then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5159 (Round rt S σ T pool wp tb cell sc g m0 j (r + 1)) st
  children : ∀ j, Part k 2689 (Child rt S σ T pool wp tb cell sc g m0 j)
    fun st ↦ if leftAt g.D j = 2 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st
  done : Part k 1358 (Done rt S σ T pool wp tb cell sc g m0) fun st ↦
    ∃ σ' pv, ∃ z : TranscriptTier.VecHdr, ∃ point values sp bytes, Back rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' (pv.block 1 ++ z.block 24) st ∧
      transcriptRun (productsA g.D g.P) g.ps.sponge = some ((point, values), sp, bytes) ∧
      sp.ground = none ∧ TranscriptTier.ProverStateAt σ' st.data.dmem (reg m0 .rdx) sp (g.ps.proof ++ bytes) g.ps.openings { g.ps.heap with proof := pv } ∧
      VecEAt st.data.dmem (reg m0 .rdi) z.ptr point ∧ UsizeAt st.data.dmem (reg m0 .rdi) z.cap.toNat ∧ values.length = 3 ∧ EsAt st.data.dmem (off (reg m0 .rdi) 24) values

end parts

end

end ProverAsm.Bus.X64.Products.Frame
