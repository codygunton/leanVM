module

public import ProverAsm.Bus.X64.Products.Assembly
public import ProverAsm.Bus.X64.Products.Defs
import ProverAsm.Heavy

/-!
# The state of `gkr::prove_products_with` inside a round

A round of a step of two levels goes from `RoundHead j r` (5159) to the next round's head, or to the children (2689). Its proof is cut at these places.

| directive | place | state |
|---|---|---|
| 5433 | the message is sent and the challenge is drawn; a round follows | `Pushed` |
| 6251 | the next message's weights are built | `Weights` |
| 6371 | head of the loop that folds a tree and makes its next message | `ScalarHead u` |
| 8474 | the trees are folded and their next messages are in the frame | `Folded` |
| 5485 | the last round: head of the loop that folds a tree | `LastHead u` |

Above 1023 rows the vertical kernels fold the three trees in one dispatch, from 6251 to 8474; below it the groups are left, and the scalar kernel takes one tree after the other. In all these places the
transcript is the one after the round, and a tree that is not folded yet has the table from before it (`InRound`).

**Conditions not shown together**: no example state meets one of these places yet, with one thread or with more.
-/

namespace ProverAsm.Bus.X64.Products.Frame

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-! ## The weights -/

/-- The buffers of a `SplitEq`: the low factors, the high ones, and the low ones eight at a time. -/
structure EqBufs where
  lo : Buf
  hi : Buf
  lo8 : Buf

def EqBufs.blocks (b : EqBufs) : List (BitVec 64 × Nat) := b.lo.block 24 ++ b.hi.block 24 ++ b.lo8.block 192

/-- **The `SplitEq` at `p` in the buffers `b` is `eq`**, with the low factors eight at a time (`lo8`), at a multiple of `64`. -/
structure WeightsAt (d : DataMem) (p : BitVec 64) (b : EqBufs) (eq : ProverAsm.Model.Gkr.SplitEq) : Prop where
  lo : b.lo.At d p eq.lo.size ∧ EsAt d b.lo.ptr eq.lo.toList
  hi : b.hi.At d (off p 24) eq.hi.size ∧ EsAt d b.hi.ptr eq.hi.toList
  lo8 : b.lo8.At d (off p 48) (eq.lo.size / 8) ∧ b.lo8.ptr.toNat % 64 = 0 ∧ NoWrap b.lo8.ptr (192 * (eq.lo.size / 8)) ∧
    ∀ i < eq.lo.size / 8, X8At d (off b.lo8.ptr (192 * i)) fun q ↦ eq.lo.getD (8 * i + q) 0
  loBits : UsizeAt d (off p 72) eq.loBits

/-! ## The places -/

section heads

variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- **What each place inside the round `r` of the step `j` has after its challenge `c`**, with the first `n` trees folded at `c`. `x` is the specification's state before the round and `y` the one after it. The
challenge is at 2256 and, as the last one, in the `Vec` at 2184. `more`: the blocks of the weights. -/
structure InRound (j r n : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8) (more : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs)
    (P R : Buf) (L : Fin 3 → TreeBufs) (st : Fin 3 → Layer) (m : MachineData) : Prop where
  state : transcriptRun (productsAt g j (r + 1)) g.ps.sponge = some (y, sp, bytes)
  next : y = ⟨x.s, x.c, x.rs ++ [c], gkrFold 2 x.fold c⟩
  rest : x.fold.rest = x.s.point.drop r
  two : 2 ≤ leftAt g.D j ∧ leftAt g.D j % 2 = 0
  lt : r < g.D - leftAt g.D j
  walking : Between rt S σ T pool wp tb cell sc g m0 (leftAt g.D j - 2) (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ more) sp bytes σ' lines B m
  left : FW m0 m 2584 (leftAt g.D j - 2)
  rounds : FW m0 m 2288 (g.D - leftAt g.D j) ∧ FW m0 m 2880 (g.D - leftAt g.D j)
  round : FW m0 m 2864 (r + 1)
  combiner : EsAt m.dmem (gf m0 2816) [x.c]
  challenge : EsAt m.dmem (gf m0 2256) [c]
  values : x.s.values.length = 3 ∧ EsAt m.dmem (gf m0 2944) x.s.values
  point : x.s.point.length = g.D - leftAt g.D j ∧ P.At m.dmem (gf m0 488) x.s.point.length ∧ EsAt m.dmem P.ptr x.s.point
  rs : x.rs.length = r ∧ R.At m.dmem (gf m0 2184) (r + 1) ∧ EsAt m.dmem R.ptr (x.rs ++ [c]) ∧ g.D - leftAt g.D j ≤ R.cap
  trees : ∀ t : Fin 3, TreeStateAt m.dmem (gf m0 (1808 + 104 * t.val)) (L t) (st t) (ProverAsm.Model.Gkr.tbl (if t.val < n then y.fold else x.fold) t)
    (g.D - leftAt g.D j - r - if t.val < n then 1 else 0)

/-- **The message of the round `r` is sent and its challenge is drawn (5433)**; one more round follows. RBX is `r`. -/
structure Pushed (j r : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (st : Fin 3 → Layer) (m : MachineData) : Prop where
  round : InRound rt S σ T pool wp tb cell sc g m0 j r 0 x y c sp bytes [] σ' lines B P R L st m
  more : r + 1 < g.D - leftAt g.D j
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)
  rbx : reg m .rbx = BitVec.ofNat 64 r

/-- The weights of the message of the round after `r`. -/
def nextWeights (x : RoundState) (r : Nat) : ProverAsm.Model.Gkr.SplitEq := ProverAsm.Model.Gkr.SplitEq.new (x.s.point.drop (r + 2))

/-- **The next message's weights are built (6251)**, at 1728, in the buffers `W`. -/
structure Weights (j r : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (W : EqBufs) (st : Fin 3 → Layer) (m : MachineData) : Prop where
  round : InRound rt S σ T pool wp tb cell sc g m0 j r 0 x y c sp bytes W.blocks σ' lines B P R L st m
  more : r + 1 < g.D - leftAt g.D j
  weights : WeightsAt m.dmem (gf m0 1728) W (nextWeights x r)
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)

/-- The next message of the tree `t`, of the layers `f` folded so far. -/
def nextMessage (f : GkrFold) (t : Fin 3) : ProverAsm.Model.Gkr.Msg := ProverAsm.Model.Gkr.msg4 (ProverAsm.Model.Gkr.treeRound (ProverAsm.Model.Gkr.tbl f t) f.rest)

/-- **The head of the loop that folds a tree and makes its next message (6371)**, with `u` trees done, below 1024 rows. No tree has groups. R15 is `u`; R14 is the address of the word that has the address of the state
of the tree `u`; the messages of the trees that are done are at 672. -/
structure ScalarHead (j r u : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (W : EqBufs) (st : Fin 3 → Layer) (m : MachineData) : Prop where
  round : InRound rt S σ T pool wp tb cell sc g m0 j r u x y c sp bytes W.blocks σ' lines B P R L st m
  more : r + 1 < g.D - leftAt g.D j
  weights : WeightsAt m.dmem (gf m0 1728) W (nextWeights x r)
  lt : u < 3
  small : 2 ^ (g.D - leftAt g.D j - r) < 1024
  rows : ∀ t, (st t).groups = #[]
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)
  r15 : reg m .r15 = BitVec.ofNat 64 u
  r14 : reg m .r14 = gf m0 (648 + 8 * u)
  states : ∀ t : Fin 3, FW m0 m (648 + 8 * t.val) (gf m0 (1808 + 104 * t.val)).toNat
  messages : ∀ t : Fin 3, t.val < u → MsgAt m.dmem (gf m0 (672 + 96 * t.val)) (nextMessage y.fold t)

/-- **The trees are folded and the next messages are in the frame (8474)**; the weights are freed next. R13 is free here: the vertical kernels use it. -/
structure Folded (j r : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (W : EqBufs) (st : Fin 3 → Layer) (m : MachineData) : Prop where
  round : InRound rt S σ T pool wp tb cell sc g m0 j r 3 x y c sp bytes W.blocks σ' lines B P R L st m
  more : r + 1 < g.D - leftAt g.D j
  weights : WeightsAt m.dmem (gf m0 1728) W (nextWeights x r)
  messages : MessagesAt m0 y.fold m

/-- **The last round's loop that folds the trees (5485)**, with `u` trees done. RBX is the offset of the state of the tree `u`. -/
structure LastHead (j r u : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs)
    (st : Fin 3 → Layer) (m : MachineData) : Prop where
  round : InRound rt S σ T pool wp tb cell sc g m0 j r u x y c sp bytes [] σ' lines B P R L st m
  last : r + 1 = g.D - leftAt g.D j
  lt : u < 3
  rows : ∀ t : Fin 3, t.val < u → (st t).groups = #[]
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)
  rbx : reg m .rbx = BitVec.ofNat 64 (104 * u)

end heads

/-! ## The parts of a round -/

section parts

variable [Host] (rt : Runtime) (k S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- The states at 5433, 6251, 6371, 8474 and 5485, with what is not fixed by the call and the numbers of step, round and tree. -/
abbrev PushedAt (j r : Nat) (m : MachineData) : Prop := ∃ x y c sp bytes σ' lines B P R L st, Pushed rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L st m

@[inherit_doc PushedAt] abbrev WeightsHere (j r : Nat) (m : MachineData) : Prop := ∃ x y c sp bytes σ' lines B P R L W st, Weights rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L W st m

@[inherit_doc PushedAt] abbrev ScalarAt (j r u : Nat) (m : MachineData) : Prop := ∃ x y c sp bytes σ' lines B P R L W st, ScalarHead rt S σ T pool wp tb cell sc g m0 j r u x y c sp bytes σ' lines B P R L W st m

@[inherit_doc PushedAt] abbrev FoldedAt (j r : Nat) (m : MachineData) : Prop := ∃ x y c sp bytes σ' lines B P R L W st, Folded rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L W st m

@[inherit_doc PushedAt] abbrev LastAt (j r u : Nat) (m : MachineData) : Prop := ∃ x y c sp bytes σ' lines B P R L st, LastHead rt S σ T pool wp tb cell sc g m0 j r u x y c sp bytes σ' lines B P R L st m

/-- **The seven parts of a round**: the message sent and the challenge drawn; the next message's weights; the vertical fold of the three trees; the groups left; the scalar fold of a tree; the last round's fold of a
tree; the weights freed. -/
structure RoundParts (j r : Nat) : Prop where
  send : Part k 5159 (Round rt S σ T pool wp tb cell sc g m0 j r)
    fun st ↦ if r + 1 = g.D - leftAt g.D j then At k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r 0) st else At k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) st
  weights : Part k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r))
  vertical : 1024 ≤ 2 ^ (g.D - leftAt g.D j - r) → Part k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) (At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r))
  leave : 2 ^ (g.D - leftAt g.D j - r) < 1024 → Part k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) (At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r 0))
  scalar : ∀ u < 3, Part k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r u)
    fun st ↦ if u = 2 then At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) st else At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st
  last : ∀ u < 3, Part k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r u)
    fun st ↦ if u = 2 then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st
  frees : Part k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 5159 (Round rt S σ T pool wp tb cell sc g m0 j (r + 1)))

end parts

end

section

variable [Host] {rt : Runtime} {k S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData}

/-- **A round from its parts** (`Parts.round`). -/
public theorem round_of_parts {j r : Nat} (h : RoundParts rt k S σ T pool wp tb cell sc g m0 j r) : Part k 5159 (Round rt S σ T pool wp tb cell sc g m0 j r)
    fun st ↦ if r + 1 = g.D - leftAt g.D j then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5159 (Round rt S σ T pool wp tb cell sc g m0 j (r + 1)) st := by
  intro m hm
  have a := h.send m hm
  by_cases hl : r + 1 = g.D - leftAt g.D j
  · simp only [hl, ↓reduceIte] at a ⊢
    have b0 := part_after a (fun _ h ↦ h) (h.last 0 (by decide))
    have b1 := part_after b0 (fun _ h ↦ h) (h.last 1 (by decide))
    exact part_after b1 (fun _ h ↦ h) (h.last 2 (by decide))
  · simp only [hl, ↓reduceIte] at a ⊢
    have b := part_after a (fun _ h ↦ h) h.weights
    refine part_after ?_ (fun _ h ↦ h) h.frees
    by_cases hv : 1024 ≤ 2 ^ (g.D - leftAt g.D j - r)
    · exact part_after b (fun _ h ↦ h) (h.vertical hv)
    · have c := part_after b (fun _ h ↦ h) (h.leave (by omega))
      have c0 := part_after c (fun _ h ↦ h) (h.scalar 0 (by decide))
      have c1 := part_after c0 (fun _ h ↦ h) (h.scalar 1 (by decide))
      exact part_after c1 (fun _ h ↦ h) (h.scalar 2 (by decide))

end

end ProverAsm.Bus.X64.Products.Frame
