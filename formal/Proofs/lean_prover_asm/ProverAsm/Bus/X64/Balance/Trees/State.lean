module

public import ProverAsm.Bus.X64.Balance.Trees.Model
public import ProverAsm.Bus.X64.Balance.Serial.Sides
import ProverAsm.Heavy

/-!
# The machine between the sides of the trees (x86-64)

From directive 3089 on the three levels' nine `Vec`s are in the iterators at `288`, `376` and `480`. For each side its three go to the tree's `Leaves` at `1392 + 96 s`, with a `Vec` of its ranges of ones.

- `Tr l X`: what all cuts to 3359 have. `ends` are the ends of the three iterators over the levels' `Vec`s. The trees of the sides below `l` are made, with the ranges in the buffers `O`; the blocks `X` are held too.
- `acc l j`: the ranges that the first `j` `LeafBlock`s give to side `l`. Sorted they are the side's ranges of ones (`ones_sorted`).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels onesOf chunked size_writeAt tiling_leafBlocks)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (SlotsAt)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-! ## The ranges of ones -/

/-- The block is of side `l` and has padding rows, and the tasks filled it. -/
def isOne (l : Nat) (b : LeafBlock) : Bool := decide (b.side = l) && (decide (4 ≤ b.kappa) && decide (b.rows < 2 ^ b.kappa))

/-- Its padding rows, as leaves of the side. -/
def rg (b : LeafBlock) : Nat × Nat := (b.offset + b.rows, b.offset + 2 ^ b.kappa)

/-- **The ranges of side `l`** from the first `j` blocks, in the blocks' order. -/
def acc (a : BalanceArgs) (s : BusState) (l j : Nat) : List (Nat × Nat) := (((lbsOf a s).take j).filter (isOne l)).map rg

/-- The ranges of side `l`, sorted. -/
def onesM (a : BalanceArgs) (s : BusState) (l : Nat) : List (Nat × Nat) := (treeM a s l).ones

/-! ## The state -/

/-- Where the iterators have the three `Vec`s of level `k`. -/
def itOff : Nat → Nat
  | 0 => 288
  | 1 => 376
  | _ => 480

/-- The capacity and the size of level `k` of side `l`. -/
abbrev capT (c : Call) (s : BusState) (k l : Nat) : Nat := levCap (levels2 c.a s) k l
abbrev sizT (c : Call) (s : BusState) (k l : Nat) : Nat := (levelAt (levels2 c.a s) k l).size

/-- The blocks of `build_leaves` and the buffers of the ranges of the sides below `l`. -/
def blT (c : Call) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (O : Nat → BitVec 64 × Nat) (l : Nat) : List (BitVec 64 × Nat) :=
  B.blocks c.a s ++ levBlocks V (levels2 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts ++ (List.range l).flatMap fun i ↦ vb 16 (O i)

/-- **The blocks that are held.** -/
def ownT (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (O : Nat → BitVec 64 × Nat) (l : Nat) : List (BitVec 64 × Nat) := c.a.ps.heap.blocks ++ F.blocks c.a ++ blT c B V G ts s O l

/-- What the sides' code writes in the frame between two heads. -/
def scanL : List (Nat × Nat) := [(8, 24), (48, 56), (96, 120), (136, 152), (160, 168), (184, 200), (608, 616), (2080, 2104)]

/-- A `Vec`'s pointer. -/
def PtrOk (p : BitVec 64) : Prop := p ≠ 0 ∧ p.toNat % 8 = 0

/-- **The twelve words of side `i`'s tree.** -/
def TreeW (c : Call) (V : Lev) (s : BusState) (O : Nat → BitVec 64 × Nat) (i : Nat) (m : MachineData) : Prop :=
  (∀ k < 3, FW c m (1392 + 96 * i + 24 * k) (capT c s k i) ∧ FW c m (1392 + 96 * i + 24 * k + 8) (V k i).toNat ∧ FW c m (1392 + 96 * i + 24 * k + 16) (sizT c s k i)) ∧
    FW c m (1464 + 96 * i) (O i).2 ∧ FW c m (1472 + 96 * i) (O i).1.toNat ∧ FW c m (1480 + 96 * i) (onesM c.a s i).length

/-- **The state between two sides.** -/
structure Tr [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (O : Nat → BitVec 64 × Nat) (l : Nat) (X : List (BitVec 64 × Nat)) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (blT c B V G ts s O l ++ X) m
  blocks : BlocksOk c s B m
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  tasks : TasksOk c ts (tasksM c.a s) m
  nBlocks : FW c m 32 (lbsOf c.a s).length
  stop : FW c m 64 (off B.buf.1 (88 * (lbsOf c.a s).length)).toNat
  bytes : FW c m 224 (88 * (lbsOf c.a s).length)
  first : FW c m 232 B.buf.1.toNat
  iters : ∀ k < 3, ∀ i < 3, FW c m (itOff k + 24 * i) (capT c s k i) ∧ FW c m (itOff k + 24 * i + 8) (V k i).toNat ∧ FW c m (itOff k + 24 * i + 16) (sizT c s k i)
  slots : ∀ k < 3, ∀ i < 3, SlotsAt m.dmem (V k i) (levelAt (levels2 c.a s) k i)
  ptrs : ∀ k < 3, ∀ i < 3, PtrOk (V k i)
  ones : ∀ i < l, ((onesM c.a s i).length ≤ (O i).2 ∧ RangesAt m.dmem (O i).1 (onesM c.a s i)) ∧ (O i).2 < 2 ^ 63 ∧ PtrOk (O i).1
  done : ∀ i < l, TreeW c V s O i m
  ends : FW c m 280 3 ∧ FW c m 368 3 ∧ FW c m 472 3

end

public section

/-! ## The ranges -/

section
variable {a : BalanceArgs} {s : BusState} {l j : Nat}

theorem acc_zero : acc a s l 0 = [] := rfl

theorem acc_skip (hj : j < (lbsOf a s).length) (h : isOne l (lbsOf a s)[j] = false) : acc a s l (j + 1) = acc a s l j := by
  unfold acc
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_singleton, h]
  simp

theorem acc_push (hj : j < (lbsOf a s).length) (h : isOne l (lbsOf a s)[j] = true) : acc a s l (j + 1) = acc a s l j ++ [rg (lbsOf a s)[j]] := by
  unfold acc
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_singleton, h]
  simp

theorem acc_len : (acc a s l j).length ≤ j := by
  unfold acc
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)

theorem ones_eq : onesM a s l = (acc a s l (lbsOf a s).length).mergeSort fun x y ↦ decide (x.1 ≤ y.1) := by
  have hf : ((lbsOf a s).filter fun b ↦ decide (b.side = l)).filter (fun b ↦ decide (chunked ≤ b.kappa ∧ b.rows < 2 ^ b.kappa)) = (lbsOf a s).filter (isOne l) := by
    rw [List.filter_filter]
    congr 1
    funext b
    unfold isOne
    rw [Bool.and_comm, Bool.decide_and]
  unfold onesM acc
  rw [tree_eq, List.take_length, ← hf]
  rfl

/-- The ranges of a side are nonempty, and end in order. -/
theorem ones_order : (onesM a s l).Pairwise (fun r r' ↦ r.2 ≤ r'.1) ∧ ∀ r ∈ onesM a s l, r.1 < r.2 := by
  unfold onesM
  rw [tree_eq]
  exact ones_apart (tiling_leafBlocks (sidesM a s) a.cols.length (sides_offsets a s)) (blocks_nodup (sidesM a s) a.cols.length (sides_offsets a s)) l

/-- **Each way to sort the ranges by their starts gives the specification's list**: no two start at one leaf. -/
theorem ones_sorted {ys : List (Nat × Nat)} (hp : ys.Perm (acc a s l (lbsOf a s).length)) (hs : ys.Pairwise fun x y ↦ x.1 ≤ y.1) : ys = onesM a s l := by
  obtain ⟨h1, h2⟩ := ones_order (a := a) (s := s) (l := l)
  have hq : ys.Perm (onesM a s l) := by rw [ones_eq]; exact hp.trans (List.mergeSort_perm _ _).symm
  have h3 : (onesM a s l).Pairwise fun x y ↦ x.1 < y.1 := h1.imp_of_mem fun {x y} hx _ h ↦ Nat.lt_of_lt_of_le (h2 x hx) h
  have h4 : ys.Pairwise fun x y ↦ x.1 ≠ y.1 := (hq.pairwise_iff fun h ↦ h.symm).mpr (h3.imp fun h ↦ Nat.ne_of_lt h)
  have h5 : ys.Pairwise fun x y ↦ x.1 < y.1 := (hs.and h4).imp fun h ↦ Nat.lt_of_le_of_ne h.1 h.2
  exact List.Perm.eq_of_pairwise (fun x y _ _ hx hy ↦ absurd hx (Nat.lt_asymm hy)) h5 h3 hq

end

/-! ## The levels' sizes -/

section
variable {c : Call} {s : BusState} {V : Lev} {k l : Nat}

theorem sizT_eq : sizT c s k l = (levelAt (levels1 c.a s) k l).size := by
  rcases k with _ | _ | k
  · show ((levels2 c.a s).values l).size = _
    rw [tree_vals, valsM_size]
    exact (values1_size c.a s l).symm
  · show ((levels2 c.a s).fours l).size = _
    rw [tree_fours, foursM, size_writeAt]
    rfl
  · show ((levels2 c.a s).sixteens l).size = _
    rw [tree_sixteens, sixteensM, size_writeAt]
    rfl

theorem capT_eq : capT c s k l = levCap (levels1 c.a s) k l := by
  have h : (levelAt (levels2 c.a s) k l).size = _ := sizT_eq (c := c) (s := s) (k := k) (l := l)
  unfold capT levCap
  rw [h]

theorem siz_capT : sizT c s k l ≤ capT c s k l := by unfold capT sizT levCap; omega

theorem levT_eq (c : Call) (s : BusState) (V : Lev) : levBlocks V (levels2 c.a s) = levBlocks V (levels1 c.a s) :=
  List.flatMap_congr fun _ _ ↦ List.flatMap_congr fun l' _ ↦ by rw [show levCap (levels2 c.a s) _ l' = _ from capT_eq (c := c)]

end

/-! ## The state across a step -/

section
variable {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {O : Nat → BitVec 64 × Nat} {l k i : Nat} {x : BitVec 64 × Nat}

theorem capT_pos (hk : k < 3) : 0 < capT c s k l := by rw [capT_eq]; exact cap_pos hk

theorem heap_ownT (h : x ∈ c.a.ps.heap.blocks ++ F.blocks c.a) : x ∈ ownT c F B V G ts s O l := List.mem_append_left _ h
theorem B_ownT (h : x ∈ B.blocks c.a s) : x ∈ ownT c F B V G ts s O l := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))
theorem G_ownT (h : x ∈ G.blocks (groupsM c.a s)) : x ∈ ownT c F B V G ts s O l := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem ts_ownT (h : x ∈ vb 24 ts) : x ∈ ownT c F B V G ts s O l := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem O_ownT (hi : i < l) (h : x ∈ vb 16 (O i)) : x ∈ ownT c F B V G ts s O l := List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩))

theorem lev_ownT (hk : k < 3) (hl : i < 3) : (V k i, 24 * capT c s k i) ∈ ownT c F B V G ts s O l := by
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hl, ?_⟩⟩
  have : 0 < levCap (levels2 c.a s) k i := capT_pos hk
  unfold vb
  rw [ite_eq_right (show ¬ levCap (levels2 c.a s) k i = 0 by omega)]
  exact List.mem_singleton_self _

/-- The held blocks and some more. -/
theorem own_app (X : List (BitVec 64 × Nat)) : c.a.ps.heap.blocks ++ F.blocks c.a ++ (blT c B V G ts s O l ++ X) = ownT c F B V G ts s O l ++ X := (List.append_assoc _ _ _).symm

/-- A list of ranges across a step that leaves its buffer. -/
theorem rangesAt_keep {d d' : DataMem} {p : BitVec 64} {rs : List (Nat × Nat)} (h : RangesAt d p rs) (he : Eqs d d' p (16 * rs.length)) : RangesAt d' p rs :=
  ⟨h.1, fun i hi ↦ ⟨(he.sub (by omega)).usize (h.2 i hi).1, (he.sub (by omega)).usize (h.2 i hi).2⟩⟩

end

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {O : Nat → BitVec 64 × Nat} {l : Nat} {X X' : List (BitVec 64 × Nat)} {σ' σ'' : RtState}
  {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}

theorem Tr.body (h : Tr c F B V G ts s sp O l X σ' lines m) : Body c σ' lines (ownT c F B V G ts s O l ++ X) 0 m := own_app (F := F) X ▸ h.base.body

/-- **Across a step** that may take the blocks `X` and hold others: it leaves all the other blocks, and in the frame what `scanL` does not name. -/
theorem Tr.step (hE : AtEntry c) (h : Tr c F B V G ts s sp O l X σ' lines m) (hl : l ≤ 3) (hb' : Body c σ'' lines (ownT c F B V G ts s O l ++ X') 0 m') (hs : Stay c scanL (psRegion c :: ownT c F B V G ts s O l) m m') :
    Tr c F B V G ts s sp O l X' σ'' lines m' := by
  have rd : ∀ {y}, y ∈ ownT c F B V G ts s O l → y ∈ psRegion c :: ownT c F B V G ts s O l := List.mem_cons_of_mem _
  refine ⟨base_keep hE h.base ((own_app (F := F) X').symm ▸ hb') hs (by decide) List.mem_cons_self fun b hb ↦ rd (heap_ownT hb), blocksOk_keep hE h.base.body hb' h.blocks hs (by decide) fun b hb ↦ rd (B_ownT hb),
    groupsOk_keep h.groups hs (by decide) fun b hb ↦ rd (G_ownT hb), tasksOk_keep h.tasks hs (by decide) fun b hb ↦ rd (ts_ownT hb), hs.fw h.nBlocks (by decide) (by omega), hs.fw h.stop (by decide) (by omega),
    hs.fw h.bytes (by decide) (by omega), hs.fw h.first (by decide) (by omega), fun k hk i hi ↦ ?_, fun k hk i hi ↦ ?_, h.ptrs, fun i hi ↦ ?_, fun i hi ↦ ?_,
    ⟨hs.fw h.ends.1 (by decide) (by omega), hs.fw h.ends.2.1 (by decide) (by omega), hs.fw h.ends.2.2 (by decide) (by omega)⟩⟩
  · obtain ⟨g1, g2, g3⟩ := h.iters k hk i hi
    have ho : 288 ≤ itOff k ∧ itOff k ≤ 480 := by unfold itOff; split <;> omega
    have cl : ∀ o, itOff k ≤ o → o < itOff k + 72 → clear scanL o = true := fun o h1 h2 ↦ by
      simp only [clear, scanL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
      omega
    exact ⟨hs.fw g1 (cl _ (by omega) (by omega)) (by omega), hs.fw g2 (cl _ (by omega) (by omega)) (by omega), hs.fw g3 (cl _ (by omega) (by omega)) (by omega)⟩
  · exact slotsAt_keep (h.slots k hk i hi) (hs.held (.inr ⟨_, rd (lev_ownT hk hi), rfl, Nat.mul_le_mul_left _ siz_capT⟩))
  · obtain ⟨⟨g1, g2⟩, g3⟩ := h.ones i hi
    exact ⟨⟨g1, rangesAt_keep g2 (hs.held (held_vb (fun x hx ↦ rd (O_ownT hi hx)) g1))⟩, g3⟩
  · obtain ⟨g1, g2, g3, g4⟩ := h.done i hi
    have cl : ∀ o, 1392 ≤ o → o + 8 ≤ 1680 → clear scanL o = true := fun o h1 h2 ↦ by
      simp only [clear, scanL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
      omega
    refine ⟨fun k hk ↦ ?_, hs.fw g2 (cl _ (by omega) (by omega)) (by omega), hs.fw g3 (cl _ (by omega) (by omega)) (by omega), hs.fw g4 (cl _ (by omega) (by omega)) (by omega)⟩
    obtain ⟨g5, g6, g7⟩ := g1 k hk
    exact ⟨hs.fw g5 (cl _ (by omega) (by omega)) (by omega), hs.fw g6 (cl _ (by omega) (by omega)) (by omega), hs.fw g7 (cl _ (by omega) (by omega)) (by omega)⟩

/-- The same with the same blocks, across a walk that writes none. -/
theorem Tr.keep (hE : AtEntry c) (h : Tr c F B V G ts s sp O l X σ' lines m) (hl : l ≤ 3) (hb' : Body c σ'' lines (ownT c F B V G ts s O l ++ X) 0 m') (hs : Stay c scanL (psRegion c :: (ownT c F B V G ts s O l ++ X)) m m') :
    Tr c F B V G ts s sp O l X σ'' lines m' :=
  h.step hE hl hb' ⟨hs.fr, hs.own.sub fun _ hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)⟩

/-- The words of a level's block are numbers of 64 bits. -/
theorem Tr.cap_lt (h : Tr c F B V G ts s sp O l X σ' lines m) {k i : Nat} (hk : k < 3) (hi : i < 3) : capT c s k i < 2 ^ 60 ∧ sizT c s k i < 2 ^ 60 := by
  have h1 := (own_live h.body.call (List.mem_append_left _ (lev_ownT (F := F) (B := B) (V := V) (G := G) (ts := ts) (O := O) (l := l) (c := c) (s := s) hk hi))).2.2.2.2.2
  have h2 := siz_capT (c := c) (s := s) (k := k) (l := i)
  simp only at h1
  omega

/-- The `LeafBlock`s' buffer. -/
theorem Tr.buf (h : Tr c F B V G ts s sp O l X σ' lines m) : (lbsOf c.a s).length ≤ B.buf.2 ∧ (0 < (lbsOf c.a s).length → (B.buf.1, 88 * B.buf.2) ∈ ownT c F B V G ts s O l) ∧ B.buf.1.toNat + 88 * B.buf.2 ≤ 2 ^ 64 ∧
    (0 < (lbsOf c.a s).length → B.buf.1.toNat + 88 * B.buf.2 < 2 ^ 64) := by
  obtain ⟨hv, hw, -⟩ := h.blocks.blocks
  have hle := hv.le
  have hm : 0 < (lbsOf c.a s).length → (B.buf.1, 88 * B.buf.2) ∈ ownT c F B V G ts s O l := fun h0 ↦ by
    refine B_ownT (List.mem_append_right _ (List.mem_append_left _ ?_))
    unfold vb
    rw [ite_eq_right (show ¬ B.buf.2 = 0 by omega)]
    exact List.mem_singleton_self _
  exact ⟨hle, hm, hw, fun h0 ↦ (own_live h.body.call (List.mem_append_left X (hm h0))).2.2.2.2.2⟩

/-- **The fields of block `j`**, where a walk reads them. -/
theorem Tr.block (hE : AtEntry c) (h : Tr c F B V G ts s sp O l X σ' lines m) {j : Nat} (hj : j < (lbsOf c.a s).length) : let x := (lbsOf c.a s)[j]; let p := off B.buf.1 (88 * j)
    WordAt m.dmem (off p 24) 8 x.side ∧ WordAt m.dmem (off p 32) 8 x.offset ∧ WordAt m.dmem (off p 40) 8 x.kappa ∧ WordAt m.dmem (off p 48) 8 x.rows ∧ x.side < 3 ∧ x.offset + 2 ^ x.kappa < 2 ^ 60 ∧ x.kappa < 60 ∧ x.rows < 2 ^ 64 := by
  obtain ⟨-, -, hlb⟩ := h.blocks.blocks
  obtain ⟨⟨t1, t2, t3, t4, t5, -⟩, -, -⟩ := hlb j hj
  have hside := (lb_reads hE s _ (List.getElem_mem hj)).2
  have hin := block_inside c.a s hj
  have h2 := (h.cap_lt (k := 0) (by decide) hside).2
  have h3 : sizT c s 0 (lbsOf c.a s)[j].side = lenOf c.a s (lbsOf c.a s)[j].side := by rw [sizT_eq]; exact values1_size _ _ _
  have h4 : (lbsOf c.a s)[j].kappa < 2 ^ (lbsOf c.a s)[j].kappa := Nat.lt_two_pow_self
  have h5 : (lbsOf c.a s)[j].kappa < 60 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (show 2 ^ (lbsOf c.a s)[j].kappa < 2 ^ 60 by omega)
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt t2, ProverAsm.Bus.X64.wordAt_of_usizeAt t3, ProverAsm.Bus.X64.wordAt_of_usizeAt t4, ProverAsm.Bus.X64.wordAt_of_usizeAt t5, hside, by omega, h5, t5.1⟩

end

#guard_axioms ones_sorted
#guard_axioms Tr.step
#guard_axioms Tr.block

end

end ProverAsm.Bus.X64.Balance.Trees
