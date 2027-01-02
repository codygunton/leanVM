module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public import ProverAsm.Commit.X64.Absorb.ALoop
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Commit.X64.Absorb.Leaves
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the nodes of the local tree, level by level

- `Vw.lst t`: the local tree after `t` levels; after the cut's levels it is `Vw.loc`.
- `rows_read`: the rows' words in memory are the rows' bytes, one row after the other.
- `leaves_level`: what `LeafHasher::hash` writes is level 0. `next_level`: what `hash_many_from_state_uninit` writes from level `t` is level `t + 1`.
- `Vw.lvO t`: the block of the local tree with the levels to `t`, each at its place. `locs_of`: the levels below the cut, in the block cut to them.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle (Builder LeafHasher openLocal flatStart zeroPrefix CutTree)
open ProverAsm.Commit.X64.Absorb (LevelAt)
open ProverX64V3Clmul.Whir.Open (Has)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash (digestBytes)

set_option Elab.async false

@[expose] public section

/-- The hasher of a row. -/
def rowHasher : LeafHasher := LeafHasher.new (8 * 48) (8 * 48) (8 * 48)

/-- The local tree after `t` levels. -/
def Vw.lst (v : Vw) (t : Nat) : Builder :=
  ((⟨v.rowsB.length, 0, rowHasher, 1, fun _ _ ↦ none, fun _ _ ↦ 0⟩ : Builder).hashLeaves keccakF1600 0 v.rowsB).climb keccakF1600 0 0 v.rowsB.length t

/-- The place of level `l` in the block at `lp`. -/
def Vw.lvA (v : Vw) (lp : BitVec 64) (l : Nat) : BitVec 64 := lp + BitVec.ofNat 64 (32 * flatStart v.ps.length l)

/-- **The block of the local tree**, `2 n - 1` nodes for its `n` leaves, with the first `t` levels, each at its place. -/
def Vw.lvO (v : Vw) (lp : BitVec 64) (t : Nat) : Obj where
  b := (lp, 32 * (2 * v.ps.length - 1))
  P d := ∀ l < t, LevelAt d (v.lst l) l 0 (v.ps.length / 2 ^ l) (v.lvA lp l) ∧ flatStart v.ps.length l + v.ps.length / 2 ^ l ≤ 2 * v.ps.length - 1
  stay d d' h hP l hl := by
    obtain ⟨h1, h2⟩ := hP l hl
    refine ⟨fun i hi ↦ ?_, h2⟩
    obtain ⟨n, h3, h4⟩ := h1 i hi
    refine ⟨n, h3, fun t ht ↦ (h _ ?_).trans (h4 t ht)⟩
    have : t < 32 := by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht
    unfold Vw.lvA
    rw [shift_add, shift_add]
    exact inRange_lt (a := lp) (by show _ < 32 * _; omega)

end

public section

variable {v : Vw}

theorem loc_eq : v.loc = v.lst (cutOf v.a.N) := rfl

theorem rowsB_length : v.rowsB.length = v.ps.length := List.length_map _

/-- A later level does not change an earlier one. -/
theorem lst_low {l i : Nat} : ∀ {t : Nat}, l ≤ t → (v.lst t).nodes l i = (v.lst l).nodes l i
  | 0, h => by obtain rfl : l = 0 := by omega
               rfl
  | t + 1, h => by
    by_cases he : l = t + 1
    · rw [he]
    · have e : v.lst (t + 1) = (v.lst t).climbLevel keccakF1600 (0 + t) (0 >>> t) (v.rowsB.length >>> t) := Builder.climb_succ t _ 0 0 _
      rw [e, Builder.climbLevel_nodes, ite_eq_right (by omega)]
      exact lst_low (by omega)

/-! ## The rows' bytes -/

/-- Words in memory, as the bytes of field elements. -/
theorem ks_of_has {d : MachineData} : ∀ {xs : List K} {p : BitVec 64}, Has xs.length (fun i ↦ (xs.getD i 0).lane.toNat) p d → Mapped d.dmem p (8 * xs.length) → BytesAt d.dmem p (xs.flatMap K.toBytes)
  | [], _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | x :: xs, p, h, hm => by
    have hl : 8 * (x :: xs).length = 8 * xs.length + 8 := by rw [List.length_cons, Nat.mul_succ]
    have h0 := h 0 (by simp)
    rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at h0
    have b0 := ProverAsm.Whir.Rec.OpenFirst.k_bytes (x := x) (fun i hi ↦ hm i (by omega)) h0
    rw [List.flatMap_cons]
    refine ProverAsm.Commit.X64.Finish.bytesAt_append b0 ?_
    rw [ProverAsm.Whir.Rec.OpenFirst.k_len]
    refine ks_of_has (fun i hi ↦ ?_) fun i hi ↦ by rw [shift_add]; exact hm _ (by omega)
    have := h (i + 1) (by rw [List.length_cons]; omega)
    rw [shift_add, show 8 + 8 * i = 8 * (i + 1) by omega]
    exact this

/-- Piece `i` of pieces of `w` bytes. -/
theorem chunk_flat {α : Type} {f : α → List UInt8} {w : Nat} : ∀ {xs : List α} (_ : ∀ x ∈ xs, (f x).length = w) {i : Nat} (hi : i < xs.length), chunk (xs.flatMap f) w i = f xs[i]
  | x :: xs, hf, 0, _ => by
    unfold chunk
    rw [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.take_left' (hf x List.mem_cons_self)]
    rfl
  | x :: xs, hf, i + 1, hi => by
    have hx := hf x List.mem_cons_self
    have := chunk_flat (w := w) (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) (i := i) (by simpa using hi)
    unfold chunk at this ⊢
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' hx]
    exact this

/-- The cut of a tree: none, or four levels of at least twelve. -/
theorem cut_cases (N : Nat) : cutOf N = 0 ∨ cutOf N = 4 ∧ 12 ≤ N := by
  unfold cutOf
  split
  · exact .inr ⟨rfl, by assumption⟩
  · exact .inl rfl

section
variable [Kraken.Labels] {x : Fx} (hT : Tr x v)
include hT

/-- The count of the opened leaves. -/
theorem ps_length : v.ps.length = v.gs.length * 2 ^ cutOf v.a.N := by
  rw [hT.ps, CutTree.length_groupPositions]
  rfl

/-- Each opened leaf is a row of the codeword. -/
theorem ps_lt : ∀ q ∈ v.ps, q < 2 ^ v.a.N := fun q hq ↦ by
  rw [hT.ps] at hq
  obtain ⟨p, hp, hqp⟩ := (v.tree.mem_groupPositions v.a.qs q).mp hq
  have hqp : q >>> cutOf v.a.N = p >>> cutOf v.a.N := hqp
  have h1 := hT.rows p hp
  have hc : cutOf v.a.N ≤ v.a.N := by rcases cut_cases v.a.N with h | h <;> omega
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hqp
  have h2 : p / 2 ^ cutOf v.a.N < 2 ^ (v.a.N - cutOf v.a.N) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc]; exact h1
  rw [← hqp, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc] at h2
  exact h2

theorem row_length : ∀ q ∈ v.ps, (v.a.word q).length = 48 := fun q hq ↦ hT.len q (ps_lt hT q hq)

theorem rowB_length : ∀ q ∈ v.ps, ((v.a.word q).flatMap K.toBytes).length = 384 := fun q hq ↦ by
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, row_length hT q hq]

/-- **The rows in memory**, as bytes. -/
theorem rows_read {d : MachineData} (h : v.rows.P d.dmem) (hm : Mapped d.dmem v.rb (v.ps.length * 384)) : bytesOf d.dmem v.rb (v.ps.length * 384) = v.ps.flatMap fun q ↦ (v.a.word q).flatMap K.toBytes := by
  have hl : (v.ps.flatMap v.a.word).length = 48 * v.ps.length := ProverAsm.Whir.Rec.OpenFirst.flat_len (row_length hT)
  have hb : BytesAt d.dmem v.rb ((v.ps.flatMap v.a.word).flatMap K.toBytes) := ks_of_has (fun i hi ↦ by
    rw [hl] at hi
    have hs : i / 48 < v.ps.length := by omega
    have e := ProverAsm.Whir.Rec.OpenFirst.flat_get (z := (0 : K)) (row_length hT) hs (Nat.mod_lt i (by decide : 0 < 48))
    rw [Nat.div_add_mod] at e
    rw [h.2 i hi]
    show ((v.a.word (v.ps.getD (i / 48) 0)).getD (i % 48) 0).lane.toNat = ((v.ps.flatMap v.a.word).getD i 0).lane.toNat
    rw [e, List.getD_eq_getElem _ _ hs]) fun i hi ↦ hm i (by omega)
  have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hb
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hl, show 8 * (48 * v.ps.length) = v.ps.length * 384 by omega] at this
  rw [this, List.flatMap_assoc]

/-- **The leaves**: what `LeafHasher::hash` writes. -/
theorem leaves_level {d : DataMem} {X : BitVec 64} {im : Nat}
    (h : BytesAt d X (leafDigests false 384 im (Vector.replicate 25 0) (v.ps.flatMap fun q ↦ (v.a.word q).flatMap K.toBytes) v.ps.length)) : LevelAt d (v.lst 0) 0 0 v.ps.length X := fun i hi ↦ by
  refine ⟨rowHasher.hash keccakF1600 (v.rowsB.getD i []), ?_, ?_⟩
  · show ((Builder.hashLeaves keccakF1600 _ 0 v.rowsB).nodes 0 (0 + i)) = _
    rw [ProverAsm.Commit.X64.Absorb.hashLeaves_nodes, ite_eq_left ⟨rfl, Nat.zero_le _, by rw [rowsB_length]; omega⟩, Nat.zero_add, Nat.sub_zero]
  · have := ProverAsm.Commit.X64.Absorb.bytesAt_flatMap_range (w := 32) (fun i ↦ NativeProver.Transcript.length_digestBytes _) h hi
    rw [chunk_flat (rowB_length hT) hi] at this
    rw [List.getD_eq_getElem _ _ (by rw [rowsB_length]; exact hi)]
    unfold Vw.rowsB
    rw [List.getElem_map]
    exact this

omit hT [Kraken.Labels] in
/-- **The next level**: what `hash_many_from_state_uninit` writes. -/
theorem next_level {d d' : DataMem} {X Y : BitVec 64} {t : Nat} (h : LevelAt d (v.lst t) t 0 (v.ps.length / 2 ^ t) X) (hm : v.ps.length / 2 ^ t % 2 = 0)
    (hout : BytesAt d' Y (hashMany (bytesOf d X (32 * (v.ps.length / 2 ^ t))) 64 (Vector.replicate 25 0) (v.ps.length / 2 ^ t / 2))) : LevelAt d' (v.lst (t + 1)) (t + 1) 0 (v.ps.length / 2 ^ (t + 1)) Y := by
  have e : v.lst (t + 1) = (v.lst t).climbLevel keccakF1600 t 0 (v.ps.length / 2 ^ t) := by
    refine (Builder.climb_succ t _ 0 0 _).trans ?_
    rw [Nat.zero_add, Nat.zero_shiftRight, Nat.shiftRight_eq_div_pow, show v.rowsB.length / 2 ^ t = v.ps.length / 2 ^ t by rw [rowsB_length]]
    rfl
  have := ProverAsm.Commit.X64.Absorb.level_hashMany (f := 0) h hm rfl hout
  rw [e, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact this

end

section
variable {g : Nat} (hn : v.ps.length = 16 * g) (hg : 0 < g)
include hn hg

/-- The block with one more level: what the call wrote is that level. -/
theorem lvO_succ {lp : BitVec 64} {t : Nat} (ht : t < 4) {d d' : DataMem} (h : (v.lvO lp (t + 1)).P d) (hs : ∀ i < 32 * flatStart v.ps.length (t + 1), d'.get? (lp + BitVec.ofNat 64 i) = d.get? (lp + BitVec.ofNat 64 i))
    (hout : BytesAt d' (v.lvA lp (t + 1)) (hashMany (bytesOf d (v.lvA lp t) (32 * (v.ps.length / 2 ^ t))) 64 (Vector.replicate 25 0) (v.ps.length / 2 ^ t / 2))) : (v.lvO lp (t + 2)).P d' := fun l hl ↦ by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := ProverAsm.Whir.Rec.OpenFirst.climb_nums hn hg ht
  by_cases he : l = t + 1
  · subst he
    exact ⟨next_level (h t (by omega)).1 (by omega) hout, c9⟩
  · have hb := ProverAsm.Whir.Rec.OpenFirst.climb_before hn (show l ≤ t by omega) ht
    obtain ⟨h1, h2⟩ := h l (by omega)
    refine ⟨ProverAsm.Whir.Rec.OpenFirst.level_keep h1 fun i hi ↦ ?_, h2⟩
    unfold Vw.lvA
    rw [shift_add]
    exact hs _ (by omega)

omit hg in
/-- **The levels below the cut**, in the block that is cut to them. -/
theorem locs_of (hc : cutOf v.a.N = 4) {lp lp' : BitVec 64} {d d' : DataMem} (h : (v.lvO lp 5).P d) (hs : ∀ i < 32 * v.lc, d'.get? (lp' + BitVec.ofNat 64 i) = d.get? (lp + BitVec.ofNat 64 i)) :
    (v.locO lp' v.lc).P d' := fun l hl i hi ↦ by
  rw [hc] at hl
  have hlc : v.lc = flatStart v.ps.length 4 := by unfold Vw.lc; rw [hc]; rfl
  have hb := ProverAsm.Whir.Rec.OpenFirst.climb_before hn (show l ≤ 3 by omega) (show 3 < 4 by decide)
  have hlt : flatStart v.ps.length l + i < v.lc := by rw [hlc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hb
  obtain ⟨n, h1, h2⟩ := (h l (by omega)).1 i hi
  rw [Nat.zero_add] at h1
  refine ⟨hlt, n, by rw [loc_eq, lst_low (by omega)]; exact h1, fun t ht ↦ ?_⟩
  have : t < 32 := by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht
  rw [← h2 t ht]
  unfold Vw.lvA
  rw [shift_add, shift_add, shift_add, show 32 * flatStart v.ps.length l + (32 * i + t) = 32 * (flatStart v.ps.length l + i) + t by omega]
  exact hs _ (by omega)

end

end

#guard_axioms leaves_level
#guard_axioms locs_of

end ProverX64V3Clmul.Whir.LigeroOpen
