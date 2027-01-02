module

public import ProverAsm.Mle.BitFold
public import ProverAsm.Whir.Open.Terms.Keep
import ProverAsm.Commit.X64.Keep.Post
import ProverAsm.Heavy

/-!
# The ring's `BitFold`: its tables

`lookup_at`, `nibble_at`: what `BitFold::new` leaves, entry by entry, is the two tables of the layout (`lookupTables`, `nibbleTables`).
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

public section

variable {d : DataMem} {t : BitVec 64} {w : Array E}

/-- A list of pieces of `c` bytes is in memory where each piece is. -/
theorem bytes_range {f : Nat → List UInt8} {c n : Nat} {p : BitVec 64} (hc : ∀ j, (f j).length = c) (h : ∀ j < n, BytesAt d (off p (c * j)) (f j)) : BytesAt d p ((List.range n).flatMap f) := by
  intro i hi
  have hl : ((List.range n).flatMap f).length = c * n := (length_flat _ fun j _ ↦ hc j).trans (by rw [List.length_range])
  rw [hl] at hi
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.zero_mul] at hi; exact Nat.not_lt_zero _ hi
  have hj : i / c < n := Nat.div_lt_of_lt_mul hi
  have ht : i % c < c := Nat.mod_lt _ hc0
  have e : c * (i / c) + i % c = i := Nat.div_add_mod _ _
  have h1 := ProverAsm.Commit.X64.Keep.getElem?_flatMap_const hc (List.range n) (i / c) (i % c) (by rw [List.length_range]; exact hj) ht
  rw [e, List.getElem_range, List.getElem?_eq_getElem (by rw [hl]; exact hi)] at h1
  have h2 := h _ hj (i % c) (by rw [hc]; exact ht)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, e] at h2
  rw [h2, h1, List.getElem?_eq_getElem]

theorem pad_range {f g : Nat → E} {n : Nat} (h1 : ∀ v < n, f v = g v) (h2 : ∀ v, n ≤ v → g v = 0) : (List.range n).map f ++ [0, 0, 0] = (List.range (n + 3)).map g := by
  rw [List.range_succ, List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_append, List.map_congr_left fun v hv ↦ h1 v (List.mem_range.mp hv)]
  simp only [List.map_cons, List.map_nil, h2 n (Nat.le_refl _), h2 (n + 1) (by omega), h2 (n + 2) (by omega), List.append_assoc]
  rfl

theorem lookup_entry {j : Nat} : ((List.range 256).map fun v ↦ (List.range 8).foldl (fun s b ↦ if v.testBit b then s + w.getD (8 * j + b) 0 else s) 0) ++ [0, 0, 0] = (List.range 259).map ((Mle.bitFoldNew w).tables j) := by
  refine pad_range (n := 256) (fun v hv ↦ ?_) fun v ↦ Mle.bitFoldNew_tables_pad _ _
  have h : ∀ u : Nat → E, Mle.lookupTable u v = Mle.subsetSum u v := fun u ↦ by
    have h1 := Mle.byteSums_getD u hv
    have h2 := Mle.lookupTable_eq u hv
    exact h2.trans h1
  rw [Mle.foldl_if_add_eq_sum, Mle.bitFoldNew]
  simp only [Mle.lookupTables]
  rw [h, Mle.subsetSum]

/-- **The byte tables** of the layout. -/
theorem lookup_at (h : ∀ j < w.size / 8, ∀ v < 259, BytesAt d (off t (6216 * j + 24 * v)) ((Mle.bitFoldNew w).tables j v).toBytes) : BytesAt d t ((lookupTables w).flatMap E.toBytes) := by
  unfold lookupTables
  simp only [lookup_entry]
  rw [List.flatMap_assoc]
  refine bytes_range (c := 6216) (fun j ↦ ?_) fun j hj ↦ ?_
  · rw [List.flatMap_map]
    exact (length_flat (n := 24) _ fun _ _ ↦ NativeProver.Transcript.length_toBytes _).trans (by rw [List.length_range])
  · rw [List.flatMap_map]
    exact bytes_range (fun _ ↦ NativeProver.Transcript.length_toBytes _) fun v hv ↦ by rw [off_off]; exact h j hj v hv

theorem byte_entry (x : E) {o : Nat} (ho : o < 24) : Mle.byteOf x o = byteOf x o := by
  interval_cases o <;> rfl

theorem nibble_entry {c o h i : Nat} (ho : o < 24) : (List.range 4).foldl (fun acc t ↦ if (i % 16).testBit t then acc ^^^ byteOf (w.getD (8 * c + 4 * h + t) 0) o else acc) 0 = (Mle.bitFoldNew w).nibbles (24 * c + o) h i := by
  show _ = Mle.nibbleEntry (fun t ↦ w.getD (8 * ((24 * c + o) / 24) + t) 0) ((24 * c + o) % 24) h i
  rw [show (24 * c + o) / 24 = c by omega, show (24 * c + o) % 24 = o by omega]
  unfold Mle.nibbleEntry
  refine congrArg (fun f ↦ (List.range 4).foldl f 0) (funext fun acc ↦ funext fun t ↦ ?_)
  have hc : ((i % 16) >>> t &&& 1 = 1) ↔ (i % 16).testBit t = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    simp
  simp only [hc, byte_entry _ ho, Nat.add_assoc]

/-- **The nibble tables** of the layout. -/
theorem nibble_at (h : ∀ e < 24 * (w.size / 8), ∀ b < 2, ∀ i < 32, d.get? (off t (64 * e + 32 * b + i)) = some ((Mle.bitFoldNew w).nibbles e b i)) : BytesAt d t (nibbleTables w) := by
  unfold nibbleTables
  have h3 : ∀ c o b, ((List.range 32).map fun i ↦ (List.range 4).foldl (fun acc t ↦ if (i % 16).testBit t then acc ^^^ byteOf (w.getD (8 * c + 4 * b + t) 0) o else acc) 0).length = 32 := fun c o b ↦ by rw [List.length_map, List.length_range]
  have h2 : ∀ c o, ((List.range 2).flatMap fun b ↦ (List.range 32).map fun i ↦ (List.range 4).foldl (fun acc t ↦ if (i % 16).testBit t then acc ^^^ byteOf (w.getD (8 * c + 4 * b + t) 0) o else acc) 0).length = 64 := fun c o ↦
    (length_flat _ fun b _ ↦ h3 c o b).trans rfl
  refine bytes_range (c := 1536) (fun c ↦ (length_flat _ fun o _ ↦ h2 c o).trans rfl) fun c hc ↦ bytes_range (h2 c) fun o ho ↦ bytes_range (h3 c o) fun b hb ↦ fun i hi ↦ ?_
  rw [h3] at hi
  rw [List.getElem_map, List.getElem_range, nibble_entry ho, off_off, off_off, ← h (24 * c + o) (by omega) b hb i hi, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 3
  omega

end

#guard_axioms lookup_at
#guard_axioms nibble_at

end ProverAsm.Whir.Open.RingTerms
