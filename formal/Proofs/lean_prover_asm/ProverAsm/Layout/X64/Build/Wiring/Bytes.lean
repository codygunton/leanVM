module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Model.OrchA.Bus
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.Bytes

/-!
# The bus's wiring in `cpu::prove_execution`: the lists as byte strings

`Run` keeps the contents of the code's blocks as byte strings. This module says what they hold:

- `Entries bs l`: the entries of 16 bytes of `block_kappa_sources`, of which the code reads the first word, the source;
- `Owners bs l`: the `Option<(usize, usize)>`s of an owner list;
- `srcPush`, `srcPull`, `srcCount`: the sources of the three sides, and `owners_src`: their owners (`ownOf`) are
  `prove_balance`'s, for a layout that `busBlocks` builds.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 ProverAsm.Runtime
open LeanVM.Protocol.Verifier (tables globalColumnBases busBlocks)
open ProverAsm.Contract.Bus.Balance (OptPairAt)
open ProverAsm.Bus.X64 (usizeAt_of_wordAt)

@[expose] public section

/-- The byte string `bs` holds the word `v` at `o`. -/
def HasWord (bs : List UInt8) (o v : Nat) : Prop :=
  v < 2 ^ 64 ∧ ∀ i < 8, bs[o + i]? = some (UInt8.ofNat (v / 256 ^ i))

theorem HasWord.wordAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} {o v : Nat} (h : HasWord bs o v)
    (hb : BytesAt d a bs) : WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_digits h.1 fun i hi => by
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp (h.2 i hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb _ hl, he]

theorem hasWord_of {d : DataMem} {a : BitVec 64} {n o v : Nat} (hv : v < 2 ^ 64)
    (h : WordAt d (a + BitVec.ofNat 64 o) 8 v) (ho : o + 8 ≤ n) : HasWord (bytesOf d a n) o v :=
  ⟨hv, fun i hi => by
    have := h.byte hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    unfold bytesOf
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, this, Option.getD_some]⟩

theorem HasWord.left {a : List UInt8} {o v : Nat} (h : HasWord a o v) (b : List UInt8) : HasWord (a ++ b) o v :=
  ⟨h.1, fun i hi => by
    have hl := (List.getElem?_eq_some_iff.mp (h.2 i hi)).1
    rw [List.getElem?_append_left hl, h.2 i hi]⟩

theorem HasWord.right {b : List UInt8} {o v : Nat} (h : HasWord b o v) (a : List UInt8) :
    HasWord (a ++ b) (a.length + o) v :=
  ⟨h.1, fun i hi => by
    rw [List.getElem?_append_right (by omega), show a.length + o + i - a.length = o + i by omega, h.2 i hi]⟩

theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  simp [bytesOf]

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {x y : List UInt8} (h1 : BytesAt d a x)
    (h2 : BytesAt d (a + BitVec.ofNat 64 x.length) y) : BytesAt d a (x ++ y) := fun i hi => by
  rw [List.length_append] at hi
  by_cases hx : i < x.length
  · rw [List.getElem_append_left hx]
    exact h1 i hx
  · rw [List.getElem_append_right (by omega), ← h2 (i - x.length) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show x.length + (i - x.length) = i by omega]

theorem bytesAt_self {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : BytesAt d a (bytesOf d a n) :=
  fun i hi => by
    rw [bytesOf_length] at hi
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    rw [hb, Option.getD_some]

/-! ## The sources -/

/-- The entries of `block_kappa_sources` with the sources `l`. -/
def Entries (bs : List UInt8) (l : List Nat) : Prop :=
  bs.length = 16 * l.length ∧ ∀ j (h : j < l.length), HasWord bs (16 * j) l[j]

theorem Entries.append {a b : List UInt8} {l m : List Nat} (h1 : Entries a l) (h2 : Entries b m) :
    Entries (a ++ b) (l ++ m) := by
  refine ⟨by rw [List.length_append, List.length_append, h1.1, h2.1]; omega, fun j hj => ?_⟩
  rw [List.length_append] at hj
  by_cases hl : j < l.length
  · rw [List.getElem_append_left hl]
    exact (h1.2 j hl).left b
  · rw [List.getElem_append_right (by omega)]
    have := (h2.2 (j - l.length) (by omega)).right a
    rwa [h1.1, show 16 * l.length + 16 * (j - l.length) = 16 * j by omega] at this

/-- The sources of a side: the framework's `front`, then `ks[t]` entries of each table `t`. -/
def srcOf (front ks : List Nat) : List Nat := front ++ ks.zipIdx.flatMap fun x => List.replicate x.1 (2 + x.2)

/-- **The push side's sources**: `0` for a block of no log-size or the bytecode's, `1` for the memory's, `2 + t` for a
block of table `t`. -/
def srcPush : List Nat := srcOf [0, 1, 0] [5, 5, 3, 5, 6, 32]

/-- **The pull side's sources.** -/
def srcPull : List Nat := srcOf [0, 1, 0] [5, 5, 3, 5, 6, 32]

/-- **The count side's sources.** -/
def srcCount : List Nat := srcOf [] [4, 4, 2, 4, 4, 31]

theorem src_len : srcPush.length = 59 ∧ srcPull.length = 59 ∧ srcCount.length = 49 := by decide +kernel

theorem src_lt : ∀ s ∈ srcPush ++ srcPull ++ srcCount, s < 8 := by decide +kernel

/-- The tables' count columns, from the prover's list of them. -/
theorem countLens : tables.map (fun t => t.countColumns.length) = [4, 4, 2, 4, 4, 31] := by
  have h := congrArg (List.map List.length) ProverAsm.Model.Layout.countColumnsRs_eq
  rw [List.map_map] at h
  exact h.symm.trans (by decide +kernel)

/-! ## The owners -/

/-- The owner of a block with the source `s`. -/
def ownOf (s : Nat) : Option (Nat × Nat) :=
  if 2 ≤ s then some (s - 2, globalColumnBases.getD (s - 2) 0) else none

/-- An `Option<(usize, usize)>` at `o` of the string. -/
def OwnerB (bs : List UInt8) (o : Nat) : Option (Nat × Nat) → Prop
  | none => HasWord bs o 0
  | some (x, y) => HasWord bs o 1 ∧ HasWord bs (o + 8) x ∧ HasWord bs (o + 16) y

/-- The owners `l`, 24 bytes each. -/
def Owners (bs : List UInt8) (l : List (Option (Nat × Nat))) : Prop :=
  bs.length = 24 * l.length ∧ ∀ j (h : j < l.length), OwnerB bs (24 * j) l[j]

theorem OwnerB.left {a : List UInt8} {o : Nat} : ∀ {x : Option (Nat × Nat)}, OwnerB a o x → ∀ b, OwnerB (a ++ b) o x
  | none, h, b => HasWord.left h b
  | some _, h, b => ⟨h.1.left b, h.2.1.left b, h.2.2.left b⟩

theorem OwnerB.right {b : List UInt8} : ∀ {x : Option (Nat × Nat)}, OwnerB b 0 x → ∀ a : List UInt8,
    OwnerB (a ++ b) a.length x
  | none, h, a => HasWord.right h a
  | some _, h, a => ⟨HasWord.right h.1 a, HasWord.right h.2.1 a, HasWord.right h.2.2 a⟩

theorem Owners.nil : Owners [] [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Owners.snoc {bs b : List UInt8} {l : List (Option (Nat × Nat))} {x : Option (Nat × Nat)} (h : Owners bs l)
    (hb : b.length = 24) (hx : OwnerB b 0 x) : Owners (bs ++ b) (l ++ [x]) := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, hb, List.length_singleton]; omega, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  by_cases hl : j < l.length
  · rw [List.getElem_append_left hl]
    exact (h.2 j hl).left b
  · obtain rfl : j = l.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    have := hx.right bs
    rwa [h.1] at this

/-- **The owners in memory**, as `prove_balance` reads them. -/
theorem Owners.at {d : DataMem} {a : BitVec 64} {bs : List UInt8} {l : List (Option (Nat × Nat))} (h : Owners bs l)
    (hb : BytesAt d a bs) (j : Nat) (hj : j < l.length) : OptPairAt d (a + BitVec.ofNat 64 (24 * j)) l[j] := by
  have := h.2 j hj
  have hu : ∀ {o v : Nat}, HasWord bs o v → ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 o) v :=
    fun hw => usizeAt_of_wordAt (hw.wordAt hb) hw.1
  cases hl : l[j] with
  | none =>
    rw [hl] at this
    exact hu this
  | some x =>
    rw [hl] at this
    refine ⟨hu this.1, ?_, ?_⟩
    · show ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8) _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hu this.2.1
    · show ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16) _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hu this.2.2

/-- **The sources' owners are `block_owners`'**, for the blocks of six tables. -/
theorem owners_src {hs rs : List Nat} (hh : hs.length = 6) (hr : rs.length = 6) :
    ProverAsm.Model.Bus.Balance.ownersOf 3 (busBlocks hs rs).1 = srcPush.map ownOf ∧
    ProverAsm.Model.Bus.Balance.ownersOf 3 (busBlocks hs rs).2.1 = srcPull.map ownOf ∧
    ProverAsm.Model.Bus.Balance.ownersOf 0 (busBlocks hs rs).2.2 = srcCount.map ownOf := by
  match hs, hh, rs, hr with
  | [_, _, _, _, _, _], _, [_, _, _, _, _, _], _ =>
    refine ⟨by rfl, by rfl, ?_⟩
    have hl := countLens
    simp only [tables, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hl
    simp only [ProverAsm.Model.Bus.Balance.ownersOf, busBlocks, tables, List.zip_cons_cons, List.zip_nil_right,
      List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_map, Function.comp_def, List.map_const', h0, h1,
      h2, h3, h4, h5]
    rfl

end

end ProverAsm.Layout.X64.Wiring
