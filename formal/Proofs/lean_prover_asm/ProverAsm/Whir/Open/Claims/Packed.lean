module

public import ProverAsm.Whir.Open.Claims.Kit
import ProverAsm.Whir.X64.FoldRows.Loop
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A table's two packed forms, by words

- `pairSrc`, `planarSrc`: the word of a group of eight entries, 24 words, that goes to word `w` of the group in `pairs8` and in `planar8`.
- `groupWord`: a word of a group. `packed_bytes`: the bytes of a form from its words. `pairs8_eq`, `planar8_eq`: the two forms of the contract.
- `copied32`: a word that the code puts together from its two halves.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Whir ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The word of a group's entries at word `w` of `pairs8`'s group. -/
def pairSrc (w : Nat) : Nat := if w < 8 then 6 * (w / 2) + w % 2 else if w < 16 then 6 * ((w - 8) / 2) + 3 + w % 2 else 3 * (w - 16) + 2

/-- The same for `planar8`. -/
def planarSrc (w : Nat) : Nat := 3 * (4 * (w / 12) + w % 4) + w % 12 / 4

/-- Word `s` of the group `g` of eight entries of `t`. -/
def groupWord (t : Array E) (g s : Nat) : K := limbOf (t.getD (8 * g + s / 3) 0) (s % 3)

/-- The words of `G` groups of `t`, in the order `src`. -/
def packed (t : Array E) (src : Nat → Nat) (G : Nat) : List UInt8 := (List.range G).flatMap fun g ↦ (List.range 24).flatMap fun w ↦ (groupWord t g (src w)).toBytes

end

public section

theorem pairs8_eq (t : Array E) : pairs8 t = packed t pairSrc (t.size / 8) := by
  unfold pairs8 packed
  refine List.flatMap_congr fun g _ ↦ ?_
  simp [List.range, List.range.loop, pairSrc, groupWord, limbOf, E.limb]

theorem planar8_eq (t : Array E) : planar8 t = packed t planarSrc (t.size / 8) := by
  unfold planar8 packed
  refine List.flatMap_congr fun g _ ↦ ?_
  simp [List.range, List.range.loop, planarSrc, groupWord]

theorem flat_bytes {d : DataMem} {p : BitVec 64} {c : Nat} {f : Nat → List UInt8} (hl : ∀ i, (f i).length = c) : ∀ {n : Nat}, (∀ i < n, BytesAt d (off p (c * i)) (f i)) → BytesAt d p ((List.range n).flatMap f)
  | 0, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ProverAsm.Commit.X64.Finish.bytesAt_append (flat_bytes hl fun i hi ↦ h i (by omega)) ?_
    rw [length_flat (n := c) _ fun i _ ↦ hl i, List.length_range]
    exact h n (Nat.lt_succ_self n)

/-- **The bytes of a packed form** from its words. -/
theorem packed_bytes {d : DataMem} {p : BitVec 64} {t : Array E} {src : Nat → Nat} {G : Nat} (h : ∀ g < G, ∀ w < 24, WordAt d (off p (192 * g + 8 * w)) 8 (groupWord t g (src w)).lane.toNat) :
    BytesAt d p (packed t src G) := by
  refine flat_bytes (c := 192) (fun g ↦ (length_flat (n := 8) _ fun w _ ↦ K_length _).trans rfl) fun g hg ↦ flat_bytes (c := 8) (fun w ↦ K_length _) fun w hw ↦ ?_
  rw [off_off]
  have := (ProverAsm.Bus.X64.usizeAt_of_wordAt (h g hg w hw) (UInt64.toNat_lt _)).2
  rwa [show (groupWord t g (src w)).lane.toNat.toUInt64 = (groupWord t g (src w)).lane from UInt64.ofNat_toNat] at this

/-- The words of a group, from the entries. -/
theorem group_word {d : DataMem} {p : BitVec 64} {t : Array E} {g s : Nat} (h : EAt d (off p (24 * (8 * g + s / 3))) (t.getD (8 * g + s / 3) 0)) :
    WordAt d (off (off p (192 * g)) (8 * s)) 8 (groupWord t g s).lane.toNat := by
  have h3 : s % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Whir.X64.FoldRows.eAt_limb h ⟨s % 3, h3⟩)
  have e : (groupWord t g s) = (t.getD (8 * g + s / 3) 0).limb ⟨s % 3, h3⟩ := by
    unfold groupWord limbOf
    rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with h | h | h <;> simp [h]
  rw [e, off_off, show 192 * g + 8 * s = 24 * (8 * g + s / 3) + 8 * (s % 3) by omega, ← off_off]
  exact h1

/-- **A word from its two halves.** -/
theorem copied32 (x : BitVec 64) :
    BinOp.or.apply .W64 (UnOp.apply .trunc .W32 x) (BinOp.shl.apply .W64 (BinOp.shr.apply .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  rw [shrW x (by decide), shlW _ (by decide)]
  show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 (NativeRustcX64.Sym.ext .W32 (NativeRustcX64.Sym.low .W32 x)) ||| NativeRustcX64.Sym.low .W64 _) = x
  rw [ext64', low64', low64']
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  show (BitVec.setWidth 64 (BitVec.setWidth 32 x) ||| x >>> 32 <<< 32).getLsbD i = _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show 32 + (i - 32) = i by omega]

end

#guard_axioms pairs8_eq
#guard_axioms planar8_eq
#guard_axioms packed_bytes
#guard_axioms copied32

end ProverAsm.Whir.Open.Claims
