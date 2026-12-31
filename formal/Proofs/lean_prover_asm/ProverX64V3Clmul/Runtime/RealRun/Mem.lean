module

public import Bridge.Elf.X64.Basic

/-!
# A recorded memory, and Kraken's data memory of it

A record of the pinned prover's process holds its memory as regions, each a run of bytes from an address. Here:

- `Region`, `byteAt rs a`: the byte at `a` in the first region of `rs` that holds it. This is what the checks evaluate,
  compiled, on memories of gigabytes.
- `toMem rs`: the same memory as Kraken's `DataMem`, built byte by byte; `noncomputable`, so no check evaluates it.
  `toMem_get?`: for regions that do not wrap around (`fits`), the two agree at each address.
- `mappedB` and `mapped_of`: the check of `Mapped` and its lemma.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64

@[expose] public section

/-- The little-endian `u32` at the index `i`. -/
def u32At (b : ByteArray) (i : Nat) : Nat :=
  (b.get! (4 * i)).toNat + 256 * ((b.get! (4 * i + 1)).toNat + 256 * ((b.get! (4 * i + 2)).toNat +
    256 * (b.get! (4 * i + 3)).toNat))

/-- Bytes in the pages of `mem`: the page of the byte at offset `i` has its number at the index `first + i / 4096` of `pages`. -/
structure PageSrc where
  mem : ByteArray
  pages : ByteArray
  start : Nat
  first : Nat

def PageSrc.get (p : PageSrc) (i : Nat) : UInt8 := p.mem.get! (4096 * u32At p.pages (p.first + i / 4096) + (p.start + i) % 4096)

/-- A recorded region: `size` bytes from the address `base`, the one at offset `i` being `get i` (a lookup in the
record's pages, no copy). `src`: the pages that `get` reads, if it reads pages: a check can compare two regions by the
pages' numbers (`Pages.lean`). -/
structure Region where
  base : Nat
  size : Nat
  get : Nat → UInt8
  perms : String := ""
  name : String := ""
  src : Option PageSrc := none
  src_ok : ∀ p, src = some p → get = p.get := by intro _ h; cases h

/-- The region holds the address `a`. -/
def Region.has (g : Region) (a : Nat) : Bool := decide (g.base ≤ a) && decide (a < g.base + g.size)

/-- The region's byte at the address `a`. -/
def Region.byte (g : Region) (a : Nat) : UInt8 := g.get (a - g.base)

/-- **The byte at `a`** in the first region that holds it. -/
def byteAt : List Region → Nat → Option UInt8
  | [], _ => none
  | g :: gs, a => if g.has a then some (g.byte a) else byteAt gs a

/-- The memory `m` with the first `n` bytes of the region `g` written over it. -/
def insertN (g : Region) : Nat → DataMem → DataMem
  | 0, m => m
  | n + 1, m => (insertN g n m).insert (BitVec.ofNat 64 (g.base + n)) (g.get n)

/-- **The regions as Kraken's data memory**, the first region over the later ones. -/
noncomputable def toMem : List Region → DataMem
  | [] => ∅
  | g :: gs => insertN g g.size (toMem gs)

/-- No region wraps around the address space. -/
def fits (rs : List Region) : Bool := rs.all fun g ↦ decide (g.base + g.size ≤ 2 ^ 64)

/-- **The check of `Mapped d a n`**: one region holds all, or else byte by byte. -/
def mappedB (rs : List Region) (a : BitVec 64) (n : Nat) : Bool :=
  (decide (a.toNat + n ≤ 2 ^ 64) && rs.any fun g ↦ decide (g.base ≤ a.toNat) && decide (a.toNat + n ≤ g.base + g.size)) ||
    (List.range n).all fun i ↦ (byteAt rs (a + BitVec.ofNat 64 i).toNat).isSome

/-- The bytes `bs` are at `a + i` and on. -/
def bytesAll (rs : List Region) (a : BitVec 64) : Nat → List UInt8 → Bool
  | _, [] => true
  | i, b :: bs => byteAt rs (a + BitVec.ofNat 64 i).toNat == some b && bytesAll rs a (i + 1) bs

end

public section

theorem insertN_get? (g : Region) (m : DataMem) (a : BitVec 64) :
    ∀ n, g.base + n ≤ 2 ^ 64 → (insertN g n m).get? a =
      if g.base ≤ a.toNat ∧ a.toNat < g.base + n then some (g.get (a.toNat - g.base)) else m.get? a
  | 0, _ => by simp [insertN]; omega
  | n + 1, h => by
    rw [insertN, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?,
      insertN_get? g m a n (by omega)]
    by_cases e : a.toNat = g.base + n
    · have ha : BitVec.ofNat 64 (g.base + n) = a := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact e.symm
      have h1 : g.base ≤ a.toNat ∧ a.toNat < g.base + (n + 1) := by omega
      simp only [ha, beq_self_eq_true, h1, and_self, ↓reduceIte, show a.toNat - g.base = n by omega]
    · have hne : (BitVec.ofNat 64 (g.base + n) == a) = false := by
        rw [beq_eq_false_iff_ne]; intro h'; apply e; rw [← h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hin : g.base ≤ a.toNat ∧ a.toNat < g.base + n
      · have h2 : g.base ≤ a.toNat ∧ a.toNat < g.base + (n + 1) := by omega
        simp only [hin, h2, and_self, ↓reduceIte]
      · have h2 : ¬ (g.base ≤ a.toNat ∧ a.toNat < g.base + (n + 1)) := by omega
        simp only [hin, h2, ↓reduceIte]

/-- **The data memory of the regions is the recorded one**, at each address. -/
theorem toMem_get? : ∀ {rs : List Region}, fits rs = true → ∀ a : BitVec 64, (toMem rs).get? a = byteAt rs a.toNat
  | [], _, a => by simp [toMem, byteAt]
  | g :: gs, h, a => by
    simp only [fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toMem, insertN_get? g _ a _ h.1, byteAt, toMem_get? (by simpa [fits] using h.2) a]
    simp only [Region.has, Region.byte, Bool.and_eq_true, decide_eq_true_eq]

theorem byteAt_isSome {rs : List Region} {a : Nat} {g : Region} (hg : g ∈ rs) (ha : g.has a = true) :
    (byteAt rs a).isSome := by
  induction rs with
  | nil => cases hg
  | cons g' gs ih =>
    rw [byteAt]
    split
    · rfl
    · rcases List.mem_cons.mp hg with rfl | hg
      · contradiction
      · exact ih hg

/-- **`mappedB` gives `Mapped`.** -/
theorem mapped_of {rs : List Region} (hf : fits rs = true) {a : BitVec 64} {n : Nat} (h : mappedB rs a n = true) :
    Mapped (toMem rs) a n := fun i hi ↦ by
  rw [toMem_get? hf]
  rw [mappedB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨hw, g, hg, h⟩ | h
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    refine byteAt_isSome hg ?_
    have := a.isLt
    rw [Region.has, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

theorem bytesAll_of {rs : List Region} {a : BitVec 64} : ∀ {bs : List UInt8} {k : Nat}, bytesAll rs a k bs = true →
    ∀ i (hi : i < bs.length), byteAt rs (a + BitVec.ofNat 64 (k + i)).toNat = some bs[i]
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: bs, k, h, i, hi => by
    rw [bytesAll, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => simpa only [Nat.add_assoc, Nat.add_comm 1, List.getElem_cons_succ] using bytesAll_of h.2 i (Nat.lt_of_succ_lt_succ hi)

end

end ProverX64V3Clmul.Runtime.RealRun
