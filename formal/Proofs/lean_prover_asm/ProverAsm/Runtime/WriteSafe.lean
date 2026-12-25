module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.Cfg.Call2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Byte ranges and the bytes a function may write

Generic facts on byte ranges that the machine proofs of runtime callers share: `Apart` is
symmetric (`Apart.symm'`), a byte below `n` of a range is in it (`inRange_of_lt`), ranges with no
common byte are apart (`apart_of_bytes`), `Kept` keeps data memory (`mapped_kept`, `unm_of_kept`),
and an 8-byte `WordAt` holds the word's bytes (`bytes_of_wordAt`).

`ByteSafe σ' a`: a byte a function may write with the runtime at `σ'`, none of the runtime's and no
GOT slot's (`GotByte`). A live block's bytes are safe (`safe_live`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A byte of the runtime's GOT slots. -/
def GotByte [Kraken.Labels] (a : BitVec 64) : Prop :=
  ∃ l ∈ runtimeSyms, ∃ i < 8, a = gotAddr l + BitVec.ofNat 64 i

/-- A byte a function may write with the runtime at `σ'`: none of the runtime's, no GOT slot's. -/
def ByteSafe [Kraken.Labels] (σ' : RtState) (a : BitVec 64) : Prop := ¬σ'.own a ∧ ¬GotByte a

end

public section

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_of_lt (b : BitVec 64) {j n : Nat} (h : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- `n2` bytes whose bytes are none of `n` bytes', both not wrapping, are apart from them. -/
theorem apart_of_bytes {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n2, ¬InRange b n (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h j hj (by rw [← hj']; exact inRange_of_lt _ hi)

theorem mapped_kept {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) : Mapped d' a n := fun i hi => hk _ (h i hi)

/-- A byte not data memory after a `Kept` step was not data memory before it. -/
theorem unm_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64} (h : (d1.get? a).isNone) :
    (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

theorem digitSum_lt (f : Nat → Nat) (hf : ∀ i, f i < 256) : ∀ n,
    ((List.range n).map fun i ↦ f i * 256 ^ i).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := digitSum_lt f hf n
    have := hf n
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    nlinarith

theorem digitSum_digit (f : Nat → Nat) (hf : ∀ i, f i < 256) : ∀ n j, j < n →
    ((List.range n).map fun i ↦ f i * 256 ^ i).sum / 256 ^ j % 256 = f j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    have hlt := digitSum_lt f hf n
    have hfn := hf n
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases Nat.lt_or_ge j n with hj | hj
    · have ih := digitSum_digit f hf n j hj
      have hp : 256 ^ n = 256 ^ j * (256 * 256 ^ (n - j - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm (f n) (256 ^ j), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ ((Nat.pow_pos (by decide))), Nat.add_mod,
        show f n * (256 * 256 ^ (n - j - 1)) = 256 * (256 ^ (n - j - 1) * f n) by ring,
        Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, ih]
    · have hjn : j = n := by omega
      subst hjn
      rw [Nat.add_mul_div_right _ _ ((Nat.pow_pos (by decide))),
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hfn]

/-- **The bytes of a word in memory**: an 8-byte `WordAt` of `x` holds `x`'s bytes. -/
theorem bytes_of_wordAt {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  intro i hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  have hw := h.2
  unfold wordOf at hw
  have hd := digitSum_digit (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun _ ↦ UInt8.toNat_lt _) 8 i hi
  rw [hw, hb] at hd
  simp only [Option.getD_some] at hd
  rw [hb, Sym.byteOf, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', Nat.pow_mul, ← hd]

/-- A byte of a live block is safe. -/
theorem safe_live [Kraken.Labels] {rt : Runtime} {σ' : RtState} {d : DataMem} (hat : RtAt rt σ' d)
    {b : BitVec 64 × Nat} (hb : b ∈ σ'.live) {i : Nat} (hi : i < b.2) :
    ByteSafe σ' (b.1 + BitVec.ofNat 64 i) := by
  refine ⟨hat.2.1.1 b hb i hi, fun ⟨l, hl, j, hj, he⟩ => ?_⟩
  have hga := hat.2.2.2.1 b hb l hl j hj
  rw [← he] at hga
  exact hga (inRange_of_lt _ hi)

end

end ProverAsm.Runtime
