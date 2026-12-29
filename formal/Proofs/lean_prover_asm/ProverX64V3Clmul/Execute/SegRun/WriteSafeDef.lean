module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.Cfg.Call2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Part of `WriteSafe` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.WriteSafe`:
`apart_of_bytes`, `mapped_kept`, `inRange_of_lt`, `safe_live`, `GotByte`, `ByteSafe`.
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
