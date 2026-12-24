module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Mem

/-!
# A node's memory across the climb's writes

- `FNode.At.setParent`: a node's `parent` and `parent_idx` rewritten, memory agreeing on its other
  bytes.
- `FNode.At.congr'`: a node's memory, in memory agreeing on its bytes.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr

set_option Elab.async false

@[expose] public section

theorem FNode.size_ge (n : FNode) : 368 ≤ n.size := by unfold FNode.size; split <;> omega

/-- **A node's `parent` and `parent_idx` rewritten**: memory agrees on the node's bytes but its
first `8` (`parent`) and `360`, `361` (`parent_idx`), which hold the new ones. -/
theorem FNode.At.setParent {d d' : DataMem} {n : FNode} (h : n.At d)
    (ha : ∀ t < n.size, 8 ≤ t → (t < 360 ∨ 362 ≤ t) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t))
    {p : BitVec 64} {pi : Nat} (hp : UsizeAt d' n.a p.toNat)
    (hpi : p ≠ 0 → WordAt d' (off n.a 360) 2 pi) : ({ n with p := p, pi := pi } : FNode).At d' := by
  have hsz := n.size_ge
  obtain ⟨h11, hlen, -, -, hvals, h0, hint⟩ := h
  refine ⟨h11, word_win hlen fun t h1 h2 => ha t (by omega) (by omega) (by omega), hp, hpi,
    fun j hj => ?_, h0, fun hh => ?_⟩
  · have hj' : j < n.vals.length := hj
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j hj'
    have hj11 : j < 11 := by omega
    exact ⟨usize_win a1 fun t h1 h2 => ha t (by omega) (by omega) (by omega),
      usize_win a2 fun t h1 h2 => ha t (by omega) (by omega) (by omega),
      usize_win a3 fun t h1 h2 => ha t (by omega) (by omega) (by omega),
      usize_win a4 fun t h1 h2 => ha t (by omega) (by omega) (by omega), a5, a6⟩
  · obtain ⟨hel, hed⟩ := hint hh
    have hs : n.size = 464 := by
      unfold FNode.size; simp only [show n.h ≠ 0 by exact Nat.pos_iff_ne_zero.mp hh, ↓reduceIte]
    refine ⟨hel, fun j hj => ?_⟩
    have hj12 : j < 12 := by
      have : j < n.edges.length := hj
      omega
    exact usize_win (hed j hj) fun t h1 h2 => ha t (by omega) (by omega) (by omega)

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
