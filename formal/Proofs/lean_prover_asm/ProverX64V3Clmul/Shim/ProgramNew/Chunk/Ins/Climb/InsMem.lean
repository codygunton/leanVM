module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Links
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Node

/-!
# A node's memory across an insert

`FNode.At.ins`: an internal node `X` of `L < 11` entries takes the entry `e` at `i ≤ L` and the edge
`c` at `i + 1` (`FNode.ins`), in memory where its keys, values and edges from `i` on moved one slot
up (`Win`, a `memmove`'s copy), the entry at `i` and the edge at `i + 1` written, its length `L + 1`,
its `parent` and `parent_idx` kept.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr

set_option Elab.async false

@[expose] public section

/-- The `n` bytes at `o2` from `a` in `d'` are those at `o1` in `d`. -/
def Win (d d' : DataMem) (a : BitVec 64) (o1 o2 n : Nat) : Prop :=
  ∀ t < n, d'.get? (a + BitVec.ofNat 64 (o2 + t)) = d.get? (a + BitVec.ofNat 64 (o1 + t))

/-- A `usize` moved by a window. -/
theorem usize_move {d d' : DataMem} {a : BitVec 64} {o1 o2 v : Nat} (h : UsizeAt d (off a o1) v)
    (hw : Win d d' a o1 o2 8) : UsizeAt d' (off a o2) v := by
  have hb := ProverAsm.Bus.X64.bytes_of_usizeAt h
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d') (a := off a o2) (x := BitVec.ofNat 64 v)
    fun t ht => by
      simp only [off]
      rw [Repr.addr_add, hw t ht, ← Repr.addr_add]
      exact hb t ht
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1] at this

/-- A window inside a larger one. -/
theorem Win.sub {d d' : DataMem} {a : BitVec 64} {o1 o2 n : Nat} (h : Win d d' a o1 o2 n)
    {k m : Nat} (hk : k + m ≤ n) : Win d d' a (o1 + k) (o2 + k) m := fun t ht => by
  rw [Nat.add_assoc, Nat.add_assoc]; exact h (k + t) (by omega)

/-- A window inside a larger one, its offsets named. -/
theorem Win.at {d d' : DataMem} {a : BitVec 64} {o1 o2 n : Nat} (h : Win d d' a o1 o2 n)
    (k m p1 p2 : Nat) (hk : k + m ≤ n) (e1 : p1 = o1 + k) (e2 : p2 = o2 + k) : Win d d' a p1 p2 m := by
  subst e1 e2; exact h.sub hk

/-- The bytes kept: a window onto itself. -/
theorem Win.self {d d' : DataMem} {a : BitVec 64} {o n : Nat}
    (h : ∀ t < n, d'.get? (a + BitVec.ofNat 64 (o + t)) = d.get? (a + BitVec.ofNat 64 (o + t))) :
    Win d d' a o o n := h

/-- **An internal node's insert in memory.** -/
theorem FNode.At.ins {d d' : DataMem} {X : FNode} (h : X.At d) (hh : 0 < X.h)
    {i : Nat} (hiL : i ≤ X.vals.length) (hL : X.vals.length < 11) {e : Nat × Nat × Nat × Nat}
    {c : BitVec 64}
    (hlen : WordAt d' (off X.a 362) 2 (X.vals.length + 1)) (hpar : UsizeAt d' X.a X.p.toNat)
    (hpi : X.p ≠ 0 → WordAt d' (off X.a 360) 2 X.pi)
    (hklo : ∀ j < i, Win d d' X.a (8 + 8 * j) (8 + 8 * j) 8)
    (hvlo : ∀ j < i, Win d d' X.a (96 + 24 * j) (96 + 24 * j) 24)
    (hkhi : ∀ j, i ≤ j → j < X.vals.length → Win d d' X.a (8 + 8 * j) (8 + 8 * (j + 1)) 8)
    (hvhi : ∀ j, i ≤ j → j < X.vals.length → Win d d' X.a (96 + 24 * j) (96 + 24 * (j + 1)) 24)
    (helo : ∀ j ≤ i, Win d d' X.a (368 + 8 * j) (368 + 8 * j) 8)
    (hehi : ∀ j, i + 1 ≤ j → j ≤ X.vals.length → Win d d' X.a (368 + 8 * j) (368 + 8 * (j + 1)) 8)
    (hk : UsizeAt d' (off X.a (8 + 8 * i)) e.1) (hc : UsizeAt d' (off X.a (96 + 24 * i)) e.2.1)
    (hp : UsizeAt d' (off X.a (104 + 24 * i)) e.2.2.1)
    (hl : UsizeAt d' (off X.a (112 + 24 * i)) e.2.2.2) (hle : e.2.2.2 ≤ e.2.1) (hcap : e.2.1 < 2 ^ 63)
    (he : UsizeAt d' (off X.a (368 + 8 * (i + 1))) c.toNat) :
    (X.ins i e c).At d' := by
  obtain ⟨-, -, -, -, hvals, -, hint⟩ := h
  obtain ⟨hel, hed⟩ := hint hh
  have hlen' : (X.vals.insertIdx i e).length = X.vals.length + 1 :=
    List.length_insertIdx_of_le_length hiL _
  have helen' : (X.edges.insertIdx (i + 1) c).length = X.edges.length + 1 :=
    List.length_insertIdx_of_le_length (by omega) _
  refine ⟨by show (X.vals.insertIdx i e).length ≤ 11; omega, by show WordAt d' _ 2 (X.vals.insertIdx i e).length; rw [hlen']; exact hlen,
    hpar, hpi, fun j hj => ?_, fun h0 => absurd (show X.h = 0 from h0) (by omega), fun _ => ⟨?_, fun j hj => ?_⟩⟩
  · change j < (X.vals.insertIdx i e).length at hj
    rw [hlen'] at hj
    simp only [FNode.ins]
    rcases Nat.lt_trichotomy j i with hji | rfl | hji
    · rw [List.getElem_insertIdx_of_lt hji]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j (by omega)
      exact ⟨usize_move a1 (hklo j hji),
        usize_move a2 ((hvlo j hji).at 0 8 (96 + 24 * j) (96 + 24 * j) (by omega) (by omega) (by omega)),
        usize_move a3 ((hvlo j hji).at 8 8 (104 + 24 * j) (104 + 24 * j) (by omega) (by omega) (by omega)),
        usize_move a4 ((hvlo j hji).at 16 8 (112 + 24 * j) (112 + 24 * j) (by omega) (by omega) (by omega)),
        a5, a6⟩
    · rw [List.getElem_insertIdx_self]
      exact ⟨hk, hc, hp, hl, hle, hcap⟩
    · rw [List.getElem_insertIdx_of_gt hji]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals (j - 1) (by omega)
      have e1 : j - 1 + 1 = j := by omega
      have hk' := hkhi (j - 1) (by omega) (by omega)
      have hv' := hvhi (j - 1) (by omega) (by omega)
      rw [e1] at hk' hv'
      exact ⟨usize_move a1 hk',
        usize_move a2 (hv'.at 0 8 (96 + 24 * (j - 1)) (96 + 24 * j) (by omega) (by omega) (by omega)),
        usize_move a3 (hv'.at 8 8 (104 + 24 * (j - 1)) (104 + 24 * j) (by omega) (by omega) (by omega)),
        usize_move a4 (hv'.at 16 8 (112 + 24 * (j - 1)) (112 + 24 * j) (by omega) (by omega) (by omega)),
        a5, a6⟩
  · show (X.edges.insertIdx (i + 1) c).length = (X.vals.insertIdx i e).length + 1
    rw [helen', hlen', hel]
  · change j < (X.edges.insertIdx (i + 1) c).length at hj
    rw [helen', hel] at hj
    simp only [FNode.ins]
    rcases Nat.lt_trichotomy j (i + 1) with hji | rfl | hji
    · rw [List.getElem_insertIdx_of_lt hji]
      exact usize_move (hed j (by omega)) (helo j (by omega))
    · rw [List.getElem_insertIdx_self]
      exact he
    · rw [List.getElem_insertIdx_of_gt hji]
      have hm := hehi (j - 1) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at hm
      exact usize_move (hed (j - 1) (by omega)) hm

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
