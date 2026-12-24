module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitCuts

/-!
# A full leaf's split: the nodes' memory

The leaf `n` (eleven entries) splits around its entry `m`: the left half `n.lHalf m` (the leaf, its
first `m` entries), the right half `n.rHalf m b` (a new node at `b`, the entries past `m`). The key
goes into one of them at `i` (`FNode.insV`), after a `memmove` of its keys and values from `i` on
(`FNode.AtIns`, `Iface.lean`).

- `usize_copy`: a `usize` in bytes copied from it (`memcpy`'s and `memmove`'s postcondition).
- `FNode.At.lHalf`: the leaf with its length `m` written.
- `FNode.At.mkLeaf`: a leaf's memory from its words.
- `FNode.At.shiftKeys`, `FNode.AtIns.shiftVals`: the keys', the values' `memmove`.
- `FNode.AtIns.insV`: the key's entry and the length written.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins (shf)

set_option Elab.async false

@[expose] public section

/-! ## The halves -/

/-- The left half: the leaf's first `m` entries. -/
def FNode.lHalf (n : FNode) (m : Nat) : FNode := { n with vals := n.vals.take m }

/-- The right half, a new leaf at `b` (no parent yet): the entries past `m`. -/
def FNode.rHalf (n : FNode) (m : Nat) (b : BitVec 64) : FNode :=
  ⟨b, 0, 0, 0, n.vals.drop (m + 1), []⟩

/-- The node with `v` inserted at `i`. -/
def FNode.insV (n : FNode) (i : Nat) (v : Nat × Nat × Nat × Nat) : FNode :=
  { n with vals := n.vals.insertIdx i v }

/-! ## Bytes -/

theorem wordBytes_len (v : Nat) : (LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

/-- **A copied `usize`**: bytes copied from `s` to `t` hold the `usize` at `o` in them. -/
theorem usize_copy {d d' : DataMem} {s t : BitVec 64} {N o v : Nat}
    (hb : BytesAt d' t (NativeRustcX64.bytesOf d s N)) (ho : o + 8 ≤ N)
    (h : UsizeAt d (off s o) v) : UsizeAt d' (off t o) v := by
  refine ⟨h.1, fun u hu => ?_⟩
  have hu8 : u < 8 := by rw [wordBytes_len] at hu; exact hu
  have h2 := h.2 u hu
  have h1 := hb (o + u) (by simp [NativeRustcX64.bytesOf]; omega)
  simp only [off, Repr.addr_add] at h2 ⊢
  rw [h1]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h2]
  rfl

/-- A `usize` at `off a o`, its bytes agreeing on `[o, o + 8)`. -/
theorem usize_agree {d d' : DataMem} {a : BitVec 64} {o v : Nat} (hu : UsizeAt d (off a o) v)
    (h : ∀ t, o ≤ t → t < o + 8 → d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    UsizeAt d' (off a o) v :=
  usize_win hu h

/-! ## A leaf's memory -/

theorem shf_ge {i j : Nat} (h : i ≤ j) : shf true i j = j + 1 := by
  simp [shf, h]

theorem shf_lt {i j : Nat} (h : j < i) : shf true i j = j := by
  simp [shf, Nat.not_le.mpr h]

theorem shf_false (i j : Nat) : shf false i j = j := by
  simp [shf]

/-- `parent`, its bytes agreeing. -/
theorem usize_base {d d' : DataMem} {a : BitVec 64} {v : Nat} (hu : UsizeAt d a v)
    (h : ∀ t, t < 8 → d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    UsizeAt d' a v := by
  have := usize_win (o := 0) (d' := d') (by simpa [off] using hu) (fun t _ h2 => h t (by omega))
  simpa [off] using this

/-- **A leaf's memory from its words**: at most eleven entries, its length, `parent` `0`. -/
theorem FNode.At.mkLeaf {d : DataMem} {b : BitVec 64} {pi : Nat}
    {l : List (Nat × Nat × Nat × Nat)} (hlen : l.length ≤ 11)
    (hl : WordAt d (off b 362) 2 l.length) (hp : UsizeAt d b 0)
    (hv : FNode.ValsAt d b l) : (⟨b, 0, 0, pi, l, []⟩ : FNode).At d :=
  ⟨hlen, hl, by simpa using hp, fun h => absurd rfl h, hv, fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl 0)⟩

/-- **The left half**: the leaf, its length `m` written, its other bytes unchanged. -/
theorem FNode.At.lHalf {d d' : DataMem} {n : FNode} (h : n.At d) (h0 : n.h = 0) {m : Nat}
    (hm : m ≤ n.vals.length)
    (ha : ∀ t < 368, (t < 362 ∨ 364 ≤ t) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t))
    (hl : WordAt d' (off n.a 362) 2 m) : (n.lHalf m).At d' := by
  obtain ⟨h11, -, hpar, hpi, hvals, he, -⟩ := h
  have hl' : (n.vals.take m).length = m := by simp [hm]
  refine ⟨by simp only [FNode.lHalf, List.length_take]; omega, by simpa [FNode.lHalf, hl'] using hl,
    usize_base hpar fun t h1 => ha t (by omega) (by omega),
    fun hp0 => word_win (hpi hp0) fun t h1 h2 => ha t (by omega) (by omega),
    fun j hj => ?_, fun _ => he h0, fun hh => by simp [FNode.lHalf, h0] at hh⟩
  · simp only [FNode.lHalf, List.length_take] at hj
    have hj' : j < n.vals.length := by omega
    have hj11 : j < 11 := by omega
    simp only [FNode.lHalf, List.getElem_take]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j hj'
    exact ⟨usize_win a1 fun t h1 h2 => ha t (by omega) (by omega),
      usize_win a2 fun t h1 h2 => ha t (by omega) (by omega),
      usize_win a3 fun t h1 h2 => ha t (by omega) (by omega),
      usize_win a4 fun t h1 h2 => ha t (by omega) (by omega), a5, a6⟩

/-- `FNode.AtIns` with no entry moved: `FNode.At`, the key's index past the entries. -/
theorem FNode.At.atIns {d : DataMem} {n : FNode} (h : n.At d) (h0 : n.h = 0)
    (h11 : n.vals.length < 11) {i : Nat} (hi : n.vals.length ≤ i) : n.AtIns d i true true := by
  obtain ⟨-, hlen, hpar, hpi, hvals, he, -⟩ := h
  refine ⟨h11, hlen, hpar, hpi, fun j hj => ?_, h0, he h0⟩
  have hs : shf true i j = j := shf_lt (by omega)
  rw [hs]
  exact hvals j hj

/-- **The keys' `memmove`**: the leaf's keys from `i` on, one slot up; its other bytes unchanged. -/
theorem FNode.At.shiftKeys {d d' : DataMem} {n : FNode} (h : n.At d) (h0 : n.h = 0)
    (h11 : n.vals.length < 11) {i : Nat} (hi : i < n.vals.length)
    (hb : BytesAt d' (off n.a (8 + 8 * (i + 1)))
      (NativeRustcX64.bytesOf d (off n.a (8 + 8 * i)) (8 * (n.vals.length - i))))
    (ha : ∀ t < 368, (t < 8 + 8 * (i + 1) ∨ 8 + 8 * (n.vals.length + 1) ≤ t) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t)) :
    n.AtIns d' i true false := by
  obtain ⟨-, hlen, hpar, hpi, hvals, he, -⟩ := h
  refine ⟨h11, word_win hlen fun t h1 h2 => ha t (by omega) (by omega),
    usize_base hpar fun t h1 => ha t (by omega) (by omega),
    fun hp0 => word_win (hpi hp0) fun t h1 h2 => ha t (by omega) (by omega), fun j hj => ?_, h0,
    he h0⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j hj
  have hv : ∀ o, 96 ≤ o → o + 8 ≤ 368 → ∀ v, UsizeAt d (off n.a o) v → UsizeAt d' (off n.a o) v :=
    fun o h1 h2 v hu => usize_win hu fun t h3 h4 => ha t (by omega) (by omega)
  have hj11 : j < 11 := by omega
  simp only [shf_false]
  refine ⟨?_, hv _ (by omega) (by omega) _ a2, hv _ (by omega) (by omega) _ a3,
    hv _ (by omega) (by omega) _ a4, a5, a6⟩
  by_cases hij : i ≤ j
  · have hs : shf true i j = j + 1 := shf_ge hij
    rw [hs]
    have := usize_copy hb (o := 8 * (j - i)) (by omega)
      (by simpa only [off, Repr.addr_add, show 8 + 8 * i + 8 * (j - i) = 8 + 8 * j by omega] using a1)
    simpa only [off, Repr.addr_add, show 8 + 8 * (i + 1) + 8 * (j - i) = 8 + 8 * (j + 1) by omega]
      using this
  · have hs : shf true i j = j := shf_lt (by omega)
    rw [hs]
    exact usize_win a1 fun t h1 h2 => ha t (by omega) (by omega)

/-- **The values' `memmove`**: the leaf's values from `i` on, one slot up. -/
theorem FNode.AtIns.shiftVals {d d' : DataMem} {n : FNode} {i : Nat}
    (h : n.AtIns d i true false) (hi : i < n.vals.length)
    (hb : BytesAt d' (off n.a (96 + 24 * (i + 1)))
      (NativeRustcX64.bytesOf d (off n.a (96 + 24 * i)) (24 * (n.vals.length - i))))
    (ha : ∀ t < 368, (t < 96 + 24 * (i + 1) ∨ 96 + 24 * (n.vals.length + 1) ≤ t) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t)) :
    n.AtIns d' i true true := by
  obtain ⟨h11, hlen, hpar, hpi, hvals, h0, he⟩ := h
  refine ⟨h11, word_win hlen fun t h1 h2 => ha t (by omega) (by omega),
    usize_base hpar fun t h1 => ha t (by omega) (by omega),
    fun hp0 => word_win (hpi hp0) fun t h1 h2 => ha t (by omega) (by omega), fun j hj => ?_, h0, he⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j hj
  have hj11 : j < 11 := by omega
  have hk : shf true i j ≤ 11 := by
    by_cases hij : i ≤ j
    · rw [shf_ge hij]; omega
    · rw [shf_lt (by omega)]; omega
  refine ⟨usize_win a1 fun t h1 h2 => ha t (by omega) (by omega), ?_, ?_, ?_, a5, a6⟩ <;>
  · by_cases hij : i ≤ j
    · have hs : shf true i j = j + 1 := shf_ge hij
      have hs' : shf false i j = j := shf_false i j
      rw [hs]
      rw [hs'] at a2 a3 a4
      first
        | (have := usize_copy hb (o := 24 * (j - i)) (by omega)
            (by simpa only [off, Repr.addr_add, show 96 + 24 * i + 24 * (j - i) = 96 + 24 * j by omega]
              using a2)
           simpa only [off, Repr.addr_add, show 96 + 24 * (i + 1) + 24 * (j - i) = 96 + 24 * (j + 1) by omega]
             using this)
        | (have := usize_copy hb (o := 24 * (j - i) + 8) (by omega)
            (by simpa only [off, Repr.addr_add, show 96 + 24 * i + (24 * (j - i) + 8) = 104 + 24 * j by omega]
              using a3)
           simpa only [off, Repr.addr_add, show 96 + 24 * (i + 1) + (24 * (j - i) + 8) = 104 + 24 * (j + 1) by omega]
             using this)
        | (have := usize_copy hb (o := 24 * (j - i) + 16) (by omega)
            (by simpa only [off, Repr.addr_add, show 96 + 24 * i + (24 * (j - i) + 16) = 112 + 24 * j by omega]
              using a4)
           simpa only [off, Repr.addr_add, show 96 + 24 * (i + 1) + (24 * (j - i) + 16) = 112 + 24 * (j + 1) by omega]
             using this)
    · have hs : shf true i j = j := shf_lt (by omega)
      have hs' : shf false i j = j := shf_false i j
      rw [hs]
      rw [hs'] at a2 a3 a4
      first
        | exact usize_win a2 fun t h1 h2 => ha t (by omega) (by omega)
        | exact usize_win a3 fun t h1 h2 => ha t (by omega) (by omega)
        | exact usize_win a4 fun t h1 h2 => ha t (by omega) (by omega)

/-- **The key's entry written**: the leaf mid-insert at `i`, its key, its `Vec` and its length
written, its other bytes unchanged. -/
theorem FNode.AtIns.insV {d d' : DataMem} {n : FNode} {i : Nat} (h : n.AtIns d i true true)
    (hi : i ≤ n.vals.length) {v : Nat × Nat × Nat × Nat}
    (ha : ∀ t < 368, (t < 8 + 8 * i ∨ 16 + 8 * i ≤ t) → (t < 96 + 24 * i ∨ 120 + 24 * i ≤ t) →
      (t < 362 ∨ 364 ≤ t) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t))
    (hk : UsizeAt d' (off n.a (8 + 8 * i)) v.1) (hc : UsizeAt d' (off n.a (96 + 24 * i)) v.2.1)
    (hp : UsizeAt d' (off n.a (104 + 24 * i)) v.2.2.1)
    (hn : UsizeAt d' (off n.a (112 + 24 * i)) v.2.2.2) (hle : v.2.2.2 ≤ v.2.1)
    (hcap : v.2.1 < 2 ^ 63) (hl : WordAt d' (off n.a 362) 2 (n.vals.length + 1)) :
    (n.insV i v).At d' := by
  obtain ⟨h11, -, hpar, hpi, hvals, h0, he⟩ := h
  have hL : (n.vals.insertIdx i v).length = n.vals.length + 1 := List.length_insertIdx_of_le_length hi v
  refine ⟨by simp only [FNode.insV, hL]; omega, by simpa only [FNode.insV, hL] using hl,
    usize_base hpar fun t h1 => ha t (by omega) (by omega) (by omega) (by omega),
    fun hp0 => word_win (hpi hp0) fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
    fun j hj => ?_, fun _ => by simpa [FNode.insV] using he, fun hh => by simp [FNode.insV, h0] at hh⟩
  simp only [FNode.insV, hL] at hj ⊢
  rw [List.getElem_insertIdx]
  split
  · rename_i hji
    have hs : shf true i j = j := shf_lt (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j (by omega)
    rw [hs] at a1 a2 a3 a4
    exact ⟨usize_win a1 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
      usize_win a2 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
      usize_win a3 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
      usize_win a4 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega), a5, a6⟩
  · split
    · rename_i _ hji
      subst hji
      exact ⟨hk, hc, hp, hn, hle, hcap⟩
    · rename_i h1 h2
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals (j - 1) (by omega)
      have hs : shf true i (j - 1) = j := by rw [shf_ge (by omega)]; omega
      rw [hs] at a1 a2 a3 a4
      exact ⟨usize_win a1 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
        usize_win a2 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
        usize_win a3 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega),
        usize_win a4 fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega), a5, a6⟩

/-! ## The halves' blocks and entries -/

theorem vblocks_append (a b : List (Nat × Nat × Nat × Nat)) :
    FNode.vblocks (a ++ b) = FNode.vblocks a ++ FNode.vblocks b := by
  simp [FNode.vblocks]

/-- An entry of no buffer inserted: the same entries' blocks. -/
theorem vblocks_insertIdx {v : Nat × Nat × Nat × Nat} (hv : v.2.1 = 0) :
    ∀ (l : List (Nat × Nat × Nat × Nat)) (i : Nat), FNode.vblocks (l.insertIdx i v) = FNode.vblocks l
  | l, 0 => by simp [FNode.vblocks, vecBlock, hv]
  | [], _ + 1 => rfl
  | x :: l, i + 1 => by
    rw [List.insertIdx_succ_cons]
    simp only [FNode.vblocks, List.flatMap_cons] at vblocks_insertIdx ⊢
    rw [vblocks_insertIdx hv l i]

/-- **The halves' blocks**: the leaf's, the new node's, but the middle entry's buffer. -/
theorem halves_blocks (n : FNode) (h0 : n.h = 0) {m : Nat} (hm : m < n.vals.length)
    (b : BitVec 64) :
    ((n.lHalf m).blocks ++ (n.rHalf m b).blocks ++ vecBlock 2 n.vals[m].2.1 n.vals[m].2.2.1).Perm
      (n.blocks ++ [(b, 368)]) := by
  have hsplit : FNode.vblocks n.vals = FNode.vblocks (n.vals.take m) ++
      vecBlock 2 n.vals[m].2.1 n.vals[m].2.2.1 ++ FNode.vblocks (n.vals.drop (m + 1)) :=
    vblocks_split n.vals m hm
  simp only [FNode.blocks, FNode.size, FNode.lHalf, FNode.rHalf, h0, ↓reduceIte, hsplit]
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append]
  omega

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
