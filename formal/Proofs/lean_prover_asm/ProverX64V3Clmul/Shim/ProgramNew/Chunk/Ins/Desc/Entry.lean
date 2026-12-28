module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DFacts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DWalk

/-!
# A leaf's new entry

A non-full leaf `n` (`L` entries, height `0`) mid-insert at `i` (`FNode.AtIns`, the entries from
`i` on one slot up) and the walk's writes of the new entry at `i` (the key `g 78`, an empty
`Vec<u16>`) and the length `L + 1`: the leaf with the entry inserted (`atIns_insert`), and the
key's entry `PG` (`entry_step`). The descent's insert at a leaf's end (`i = L`, no entry moved) and
the insert after the `memmove`s (`LM2 i`) both end here.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-! ## The leaf -/

/-- The leaf with entry `x` inserted at `i`. -/
def _root_.ProverX64V3Clmul.Shim.ProgramNew.Chunk.FNode.insLeaf (n : FNode) (i : Nat)
    (x : Nat × Nat × Nat × Nat) : FNode :=
  { n with vals := n.vals.insertIdx i x }

theorem shf_of_lt {b : Bool} {i j : Nat} (h : j < i) : shf b i j = j := by
  unfold shf; cases b <;> simp [show ¬i ≤ j by omega]

theorem shf_of_ge {i j : Nat} (h : i ≤ j) : shf true i j = j + 1 := by
  unfold shf; simp [h]

/-- A leaf's memory is its memory mid-insert at its end: no entry moved. -/
theorem atIns_of_at {d : DataMem} {n : FNode} (h : n.At d) (hh : n.h = 0)
    (hL : n.vals.length < 11) (k v : Bool) : n.AtIns d n.vals.length k v := by
  obtain ⟨-, hlen, hpar, hpi, hvals, h0, -⟩ := h
  refine ⟨hL, hlen, hpar, hpi, fun j hj => ?_, hh, h0 hh⟩
  rw [shf_of_lt hj, shf_of_lt hj]
  exact hvals j hj

/-- A leaf's memory is its memory mid-insert at any `i`, no entry moved yet. -/
theorem atIns_ff {d : DataMem} {n : FNode} (h : n.At d) (hh : n.h = 0) (hL : n.vals.length < 11)
    (i : Nat) : n.AtIns d i false false := by
  obtain ⟨-, hlen, hpar, hpi, hvals, h0, -⟩ := h
  exact ⟨hL, hlen, hpar, hpi, fun j hj => hvals j hj, hh, h0 hh⟩

/-- A `usize` moved: its bytes at `o'` are those that were at `o`. -/
theorem usize_mv {d d' : DataMem} {a : BitVec 64} {o o' v : Nat} (hu : UsizeAt d (off a o) v)
    (h : ∀ t < 8, d'.get? (a + BitVec.ofNat 64 (o' + t)) = d.get? (a + BitVec.ofNat 64 (o + t))) :
    UsizeAt d' (off a o') v :=
  ⟨hu.1, fun j hj => by
    have hl : j < 8 := by
      simp only [ProverAsm.Bus.X64.toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec,
        List.length_map, List.length_range] at hj
      exact hj
    have := hu.2 j hj
    simp only [off] at this ⊢
    rw [Repr.addr_add] at this ⊢
    rw [h j hl]
    exact this⟩

/-- **The keys moved**: mid-insert at `i`, the keys from `i` on one slot up after `memmove`. -/
theorem atIns_keys {d d' : DataMem} {n : FNode} {i : Nat} {v : Bool} (h : n.AtIns d i false v)
    (hi : i ≤ n.vals.length)
    (hdst : ∀ t < 8 * (n.vals.length - i),
      d'.get? (n.a + BitVec.ofNat 64 (16 + 8 * i + t)) = d.get? (n.a + BitVec.ofNat 64 (8 + 8 * i + t)))
    (hkeep : ∀ t < 368, ¬(16 + 8 * i ≤ t ∧ t < 16 + 8 * n.vals.length) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t)) :
    n.AtIns d' i true v := by
  obtain ⟨hL, hlen, hpar, hpi, hv, hh, he⟩ := h
  have win : ∀ {o}, o + 8 ≤ 368 → (o + 8 ≤ 16 + 8 * i ∨ 16 + 8 * n.vals.length ≤ o) → ∀ t, o ≤ t →
      t < o + 8 → d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t) :=
    fun h1 h2 t ht1 ht2 => hkeep t (by omega) (by omega)
  refine ⟨hL, word_win hlen fun t h1 h2 => hkeep t (by omega) (by omega), ?_,
    fun hp0 => word_win (hpi hp0) fun t h1 h2 => hkeep t (by omega) (by omega), fun j hj => ?_, hh,
    he⟩
  · have := usize_win (o := 0) (by simpa [off] using hpar) (win (by omega) (by omega))
    simpa [off] using this
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hv j hj
    have a1 : UsizeAt d (off n.a (8 + 8 * j)) n.vals[j].1 := a1
    have hs : shf v i j ≤ j + 1 := by unfold shf; split <;> omega
    refine ⟨?_, usize_win a2 (win (by omega) (by omega)), usize_win a3 (win (by omega) (by omega)),
      usize_win a4 (win (by omega) (by omega)), a5, a6⟩
    by_cases hij : i ≤ j
    · rw [shf_of_ge hij]
      refine usize_mv a1 fun t ht => ?_
      have := hdst (8 * (j - i) + t) (by omega)
      rw [show 16 + 8 * i + (8 * (j - i) + t) = 8 + 8 * (j + 1) + t by omega,
        show 8 + 8 * i + (8 * (j - i) + t) = 8 + 8 * j + t by omega] at this
      exact this
    · rw [shf_of_lt (by omega)]
      exact usize_win a1 (win (by omega) (by omega))

/-- **The values moved**: mid-insert at `i`, the keys moved, the values from `i` on one slot up
after `memmove`. -/
theorem atIns_vals {d d' : DataMem} {n : FNode} {i : Nat} (h : n.AtIns d i true false)
    (hi : i ≤ n.vals.length)
    (hdst : ∀ t < 24 * (n.vals.length - i), d'.get? (n.a + BitVec.ofNat 64 (120 + 24 * i + t)) =
      d.get? (n.a + BitVec.ofNat 64 (96 + 24 * i + t)))
    (hkeep : ∀ t < 368, ¬(120 + 24 * i ≤ t ∧ t < 120 + 24 * n.vals.length) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t)) :
    n.AtIns d' i true true := by
  obtain ⟨hL, hlen, hpar, hpi, hv, hh, he⟩ := h
  have win : ∀ {o}, o + 8 ≤ 368 → (o + 8 ≤ 120 + 24 * i ∨ 120 + 24 * n.vals.length ≤ o) → ∀ t,
      o ≤ t → t < o + 8 → d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t) :=
    fun h1 h2 t ht1 ht2 => hkeep t (by omega) (by omega)
  refine ⟨hL, word_win hlen fun t h1 h2 => hkeep t (by omega) (by omega), ?_,
    fun hp0 => word_win (hpi hp0) fun t h1 h2 => hkeep t (by omega) (by omega), fun j hj => ?_, hh,
    he⟩
  · have := usize_win (o := 0) (by simpa [off] using hpar) (win (by omega) (by omega))
    simpa [off] using this
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hv j hj
    have a2 : UsizeAt d (off n.a (96 + 24 * j)) n.vals[j].2.1 := a2
    have a3 : UsizeAt d (off n.a (104 + 24 * j)) n.vals[j].2.2.1 := a3
    have a4 : UsizeAt d (off n.a (112 + 24 * j)) n.vals[j].2.2.2 := a4
    have hs : shf true i j ≤ j + 1 := by unfold shf; split <;> omega
    refine ⟨usize_win a1 (win (by omega) (by omega)), ?_, ?_, ?_, a5, a6⟩
    all_goals
      by_cases hij : i ≤ j
      · rw [shf_of_ge hij]
        refine usize_mv (by assumption) fun t ht => ?_
        first
        | (have := hdst (24 * (j - i) + t) (by omega)
           rw [show 120 + 24 * i + (24 * (j - i) + t) = 96 + 24 * (j + 1) + t by omega,
             show 96 + 24 * i + (24 * (j - i) + t) = 96 + 24 * j + t by omega] at this
           exact this)
        | (have := hdst (24 * (j - i) + 8 + t) (by omega)
           rw [show 120 + 24 * i + (24 * (j - i) + 8 + t) = 104 + 24 * (j + 1) + t by omega,
             show 96 + 24 * i + (24 * (j - i) + 8 + t) = 104 + 24 * j + t by omega] at this
           exact this)
        | (have := hdst (24 * (j - i) + 16 + t) (by omega)
           rw [show 120 + 24 * i + (24 * (j - i) + 16 + t) = 112 + 24 * (j + 1) + t by omega,
             show 96 + 24 * i + (24 * (j - i) + 16 + t) = 112 + 24 * j + t by omega] at this
           exact this)
      · rw [shf_of_lt (by omega)]
        exact usize_win (by assumption) (win (by omega) (by omega))

/-- **The leaf with its new entry**: mid-insert at `i`, the bytes but the new entry's and the
length's kept, the new entry `x` at `i` and the length `L + 1` written. -/
theorem atIns_insert {d d' : DataMem} {n : FNode} {i : Nat} (h : n.AtIns d i true true)
    (hi : i ≤ n.vals.length)
    (ha : ∀ t < 368, ¬(8 + 8 * i ≤ t ∧ t < 16 + 8 * i) → ¬(96 + 24 * i ≤ t ∧ t < 120 + 24 * i) →
      ¬(362 ≤ t ∧ t < 364) → d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t))
    {x : Nat × Nat × Nat × Nat} (hk : UsizeAt d' (off n.a (8 + 8 * i)) x.1)
    (hc : UsizeAt d' (off n.a (96 + 24 * i)) x.2.1) (hp : UsizeAt d' (off n.a (104 + 24 * i)) x.2.2.1)
    (hl : UsizeAt d' (off n.a (112 + 24 * i)) x.2.2.2) (hle : x.2.2.2 ≤ x.2.1)
    (hcap : x.2.1 < 2 ^ 63) (hlen : WordAt d' (off n.a 362) 2 (n.vals.length + 1)) :
    (n.insLeaf i x).At d' := by
  obtain ⟨hL, -, hpar, hpi, hv, hh, he⟩ := h
  have hlen' : (n.vals.insertIdx i x).length = n.vals.length + 1 :=
    List.length_insertIdx_of_le_length hi x
  have win : ∀ {o}, o + 8 ≤ 368 → (o + 8 ≤ 8 + 8 * i ∨ 16 + 8 * i ≤ o) →
      (o + 8 ≤ 96 + 24 * i ∨ 120 + 24 * i ≤ o) → (o + 8 ≤ 362) → ∀ t, o ≤ t → t < o + 8 →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t) :=
    fun h1 h2 h3 h4 t ht1 ht2 => ha t (by omega) (by omega) (by omega) (by omega)
  refine ⟨by simp only [FNode.insLeaf, hlen']; omega,
    by simp only [FNode.insLeaf, hlen']; exact hlen, ?_, fun hp0 => ?_, fun j hj => ?_, fun _ => he,
    fun h0 => absurd hh (by simp only [FNode.insLeaf] at h0; omega)⟩
  · have := usize_win (o := 0) (by simpa [off] using hpar) (win (by omega) (by omega) (by omega)
      (by omega))
    simpa [off, FNode.insLeaf] using this
  · exact word_win (hpi hp0) fun t h1 h2 => ha t (by omega) (by omega) (by omega) (by omega)
  · simp only [FNode.insLeaf] at hj ⊢
    rw [hlen'] at hj
    rw [List.getElem_insertIdx]
    split
    · rename_i hji
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hv j (by omega)
      rw [shf_of_lt hji] at a1 a2 a3 a4
      exact ⟨usize_win a1 (win (by omega) (by omega) (by omega) (by omega)),
        usize_win a2 (win (by omega) (by omega) (by omega) (by omega)),
        usize_win a3 (win (by omega) (by omega) (by omega) (by omega)),
        usize_win a4 (win (by omega) (by omega) (by omega) (by omega)), a5, a6⟩
    · split
      · rename_i _ hji
        subst hji
        exact ⟨hk, hc, hp, hl, hle, hcap⟩
      · rename_i h1 h2
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hv (j - 1) (by omega)
        rw [shf_of_ge (by omega), show j - 1 + 1 = j by omega] at a1 a2 a3 a4
        exact ⟨usize_win a1 (win (by omega) (by omega) (by omega) (by omega)),
          usize_win a2 (win (by omega) (by omega) (by omega) (by omega)),
          usize_win a3 (win (by omega) (by omega) (by omega) (by omega)),
          usize_win a4 (win (by omega) (by omega) (by omega) (by omega)), a5, a6⟩

theorem ins_sameLinks (n : FNode) (i : Nat) (x : Nat × Nat × Nat × Nat) :
    SameLinks n (n.insLeaf i x) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem flatMap_insertIdx_nil {α β : Type} {f : α → List β} {x : α} (hx : f x = []) :
    ∀ (i : Nat) (l : List α), i ≤ l.length → (l.insertIdx i x).flatMap f = l.flatMap f
  | 0, l, _ => by simp [List.insertIdx_zero, hx]
  | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    rw [List.insertIdx_succ_cons, List.flatMap_cons, List.flatMap_cons,
      flatMap_insertIdx_nil hx i l (by simp only [List.length_cons] at h; omega)]

theorem vblocks_ins (vals : List (Nat × Nat × Nat × Nat)) (i : Nat) (hi : i ≤ vals.length)
    (x : Nat × Nat × Nat × Nat) (hx : x.2.1 = 0) :
    FNode.vblocks (vals.insertIdx i x) = FNode.vblocks vals :=
  flatMap_insertIdx_nil (by simp [vecBlock, hx]) i vals hi

theorem blocks_ins (n : FNode) (i : Nat) (hi : i ≤ n.vals.length) (x : Nat × Nat × Nat × Nat)
    (hx : x.2.1 = 0) : (n.insLeaf i x).blocks = n.blocks := by
  simp only [FNode.blocks, FNode.insLeaf, FNode.size, vblocks_ins n.vals i hi x hx]
  rfl

theorem mem_ins {n : FNode} {i : Nat} (hi : i ≤ n.vals.length) {x y : Nat × Nat × Nat × Nat}
    (hy : y ∈ (n.insLeaf i x).vals) : y = x ∨ y ∈ n.vals := by
  simp only [FNode.insLeaf] at hy
  exact (List.mem_insertIdx hi).mp hy

theorem ins_get {n : FNode} {i : Nat} (hi : i ≤ n.vals.length) (x : Nat × Nat × Nat × Nat) :
    (n.insLeaf i x).vals[i]? = some x := by
  simp [FNode.insLeaf, List.getElem?_insertIdx_self, hi]

/-! ## The new entry's bytes -/

/-- A byte of the range `[lo, hi)` of a node's first `368` bytes (region `11`). -/
theorem inLim_one {env : Env} {b : BitVec 64} {lo hi : Nat}
    (hb : env.regions[11]? = some (b, 368)) (hlt : b.toNat + 368 < 2 ^ 64) (hhi : hi ≤ 368)
    {a : BitVec 64} (h : InLim env [(11, lo, hi)] a) :
    ∃ t, lo ≤ t ∧ t < hi ∧ a = b + BitVec.ofNat 64 t := by
  obtain ⟨q, hq, b', sz, hbq, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  have hbq' : env.regions[11]? = some (b', sz) := hbq
  rw [hb] at hbq'
  obtain ⟨e1, -⟩ := Prod.mk.inj (Option.some.inj hbq')
  have h1' : b.toNat + lo ≤ a.toNat := by rw [e1]; exact h1
  have h2' : a.toNat < b.toNat + hi := by rw [e1]; exact h2
  obtain ⟨t, ht, rfl⟩ := addr_of_range (b := b) (n := 368) (a := a) (by omega) (by omega)
  have := toNat_add_ofNat b t (by omega)
  exact ⟨t, by omega, by omega, rfl⟩

/-- The range `[lo, hi)` of a node's first `368` bytes holds its byte `t` there. -/
theorem inLim_one_of {env : Env} {b : BitVec 64} {lo hi t : Nat}
    (hb : env.regions[11]? = some (b, 368)) (hlt : b.toNat + 368 < 2 ^ 64) (hhi : hi ≤ 368)
    (h1 : lo ≤ t) (h2 : t < hi) : InLim env [(11, lo, hi)] (b + BitVec.ofNat 64 t) := by
  have := toNat_add_ofNat b t (by omega)
  exact ⟨_, List.mem_singleton_self _, b, 368, hb,
    (show b.toNat + lo ≤ (b + BitVec.ofNat 64 t).toNat by omega),
    (show (b + BitVec.ofNat 64 t).toNat < b.toNat + hi by omega)⟩

theorem insWritesS_spec {len : Sym} {i : Nat} {S : SState} (h : insWritesS len i S = true) :
    (∀ t < 8, findWrite 11 (8 + 8 * i + t) S.mem = some (.var 78, t)) ∧
    (∀ t < 8, findWrite 11 (96 + 24 * i + t) S.mem = some (.lit 0, t)) ∧
    (∀ t < 8, findWrite 11 (104 + 24 * i + t) S.mem = some (.lit 2, t)) ∧
    (∀ t < 8, findWrite 11 (112 + 24 * i + t) S.mem = some (.lit 0, t)) ∧
    (∀ t < 2, findWrite 11 (362 + t) S.mem = some (len, t)) := by
  simp only [insWritesS, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  exact ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2.1, fun t ht => (h t ht).2.2.1,
    fun t ht => (h t ht).2.2.2.1,
    fun t ht => (h t (by omega)).2.2.2.2.resolve_left (by omega)⟩

theorem byte_at [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (ho : o < n) {t : Nat} (hw : findWrite r o S.mem = some (v, t)) :
    m.dmem.get? (b + BitVec.ofNat 64 o) = some (byteOf (v.eval env) t) := by
  rw [hm.mem r b n hb o ho]
  unfold memByte
  rw [hw]

/-- The new length's two bytes. -/
theorem wordAt_len [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {b : BitVec 64} (hb : env.regions[11]? = some (b, 368)) {len : Sym}
    (hw : ∀ t < 2, findWrite 11 (362 + t) S.mem = some (len, t)) {v : Nat} (hv : v < 2 ^ 16)
    (hlen : len.eval env = BitVec.ofNat 64 v) : WordAt m.dmem (off b 362) 2 v := by
  refine ProverAsm.Runtime.wordAt_of_digits (by omega) fun t ht => ?_
  simp only [off]
  rw [Repr.addr_add, byte_at hm hb (by omega) (hw t ht), hlen, ProverAsm.Bus.X64.byteOf_ofNat (by omega)]

/-! ## The key's entry -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A leaf's new entry, to the key's entry**: from a cut `A` (region `11` the leaf's first 368
bytes, base ghost `80`), the leaf `n` mid-insert at `i`, a leaf of `A`'s walk that writes the new
entry at `i` and the length `L + 1` reaches `PG`, the map's length one more. -/
theorem entry_step (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hbase : Coll.BaseOk A = true) (hrs : A.rs.take 11 = baseRs)
    (h11 : (A.regions g)[11]? = some (g 80, 368)) {i : Nat}
    (hbaseR : ∀ j < 11,
      (PG.regions (gOf (σI i) (A.envAt r.k g st.data)))[j]? = (A.regions g)[j]?)
    {cj w : Nat} {ns : List FNode} {n : FNode} (hB : PBase rt r cj w ns [] g st.data)
    (hl : Links ns (g 69) (g 70).toNat) (he : entries ns = (g 71).toNat)
    (hat : ∀ m ∈ ns, m.a ≠ n.a → m.At st.data.dmem) (hn : n ∈ ns) (hna : n.a = g 80)
    (hiL : i ≤ n.vals.length) (hL10 : n.vals.length ≤ 10) (hins : n.AtIns st.data.dmem i true true)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt r.k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + PG.i)) (hedge : edgeOk2 (σI i) A PG 11 Sy (limI i) = true)
    (hww : writesWithin Sy (limI i) = true) {len : Sym} (hwr : insWritesS len i Sy = true)
    (hlenv : len.eval (A.envAt r.k g st.data) = BitVec.ofNat 64 (n.vals.length + 1))
    (hcov : (A.dirty ++ [(0, 0, fsz)]).all (covered (σI i) [] A PG) = true) :
    r.In S PG (PPG rt r cj w) st' := by
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  obtain ⟨hb, hcj, h67, h72, hlo, hhi, h74, hlen1, hvo⟩ := hB
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  have hxN := node_nb (r := r) (cj := cj) (ex := []) (g := g) (d := st.data) hn
  obtain ⟨-, -, -, -, hlt, -, hown⟩ := nb_block hrt hxN
  have hh0 : n.h = 0 := hins.2.2.2.2.2.1
  have hsz : n.size = 368 := by unfold FNode.size; simp [hh0]
  have hlt' : (g 80).toNat + 368 < 2 ^ 64 := by rw [← hna, ← hsz]; exact hlt
  have hw14 : w - loW cj ≤ 2 ^ 14 := by simp only [hiW, loW] at hhi ⊢; omega
  let env := A.envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 80, 368) := h11
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim env (limI i)) :=
    hm.sameOutside_within hA.wf hww
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hoffN : ∀ t, t < 368 → (n.a + BitVec.ofNat 64 t).toNat = (g 80).toNat + t := fun t ht => by
    rw [hna]; exact toNat_add_ofNat _ _ (by omega)
  -- the walk's bytes: the frame's, the new entry's and the length's
  have hcls : ∀ a, InLim env (limI i) a → InLim env [(0, 0, fsz)] a ∨
      ∃ t, ((8 + 8 * i ≤ t ∧ t < 16 + 8 * i) ∨ (96 + 24 * i ≤ t ∧ t < 120 + 24 * i) ∨
        (362 ≤ t ∧ t < 364)) ∧ a = n.a + BitVec.ofNat 64 t := by
    intro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
    all_goals
      rw [hb11] at hbq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
      simp only at h1 h2
      obtain ⟨t, ht, rfl⟩ := addr_of_range (b := g 80) (n := 368) (a := a) (by omega) (by omega)
      have := toNat_add_ofNat (g 80) t (by omega)
      exact .inr ⟨t, by omega, by rw [hna]⟩
  have hnode : ∀ t < 368, ¬InLim env [(0, 0, fsz)] (n.a + BitVec.ofNat 64 t) := fun t ht h =>
    live_off_stack hr.2 hnf (how _ hxN).2.1 (show t < n.size by omega)
      (Coll.lim0_scratch hr.2 hS hA hc0 h)
  have ha : ∀ t < 368, ¬(8 + 8 * i ≤ t ∧ t < 16 + 8 * i) → ¬(96 + 24 * i ≤ t ∧ t < 120 + 24 * i) →
      ¬(362 ≤ t ∧ t < 364) →
      st'.data.dmem.get? (n.a + BitVec.ofNat 64 t) = st.data.dmem.get? (n.a + BitVec.ofNat 64 t) := by
    intro t ht h1 h2 h3
    refine hso _ fun h => ?_
    rcases hcls _ h with h | ⟨t', ht', he'⟩
    · exact hnode t ht h
    · have hlt'' : t' < 368 := by omega
      have := congrArg BitVec.toNat he'
      rw [hoffN t ht, hoffN t' hlt''] at this
      omega
  -- the new entry
  have hu : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 368 →
      (∀ t < 8, findWrite 11 (o + t) Sy.mem = some (v, t)) →
      UsizeAt st'.data.dmem (off n.a o) (v.eval env).toNat := fun ho hw => by
    rw [hna]
    exact ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hb11 ho hw)
  obtain ⟨wk, wc, wp, wl, wn⟩ := insWritesS_spec hwr
  set x : Nat × Nat × Nat × Nat := ((g 78).toNat, 0, 2, 0) with hx
  have hk' : UsizeAt st'.data.dmem (off n.a (8 + 8 * i)) x.1 := hu (by omega) wk
  have hc' : UsizeAt st'.data.dmem (off n.a (96 + 24 * i)) x.2.1 := by
    have := hu (by omega) wc
    rwa [show ((Sym.lit 0).eval env).toNat = 0 from toNat_small (by omega)] at this
  have hp' : UsizeAt st'.data.dmem (off n.a (104 + 24 * i)) x.2.2.1 := by
    have := hu (by omega) wp
    rwa [show ((Sym.lit 2).eval env).toNat = 2 from toNat_small (by omega)] at this
  have hl' : UsizeAt st'.data.dmem (off n.a (112 + 24 * i)) x.2.2.2 := by
    have := hu (by omega) wl
    rwa [show ((Sym.lit 0).eval env).toNat = 0 from toNat_small (by omega)] at this
  have hlenW : WordAt st'.data.dmem (off n.a 362) 2 (n.vals.length + 1) := by
    rw [hna]
    exact wordAt_len hm hb11 wn (by omega) hlenv
  set n' := n.insLeaf i x with hn'
  have hn'At : n'.At st'.data.dmem :=
    atIns_insert hins hiL ha hk' hc' hp' hl' (Nat.le_refl _) (Nat.two_pow_pos 63) hlenW
  have hn'len : n'.vals.length = n.vals.length + 1 := List.length_insertIdx_of_le_length hiL x
  -- the function's blocks
  have hR : ∀ a, InLim env (limI i) a →
      scratchRet r.m0 S a ∨ InRegions [((n.a, n.size) : HeapBlock)] a := by
    intro a h
    rcases hcls a h with h | ⟨t, ht, rfl⟩
    · exact .inl (Coll.lim0_scratch hr.2 hS hA hc0 h)
    · exact .inr ⟨_, List.mem_singleton_self _, ProverAsm.Bus.X64.BTree.inRange_off
        (show t < n.size by omega) (by omega)⟩
  have hW : ∀ y ∈ [((n.a, n.size) : HeapBlock)], y ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ []) :=
    fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact hxN
  have hrt' := Coll.RtIn.write hr.2 hrt hso hk hm.df fun a h =>
    (hR a h).imp id fun ⟨y, hy, hin⟩ => ⟨y, hW y hy, hin⟩
  have hblk : n'.blocks = n.blocks := blocks_ins n i hiL x rfl
  have hflat : flatBlocks (setN ns n') = flatBlocks ns ++ [] := by
    rw [flatBlocks_setN_eq (n' := n') hl.nodup hn rfl hblk, List.append_nil]
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st'.data.dmem := by
    intro y hy t ht
    refine agree_other hr.2 hrt hW hso hR (b := y) (List.mem_append_left _ hy) (fun hyW => ?_) y
      (List.mem_singleton_self _) t ht
    rw [List.mem_singleton] at hyW
    exact (List.nodup_append.mp hnd).2.2 y hy _ (List.mem_append_left _ (node_mem_flat hn)) hyW
  have hbk' : BlkG rt r cj (flatBlocks (setN ns n')) g st'.data := by
    refine blkG_of hb hagB ?_
    rw [hflat]
    exact hrt'
  -- the map
  have hmap' : Links (setN ns n') (g 69) (g 70).toNat ∧ (∀ m ∈ setN ns n', m.At st'.data.dmem) ∧
      entries (setN ns n') = (g 71).toNat + 1 := by
    refine ⟨links_setN hl hn (ins_sameLinks n i x), fun m hm => ?_, ?_⟩
    · rcases mem_setN hm with rfl | ⟨hm, hma⟩
      · exact hn'At
      · refine (hat m hm hma).congr ?_
        refine agree_other hr.2 hrt hW hso hR (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ (node_mem_flat hm)))) fun hmW => ?_
        rw [List.mem_singleton] at hmW
        exact hma (congrArg Prod.fst hmW)
    · have := entries_setN hl.nodup hn (n' := n') rfl
      omega
  have hvo' : ∀ L', w - 1 - loW cj ≤ L' → VecsOk (setN ns n') L' := by
    intro L' hL' m hm v hv
    rcases mem_setN hm with rfl | ⟨hm, -⟩
    · rcases mem_ins hiL hv with rfl | hv
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · exact (hvo n hn v hv).imp (fun h => h.trans hL') id
    · exact (hvo m hm v hv).imp (fun h => h.trans hL') id
  -- the ghosts at `PG`
  let g' := gOf (σI i) env
  have e80 : g' 80 = g 80 := by
    have := eval_ptr (env := env) hb11 0
    rw [BitVec.add_zero] at this
    exact this
  have e85 : g' 85 = g 80 + BitVec.ofNat 64 (96 + 24 * i) := eval_ptr hb11 (96 + 24 * i)
  have e79 : g' 79 = BitVec.ofNat 64 i := rfl
  have h79 : (g' 79).toNat = i := (congrArg BitVec.toNat e79).trans (toNat_small (by omega))
  have e71 : (g' 71).toNat = (g 71).toNat + 1 := by
    show (BinOp.apply .add .W64 (g 71) (BitVec.ofNat 64 1)).toNat = _
    rw [Chunk.add64]
    exact toNat_add_ofNat (g 71) 1 (by omega)
  have hgk : ∀ j ∈ blkGhosts ++ [67, 69, 70, 72, 74], g' j = g j := by
    intro j hj
    simp only [blkGhosts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> rfl
  have hP : PPG rt r cj w g' st'.data := by
    refine ⟨setN ns n', n', x, ⟨blkG_ghosts (fun j hj => hgk j (List.mem_append_left _ hj)) hbk',
      hcj, (by rw [hgk 67 (by decide)]; exact h67),
      (by rw [hgk 72 (by decide), hgk 31 (by decide)]; exact h72), hlo.le, hhi,
      (by rw [hgk 74 (by decide), hgk 31 (by decide)]; exact h74), ?_,
      (by rw [e71]; omega), hvo' _ (by omega)⟩, hlo, hvo' _ le_rfl, setN_mem hn rfl,
      hna.trans e80.symm, (congrArg (fun k => n'.vals[k]?) h79).trans (ins_get hiL x),
      e85.trans (congrArg₂ (· + ·) e80.symm
        (congrArg (fun k => BitVec.ofNat 64 (96 + 24 * k)) h79.symm))⟩
    rw [hgk 69 (by decide), hgk 70 (by decide), e71]
    exact .inr hmap'
  refine ⟨g', hA.next (B := PG) hm hpc (σ := σI i) (p := 11) (lim := limI i) hedge ?_
    (fun q hq => ?_) nofun (fun a h => ?_) hP⟩
  · refine Coll.fresh_blk hr.2 hS hA hbase (B := PG) rfl (by decide) hbaseR hrt hxN (o := 96 + 24 * i)
      (n := 24) (by simp only; omega) (by decide) ?_ hk
    show some (g' 85, 24) = _
    rw [e85, hna]
  · change q ∈ [(entS, 11, (-96 : Int))] at hq
    rw [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 79)
      (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
    rw [Env.base_eq (env := PG.envAt r.k g' st'.data) (b := g' 85) (n := 24) rfl, e85, e80, e79]
    exact ent_alias (g 80) i
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inl h)))
      · rcases hcls a h with h | ⟨t, ht, rfl⟩
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inr h)))
        · exact .inr (hown t (show t < n.size by omega))
    · exact .inr h

end

end

#guard_axioms entry_step

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
