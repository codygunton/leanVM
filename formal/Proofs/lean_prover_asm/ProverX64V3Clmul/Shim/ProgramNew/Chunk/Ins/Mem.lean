module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Nodes
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Inv

/-!
# The map's memory across a change of one node

- `FNode.At.setEntry`: a node's entry `i` replaced, memory agreeing on the node's bytes outside the
  entry's `Vec` (`96 + 24 i` to `120 + 24 i`), which holds the new capacity, buffer and length.
- `MapAt.setN`: the map with one node replaced, keeping its links, the other nodes' bytes agreeing.
- `agree_other`: memory changed only on the call's stack and in some of the function's blocks
  agrees on its other blocks.
- `blkG_of`: `BlkG` in memory that agrees on the stacked buffer and `bytecode.blocks`', its extra
  blocks changed.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## A node's bytes -/

section
variable {d d' : DataMem} {a : BitVec 64}

/-- A `usize` at `off a o` whose bytes agree. -/
theorem usize_win {o v : Nat} (hu : UsizeAt d (off a o) v)
    (h : ∀ t, o ≤ t → t < o + 8 → d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    UsizeAt d' (off a o) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
    simp only [off]; rw [Repr.addr_add]; exact h (o + i) (by omega) (by omega)

/-- The word a load reads from a `usize`. -/
theorem load_usize [Kraken.Labels] {env : Env} {r o : Nat} {b : BitVec 64} {n v : Nat}
    (hb : env.regions[r]? = some (b, n)) (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 o) v) :
    env.load r o 8 = BitVec.ofNat 64 v := by
  have hbase : env.base r = b := Env.base_eq hb
  have hby := ProverAsm.Bus.X64.bytes_of_usizeAt h
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o)
      ((List.range 8).map (byteOf (BitVec.ofNat 64 v))) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbase, hby i hi, List.getElem_map, List.getElem_range]
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf (BitVec.ofNat 64 v) 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-- A word of `n` bytes at `off a o` whose bytes agree. -/
theorem word_win {o n v : Nat} (hw : WordAt d (off a o) n v)
    (h : ∀ t, o ≤ t → t < o + n → d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    WordAt d' (off a o) n v :=
  ⟨fun i hi => by
    have := hw.1 i hi
    simp only [off] at this ⊢; rw [Repr.addr_add] at this ⊢; rwa [h _ (by omega) (by omega)],
    (ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq fun i hi => by
      simp only [off]; rw [Repr.addr_add]; exact h _ (by omega) (by omega)).trans hw.2⟩

end

/-- **A node's entry `i` replaced**: memory agrees on the node's bytes outside the entry's `Vec`
(`96 + 24 i` to `120 + 24 i`), which holds the new capacity, buffer and length, the length at most
the capacity, the capacity below `2^63`. -/
theorem FNode.At.setEntry {d d' : DataMem} {n : FNode} (h : n.At d) {i : Nat}
    (hi : i < n.vals.length)
    (ha : ∀ t < n.size, (t < 96 + 24 * i ∨ 120 + 24 * i ≤ t) →
      d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t))
    {cap ptr len : Nat} (hc : UsizeAt d' (off n.a (96 + 24 * i)) cap)
    (hp : UsizeAt d' (off n.a (104 + 24 * i)) ptr) (hl : UsizeAt d' (off n.a (112 + 24 * i)) len)
    (hle : len ≤ cap) (hcap : cap < 2 ^ 63) :
    (n.setVal i (n.vals[i].1, cap, ptr, len)).At d' := by
  have hsz : 368 ≤ n.size := by unfold FNode.size; split <;> omega
  obtain ⟨h11, hlen, hpar, hpi, hvals, h0, hint⟩ := h
  have hi11 : i < 11 := by omega
  have win : ∀ {o}, o + 8 ≤ n.size → (o + 8 ≤ 96 + 24 * i ∨ 120 + 24 * i ≤ o) → ∀ t, o ≤ t →
      t < o + 8 → d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t) :=
    fun ho hw t h1 h2 => ha t (by omega) (by omega)
  refine ⟨by simpa [FNode.setVal] using h11, ?_, ?_, fun hp0 => ?_, fun j hj => ?_, h0, fun hh => ?_⟩
  · simp only [FNode.setVal, List.length_set]
    exact word_win hlen fun t h1 h2 => ha t (by omega) (by omega)
  · have := usize_win (o := 0) (by simpa [off] using hpar) (win (by omega) (by omega))
    simpa [off, FNode.setVal] using this
  · exact word_win (hpi hp0) fun t h1 h2 => ha t (by omega) (by omega)
  · simp only [FNode.setVal, List.length_set] at hj
    simp only [FNode.setVal, List.getElem_set]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j hj
    have hj11 : j < 11 := by omega
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact ⟨usize_win a1 (win (by omega) (by omega)), hc, hp, hl, hle, hcap⟩
    · simp only [hij, ↓reduceIte]
      have hd : 120 + 24 * j ≤ 96 + 24 * i ∨ 120 + 24 * i ≤ 96 + 24 * j := by omega
      exact ⟨usize_win a1 (win (by omega) (by omega)), usize_win a2 (win (by omega) (by omega)),
        usize_win a3 (win (by omega) (by omega)), usize_win a4 (win (by omega) (by omega)), a5, a6⟩
  · have hh' : 0 < n.h := hh
    obtain ⟨hel, hed⟩ := hint hh'
    have hs : n.size = 464 := by unfold FNode.size; simp only [show n.h ≠ 0 by omega, ↓reduceIte]
    refine ⟨by simpa [FNode.setVal] using hel, fun j hj => ?_⟩
    have hj' : j < n.edges.length := hj
    have hj12 : j < 12 := by omega
    exact usize_win (hed j hj') (win (by omega) (by omega))

/-- A node's memory, its links and entries as another's, in memory that agrees on its block. -/
theorem MapAt.setN {d d' : DataMem} {root : BitVec 64} {H len : Nat} {ns : List FNode}
    (hm : MapAt d root H len ns) {n n' : FNode} (hn : n ∈ ns) (hs : SameLinks n n')
    (hn' : n'.At d') (ho : ∀ m ∈ ns, m.a ≠ n.a → AgreeBlks [(m.a, m.size)] d d') {len' : Nat}
    (hlen : len' + n.vals.length = len + n'.vals.length) :
    MapAt d' root H len' (setN ns n') := by
  rcases hm with ⟨-, rfl, -⟩ | ⟨hl, hat, he⟩
  · cases hn
  · refine .inr ⟨links_setN hl hn hs, fun m hm => ?_, ?_⟩
    · rcases mem_setN hm with rfl | ⟨hm, hma⟩
      · exact hn'
      · exact (hat m hm).congr (ho m hm (hs.1 ▸ hma))
    · have := entries_setN hl.nodup hn hs.1
      omega

/-! ## The function's other blocks -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- **The function's other blocks agree** across a change on the call's stack and in the blocks `W`
of the function's. -/
theorem agree_other (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb W : List HeapBlock}
    {d : MachineData} {d' : DataMem} (h : RtIn Tb rt σ0 m0 nb d) (hW : ∀ w ∈ W, w ∈ nb)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d' R)
    (hR : ∀ a, R a → scratchRet m0 S a ∨ InRegions W a) {b : HeapBlock} (hb : b ∈ nb)
    (hbW : b ∉ W) : AgreeBlks [b] d.dmem d' := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, hnf, -⟩ := h
  intro x hx i hi
  rw [List.mem_singleton] at hx
  subst hx
  have hl := (how x hb).2.1
  refine hs _ fun ha => ?_
  rcases hR _ ha with h | ⟨w, hw, hin⟩
  · exact live_off_stack hpre hnf hl hi h
  · have hwl := (how w (hW w hw)).2.1
    have hne : x ≠ w := fun he => hbW (he ▸ hw)
    exact not_inRange_of_apart (hrt.2.1.1.2.2 x hl).2.1 (hrt.2.1.1.2.2 w hwl).2.1
      (ProverAsm.Bus.X64.BTree.apart_of_mem hrt.2.1.1.2.1 hl hwl hne) hi hin

end

/-! ## The blocks loop's ghosts across memory -/

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- **`BlkG` in memory that agrees on the stacked buffer and `bytecode.blocks`'**, the function
holding the extra blocks `ex'` there. -/
theorem blkG_of {cj : Nat} {ex ex' : List HeapBlock} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : BlkG rt r cj ex g d)
    (ha : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) d.dmem d'.dmem)
    (hrt : RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex') d') :
    BlkG rt r cj ex' g d' := by
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, -⟩ := h
  obtain ⟨hs', heq⟩ := Coll.blocks_congr hs (ha.mono fun b hb => by simp [hb])
  refine ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, Coll.words_congr hw fun i hi => ?_, hs',
    by rw [heq]; exact hrt⟩
  rw [Coll.stackedOf_length] at hi
  exact ha _ (List.mem_cons_self) i (by simp only; omega)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
