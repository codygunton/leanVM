module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortCuts
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.PushMem

/-!
# `Program::new`'s sort: the `Vec`'s entries moved in its buffer

The sort's cuts carry `SortG`: the blocks' loop and the function's blocks as at `srt` (the entries
`es` there), the buffer holding the entries `ys` (`ElemsAt`). An entry is its 32 bytes
(`elemAt_move`); a leaf that writes one entry and the frame keeps the others (`elems_set`) and the
rest (`sortG_buf`). At the end the buffer holds a permutation of `es`, and `VecG` holds of it
(`vecG_of_sortG`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- An entry of the `Vec<(K, Vec<u16>)>`: the key, its `Vec<u16>`'s capacity, buffer and length. -/
abbrev Ent := Nat × Nat × Nat × Nat

/-! ## Entries moved -/

/-- A `usize` whose 8 bytes are elsewhere. -/
theorem usize_move {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (he : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' n :=
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simp only [ProverAsm.Bus.X64.toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec,
        List.length_map, List.length_range] at hi
      exact hi
    rw [he i hl]
    exact h.2 i hi⟩

/-- **An entry whose 32 bytes are elsewhere.** -/
theorem elemAt_move {d d' : DataMem} {e e' : BitVec 64} {v : Ent} (h : ElemAt d e v)
    (he : ∀ t < 32, d'.get? (e' + BitVec.ofNat 64 t) = d.get? (e + BitVec.ofNat 64 t)) :
    ElemAt d' e' v := by
  obtain ⟨h0, h8, h16, h24, hle, hlt⟩ := h
  have hs : ∀ o, o + 8 ≤ 32 → ∀ i < 8,
      d'.get? (off e' o + BitVec.ofNat 64 i) = d.get? (off e o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by rw [Repr.addr_add, Repr.addr_add]; exact he _ (by omega)
  exact ⟨usize_move h0 fun i hi => he i (by omega), usize_move h8 (hs 8 (by omega)),
    usize_move h16 (hs 16 (by omega)), usize_move h24 (hs 24 (by omega)), hle, hlt⟩

/-- A byte of entry `i` of the buffer at `B`, as a number. -/
theorem elem_byte {B : BitVec 64} {L i t : Nat} (hnw : NoWrap B (32 * L)) (hi : i < L)
    (ht : t < 32) : (elemAddr B.toNat 32 i + BitVec.ofNat 64 t).toNat = B.toNat + 32 * i + t := by
  unfold NoWrap at hnw
  unfold elemAddr
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Repr.addr_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The entry `i`'s address. -/
theorem elemAddr_eq (B : BitVec 64) (i : Nat) :
    elemAddr B.toNat 32 i = B + BitVec.ofNat 64 (32 * i) := by
  unfold elemAddr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Entry `j` written**, the other entries' bytes kept. -/
theorem elems_set {d d' : DataMem} {B : BitVec 64} {ys : List Ent} {j : Nat} {v : Ent}
    (h : ElemsAt d B.toNat ys)
    (hk : ∀ i < ys.length, i ≠ j → ∀ t < 32,
      d'.get? (elemAddr B.toNat 32 i + BitVec.ofNat 64 t) =
        d.get? (elemAddr B.toNat 32 i + BitVec.ofNat 64 t))
    (hv : ElemAt d' (elemAddr B.toNat 32 j) v) : ElemsAt d' B.toNat (ys.set j v) := by
  intro i hi
  rw [List.length_set] at hi
  by_cases hij : i = j
  · subst hij
    rw [List.getElem_set_self]
    exact hv
  · rw [List.getElem_set_ne (Ne.symm hij)]
    exact elemAt_move (h i hi) (hk i hi hij)

/-- **The entries, their bytes kept.** -/
theorem elems_keep {d d' : DataMem} {B : BitVec 64} {ys : List Ent} (h : ElemsAt d B.toNat ys)
    (hk : ∀ i < ys.length, ∀ t < 32,
      d'.get? (elemAddr B.toNat 32 i + BitVec.ofNat 64 t) =
        d.get? (elemAddr B.toNat 32 i + BitVec.ofNat 64 t)) : ElemsAt d' B.toNat ys :=
  fun i hi => elemAt_move (h i hi) (hk i hi)

/-! ## The blocks' loop across writes in the `Vec`'s buffer -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At the sort's cuts**: the blocks' loop and the blocks as at `srt` (the entries `es`), the
buffer holding the entries `ys`. -/
def SortG (cj : Nat) (es ys : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PhaseG rt r cj (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat) g d ∧
    ElemsAt d.dmem (g 73).toNat ys ∧ ys.length = es.length ∧
    g 77 = BitVec.ofNat 64 es.length ∧ es.length ≤ 2 ^ 14 ∧
    Mapped d.dmem (g 73) (32 * es.length) ∧ NoWrap (g 73) (32 * es.length)

end

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- **`BlkG` in memory that agrees on the stacked words and `bytecode.blocks`**, the runtime
there. -/
theorem blkG_congr2 {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : BlkG rt r cj ex g d)
    (ha : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) d.dmem d'.dmem)
    (hrt : RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex) d') :
    BlkG rt r cj ex g d' := by
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, -⟩ := h
  obtain ⟨hs', heq⟩ := blocks_congr hs (ha.mono fun b hb => List.mem_cons_of_mem _ hb)
  refine ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, words_congr hw fun i hi => ?_, hs', by rw [heq]; exact hrt⟩
  rw [stackedOf_length] at hi
  exact ha _ List.mem_cons_self i (by simp only; omega)

/-- `BlkG` with the blocks besides permuted. -/
theorem blkG_perm {cj : Nat} {ex ex' : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (h : BlkG rt r cj ex g d) (hp : ex.Perm ex') : BlkG rt r cj ex' g d := by
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩ := h
  exact ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs,
    RtIn.perm hrt (List.Perm.cons _ (List.Perm.append_left _ hp))⟩

theorem sortG_of_vecG {cj : Nat} {es : List Ent} {g : Nat → BitVec 64} {d : MachineData}
    (h : VecG rt r cj es g d) : SortG rt r cj es es g d :=
  ⟨h.1, h.2.1, rfl, h.2.2⟩

/-- **`VecG` of the entries the buffer holds**, a permutation of `es`. -/
theorem vecG_of_sortG {cj : Nat} {es ys : List Ent} {g : Nat → BitVec 64} {d : MachineData}
    (h : SortG rt r cj es ys g d) (hp : ys.Perm es) : VecG rt r cj ys g d := by
  obtain ⟨⟨hb, h2⟩, he, -, h77, hL, hm, hnw⟩ := h
  have hl := hp.length_eq
  refine ⟨⟨blkG_perm hb ?_, h2⟩, he, by rw [hl]; exact h77, by rw [hl]; exact hL,
    by rw [hl]; exact hm, by rw [hl]; exact hnw⟩
  rw [hl]
  exact (hp.symm.flatMap_right valBlock).append_right _

/-- **`SortG` reads only `VecG`'s ghosts.** -/
theorem sortG_ghosts {cj : Nat} {es ys : List Ent} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j ∈ vecGhosts, g' j = g j) (h : SortG rt r cj es ys g d) : SortG rt r cj es ys g' d := by
  have e : ∀ j, j ∈ vecGhosts → g' j = g j := hg
  obtain ⟨⟨⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩, hcj, h67, h72⟩, he, hl, h77, hL, hm, hnw⟩ := h
  rw [← e 31 (by decide), ← e 65 (by decide), ← e 73 (by decide)] at *
  refine ⟨⟨⟨h1, h2, h3, h31, by rw [e 40 (by decide)]; exact h4, by rw [e 36 (by decide)]; exact h5,
    by rw [e 64 (by decide)]; exact h6, by rw [e 66 (by decide)]; exact h7, fun j hj => ?_, hw, hs, hrt⟩,
    hcj, by rw [e 67 (by decide)]; exact h67, by rw [e 72 (by decide)]; exact h72⟩, he, hl,
    by rw [e 77 (by decide)]; exact h77, hL, hm, hnw⟩
  rw [e (60 + j) (by interval_cases j <;> decide)]
  exact h8 j hj

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A block the function holds is kept by writes on the stack and in another block.** -/
theorem agree_off (hr : r.Ok rt S) {nb : List HeapBlock} {d d' : MachineData}
    (h : RtIn Tb rt r.σ0 r.m0 nb d) {x : HeapBlock} (hx : x ∈ nb) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRange x.1 x.2 a) :
    ∀ b ∈ nb, b ≠ x → ∀ i < b.2,
      d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  intro b hb hbx i hi
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨-, how⟩, hnf, -, -⟩ := h
  have hlive : ∀ b ∈ nb, b ∈ σ.live := fun b hb => (how b hb).2.1
  refine hs _ fun ha => ?_
  rcases hR _ ha with h | h
  · exact live_off_stack hr.2 hnf (hlive b hb) hi h
  · have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (hlive b hb) (hlive x hx) hbx
    exact not_inRange_of_apart (hrtσ.2.1.1.2.2 b (hlive b hb)).2.1
      (hrtσ.2.1.1.2.2 x (hlive x hx)).2.1 hap hi h

/-- **`SortG` across writes on the stack and in the `Vec`'s buffer**, the buffer then holding
`ys'`. -/
theorem sortG_buf (hr : r.Ok rt S) {cj : Nat} {es ys ys' : List Ent} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : SortG rt r cj es ys g d) (hL0 : 0 < es.length)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRange (g 73) (32 * es.length) a)
    (hys : ElemsAt d'.dmem (g 73).toNat ys') (hl : ys'.length = es.length) :
    SortG rt r cj es ys' g d' := by
  obtain ⟨⟨hb, hcj, h67, h72⟩, -, -, h77, hL, hm, hnw⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hxv : (g 73, 32 * es.length) ∈ vecBlock 32 es.length (g 73).toNat := by
    have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := es.length) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hx := mem_nb_vec (r := r) (g := g) (d := d) (cj := cj) (List.mem_append_right (es.flatMap valBlock) hxv)
  have hrt' := RtIn.write hr.2 hrt hs hk hdf fun a ha => (hR a ha).imp id fun h => ⟨_, hx, h⟩
  have hag := agree_off hr hrt hx hs hR
  have hrt0 := hrt
  obtain ⟨-, -, -, -, -, -, ⟨hnd, -⟩, -, -, -⟩ := hrt0
  refine ⟨⟨blkG_congr2 hb (fun b hb' => hag b (List.mem_append_left _ hb') fun he => ?_) hrt', hcj,
    h67, h72⟩, hys, hl, h77, hL, fun i hi => hk _ (hm i hi), hnw⟩
  have hnd' : (((g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) ++
      (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat)).Nodup := hnd
  rw [List.nodup_append] at hnd'
  exact hnd'.2.2 _ hb' _ (List.mem_append_right _ hxv) he

/-- **`SortG` across writes on the stack.** -/
theorem sortG_stack (hr : r.Ok rt S) {cj : Nat} {es ys : List Ent} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : SortG rt r cj es ys g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hR : ∀ a, R a → scratchRet r.m0 S a) : SortG rt r cj es ys g d' := by
  obtain ⟨hp, he, hl, h77, hL, hm, hnw⟩ := h
  have hrt := hp.1.2.2.2.2.2.2.2.2.2.2.2
  have ha := RtIn.agree hr.2 hrt hs hR
  have hbuf : ∀ i < 32 * es.length, d'.dmem.get? (g 73 + BitVec.ofNat 64 i) =
      d.dmem.get? (g 73 + BitVec.ofNat 64 i) := by
    intro i hi
    have hc : es.length ≠ 0 := by omega
    have := ha _ (mem_nb_vec (List.mem_append_right _ (mem_vecBlock hc))) i (by simp only; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine ⟨phaseG_stack hr hp hs hk hdf hR, elems_keep he fun i hi t ht => ?_, hl, h77, hL,
    mapped_congr hm hbuf, hnw⟩
  rw [elemAddr_eq, Repr.addr_add]
  exact hbuf _ (by rw [hl] at hi; omega)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
