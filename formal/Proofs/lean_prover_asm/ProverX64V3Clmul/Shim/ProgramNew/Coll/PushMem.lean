module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Base

/-!
# `Program::new`'s push: `bytecode.blocks` one longer

`push_blkG`: after the `Vec` (`VecG`) is stored into `bytecode.blocks`' slot `cj` (its capacity,
buffer and length `L`, `buf`, `L`), memory changed only on the stack and in that slot, the blocks'
loop's facts hold for `cj + 1` blocks with nothing besides (`BlkG … (cj + 1) []`): the slot's
entries are the `Vec`'s, their buffers and the `Vec`'s now `bytecode.blocks`'.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## Lists of blocks -/

theorem arrayBlocks_succ (size ptr n : Nat) (f : BitVec 64 → List HeapBlock) :
    arrayBlocks size ptr (n + 1) f = arrayBlocks size ptr n f ++ f (elemAddr ptr size n) := by
  unfold arrayBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem elemAddr_succ (ptr size j : Nat) :
    elemAddr (ptr + size) size j = elemAddr ptr size (j + 1) := by
  unfold elemAddr
  rw [BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  rw [Nat.mul_succ, Nat.add_comm]

theorem arrayBlocks_cons (size ptr n : Nat) (f : BitVec 64 → List HeapBlock) :
    arrayBlocks size ptr (n + 1) f = f (elemAddr ptr size 0) ++ arrayBlocks size (ptr + size) n f := by
  unfold arrayBlocks
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  simp only [elemAddr_succ]

/-- An entry's `u64` words, as `ElemAt` has them. -/
theorem elem_words {d : DataMem} {e : BitVec 64} {v : Nat × Nat × Nat × Nat} (h : ElemAt d e v) :
    u64At d e 8 = v.2.1 ∧ u64At d e 16 = v.2.2.1 ∧ u64At d e 24 = v.2.2.2 := by
  obtain ⟨-, h8, h16, h24, -⟩ := h
  exact ⟨(ProverAsm.Bus.X64.wordAt_of_usizeAt h8).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h16).2,
    (ProverAsm.Bus.X64.wordAt_of_usizeAt h24).2⟩

/-- **The entries' buffers**, read in memory. -/
theorem elems_blocks {d : DataMem} :
    ∀ (es : List (Nat × Nat × Nat × Nat)) (buf : Nat), ElemsAt d buf es →
      arrayBlocks 32 buf es.length (fun e ↦ vecBlock 2 (u64At d e 8) (u64At d e 16)) =
        es.flatMap valBlock
  | [], _, _ => rfl
  | e :: es, buf, h => by
    rw [List.length_cons, arrayBlocks_cons, List.flatMap_cons,
      elems_blocks es (buf + 32) fun i hi => by
        rw [elemAddr_succ]; exact h (i + 1) (by simp; omega)]
    obtain ⟨h8, h16, -⟩ := elem_words (h 0 (by simp))
    rw [h8, h16]
    rfl

/-! ## The runtime's blocks, permuted -/

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData}

theorem RtIn.perm {nb nb' : List HeapBlock} {d : MachineData} (h : RtIn Tb rt σ0 m0 nb d)
    (hp : nb.Perm nb') : RtIn Tb rt σ0 m0 nb' d := by
  obtain ⟨hdf, σ, hrt, htab, hkl, hnl, ⟨hnd, how⟩, hnf, hnt, htf, hhk⟩ := h
  refine ⟨hdf, σ, hrt, htab, hkl, fun b hb hb0 => ?_, ⟨hp.nodup_iff.mp hnd, fun b hb => how b
    (hp.mem_iff.mpr hb)⟩, hnf, fun b hb => hnt b (hp.mem_iff.mpr hb), htf, hhk⟩
  rcases hnl b hb hb0 with h | h
  · exact .inl (hp.mem_iff.mp h)
  · exact .inr h

end

/-! ## The push -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`bytecode.blocks` one longer.** -/
theorem push_blkG (hr : r.Ok rt S) {cj : Nat} {es : List (Nat × Nat × Nat × Nat)}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hv : VecG rt r cj es g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRange (g 65 + BitVec.ofNat 64 (24 * cj)) 24 a)
    (h0 : UsizeAt d'.dmem (g 65 + BitVec.ofNat 64 (24 * cj)) es.length)
    (h8 : UsizeAt d'.dmem (off (g 65 + BitVec.ofNat 64 (24 * cj)) 8) (g 73).toNat)
    (h16 : UsizeAt d'.dmem (off (g 65 + BitVec.ofNat 64 (24 * cj)) 16) es.length)
    (hg : ∀ j ∈ [31, 36, 40, 60, 61, 62, 63, 64, 65], g' j = g j)
    (h66 : g' 66 = BitVec.ofNat 64 (cj + 1)) :
    BlkG rt r (cj + 1) [] g' d' := by
  obtain ⟨⟨⟨h1, h2, h3, h31, h4, h5, h6, -, hiv, hw, hbs, hrt⟩, hcj, -, -⟩, he, -, hL, hm, hnw⟩ := hv
  set n := r.prog.length
  set nb := (g 31, 128 * n) :: bytecodeBlocks d.dmem (nBlk n) (g 65).toNat cj ++
    (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat) with hnb
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  have hlive : ∀ b ∈ nb, b ∈ σ.live := fun b hb => (how b hb).2.1
  have hmapB : ∀ b ∈ nb, Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 :=
    fun b hb => by
      obtain ⟨h1, h2, -, -, -, h6⟩ := hrtσ.2.1.1.2.2 b (hlive b hb)
      exact ⟨h1, h2, h6⟩
  -- `bytecode.blocks`' buffer, the slot in it
  have hnb0 : nBlk n ≠ 0 := by omega
  set x : HeapBlock := (g 65, 24 * nBlk n) with hx
  have hxm : x ∈ nb := by
    have := mem_vecBlock (size := 24) (ptr := (g 65).toNat) hnb0
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ this))
  obtain ⟨-, -, hxlt⟩ := hmapB x hxm
  have hslot_in : ∀ a, InRange (g 65 + BitVec.ofNat 64 (24 * cj)) 24 a → ∃ t, 24 * cj ≤ t ∧ t < 24 * cj + 24 ∧
      a = g 65 + BitVec.ofNat 64 t := by
    intro a ha
    have hnw' : NoWrap (g 65 + BitVec.ofNat 64 (24 * cj)) 24 := by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by simp only [hx] at hxlt; omega)]; simp only [hx] at hxlt; omega
    obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw' ha
    exact ⟨24 * cj + i, by omega, by omega, Repr.addr_add _ _ _⟩
  -- the runtime
  have hrt' : RtIn True rt r.σ0 r.m0 nb d' := RtIn.write hr.2 hrt hs hk hdf fun a ha => by
    rcases hR a ha with h | h
    · exact .inl h
    · obtain ⟨t, -, ht, rfl⟩ := hslot_in a h
      exact .inr ⟨x, hxm, ProverAsm.Bus.X64.BTree.inRange_off (by simp only [hx]; omega) (by simp only [hx] at hxlt ⊢; omega)⟩
  -- memory agrees on every other block
  have hagree : ∀ b ∈ nb, b ≠ x → ∀ i < b.2,
      d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro b hb hbx i hi
    refine hs _ fun ha => ?_
    rcases hR _ ha with h | h
    · exact live_off_stack hr.2 hnf (hlive b hb) hi h
    · obtain ⟨t, ht1, ht2, he⟩ := hslot_in _ h
      have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (hlive b hb) (hlive x hxm) hbx
      have := not_inRange_of_apart (hmapB b hb).2.1 (hmapB x hxm).2.1 hap hi
      exact this (by rw [he]; exact ProverAsm.Bus.X64.BTree.inRange_off (by simp only [hx]; omega) (by simp only [hx] at hxlt ⊢; omega))
  have hslots : ∀ j < cj, ∀ t < 24, d'.dmem.get? (elemAddr (g 65).toNat 24 j + BitVec.ofNat 64 t) =
      d.dmem.get? (elemAddr (g 65).toNat 24 j + BitVec.ofNat 64 t) := by
    intro j hj t ht
    unfold elemAddr
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Repr.addr_add]
    refine hs _ fun ha => ?_
    rcases hR _ ha with h | h
    · exact live_off_stack hr.2 hnf (hlive x hxm) (i := 24 * j + t) (by simp only [hx]; omega) h
    · obtain ⟨t', ht1, ht2, he⟩ := hslot_in _ h
      have hinj : 24 * j + t = t' := by
        have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by simp only [hx] at hxlt; omega),
          toNat_add_ofNat _ _ (by simp only [hx] at hxlt; omega)] at this
        omega
      omega
  have hne : ∀ b ∈ bytecodeBlocks d.dmem (nBlk n) (g 65).toNat cj, b ∈ nb :=
    fun b hb => List.mem_cons_of_mem _ (List.mem_append_left _ hb)
  -- the first `cj` slots
  obtain ⟨hbs', hbb⟩ := blocks_congr2 hbs hslots fun j hj b hb i hi => by
    refine hagree b (hne b ?_) ?_ i hi
    · exact List.mem_append_left _ (mem_arrayBlocks hj (List.mem_append_right _ hb))
    · intro hbx
      have hb' : b ∈ bytecodeBlocks d.dmem (nBlk n) (g 65).toNat cj :=
        List.mem_append_left _ (mem_arrayBlocks hj (List.mem_append_right _ hb))
      have hxv : x ∈ bytecodeBlocks d.dmem (nBlk n) (g 65).toNat cj := by
        have := mem_vecBlock (size := 24) (ptr := (g 65).toNat) hnb0
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
        exact List.mem_append_right _ this
      -- `x` occurs twice in the nodup list of blocks
      have hnd' : (bytecodeBlocks d.dmem (nBlk n) (g 65).toNat cj).Nodup :=
        (List.nodup_cons.mp hnd).2.sublist (List.sublist_append_left _ _)
      unfold bytecodeBlocks at hnd' hb'
      rw [List.nodup_append] at hnd'
      rw [hbx] at hb
      have hx1 : x ∈ arrayBlocks 24 (g 65).toNat cj (fun o ↦ arrayBlocks 32 (u64At d.dmem o 8)
          (u64At d.dmem o 16) (fun e ↦ vecBlock 2 (u64At d.dmem e 8) (u64At d.dmem e 16)) ++
          vecBlock 32 (u64At d.dmem o 0) (u64At d.dmem o 8)) :=
        mem_arrayBlocks hj (List.mem_append_right _ hb)
      have hx2 : x ∈ vecBlock 24 (nBlk n) (g 65).toNat := by
        have := mem_vecBlock (size := 24) (ptr := (g 65).toNat) hnb0
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact hnd'.2.2 x hx1 x hx2 rfl
  -- the new slot's words
  have hsl : elemAddr (g 65).toNat 24 cj = g 65 + BitVec.ofNat 64 (24 * cj) := by
    unfold elemAddr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw0 : u64At d'.dmem (elemAddr (g 65).toNat 24 cj) 0 = es.length := by
    rw [hsl]; unfold u64At
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2
  have hw8 : u64At d'.dmem (elemAddr (g 65).toNat 24 cj) 8 = (g 73).toNat := by
    rw [hsl]; exact (ProverAsm.Bus.X64.wordAt_of_usizeAt h8).2
  have hw16 : u64At d'.dmem (elemAddr (g 65).toNat 24 cj) 16 = es.length := by
    rw [hsl]; exact (ProverAsm.Bus.X64.wordAt_of_usizeAt h16).2
  -- the `Vec`'s entries
  have hbufv : ∀ i < 32 * es.length, d'.dmem.get? (g 73 + BitVec.ofNat 64 i) =
      d.dmem.get? (g 73 + BitVec.ofNat 64 i) := by
    intro i hi
    have hc : es.length ≠ 0 := by omega
    have hvm : (g 73, es.length * 32) ∈ nb := by
      have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) hc
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_comm] at this
      exact mem_nb_vec (List.mem_append_right _ this)
    refine hagree _ hvm ?_ i (by simp only; omega)
    intro he'
    -- the `Vec`'s buffer and `bytecode.blocks`' are two entries of the nodup list
    have hd2 : nb.Nodup := hnd
    rw [hnb] at hd2
    simp only [List.nodup_cons, List.nodup_append] at hd2
    have hxb : x ∈ bytecodeBlocks d.dmem (nBlk n) (g 65).toNat cj := by
      have := mem_vecBlock (size := 24) (ptr := (g 65).toNat) hnb0
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact List.mem_append_right _ this
    have hvb : x ∈ es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat := by
      rw [← he']
      have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) hc
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_comm] at this
      exact List.mem_append_right _ this
    exact hd2.2.2 x (List.mem_cons_of_mem _ hxb) x hvb rfl
  have he' : ElemsAt d'.dmem (g 73).toNat es := elems_congr he fun i hi => by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hbufv i hi
  have hm' : Mapped d'.dmem (g 73) (32 * es.length) := mapped_congr hm hbufv
  -- the new blocks
  have hbb' : bytecodeBlocks d'.dmem (nBlk n) (g 65).toNat (cj + 1) =
      arrayBlocks 24 (g 65).toNat cj (fun o ↦ arrayBlocks 32 (u64At d.dmem o 8) (u64At d.dmem o 16)
          (fun e ↦ vecBlock 2 (u64At d.dmem e 8) (u64At d.dmem e 16)) ++
          vecBlock 32 (u64At d.dmem o 0) (u64At d.dmem o 8)) ++
        (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat) ++ vecBlock 24 (nBlk n) (g 65).toNat := by
    have hb1 := hbb
    unfold bytecodeBlocks at hb1 ⊢
    rw [arrayBlocks_succ, ← List.append_cancel_right hb1, hw0, hw8, hw16, elems_blocks es _ he']
  refine ⟨h1, h2, h3, by rw [hg 31 (by decide)]; exact h31, by rw [hg 40 (by decide)]; exact h4,
    by rw [hg 36 (by decide)]; exact h5,
    by rw [hg 64 (by decide)]; exact h6, h66, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [hg (60 + j) (by interval_cases j <;> decide)]; exact hiv j hj
  · rw [hg 31 (by decide)]
    refine words_congr hw fun i hi => ?_
    rw [stackedOf_length] at hi
    refine hagree _ List.mem_cons_self ?_ i (by simp only; omega)
    intro he2
    have hd2 : nb.Nodup := hnd
    rw [hnb, List.cons_append, List.nodup_cons] at hd2
    exact hd2.1 (he2 ▸ List.mem_append_left _ (by
      have := mem_vecBlock (size := 24) (ptr := (g 65).toNat) hnb0
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact List.mem_append_right _ this))
  · rw [hg 65 (by decide)]
    obtain ⟨hlc, hcap, hJ⟩ := hbs'
    refine ⟨Nat.succ_le_of_lt hcj, hcap, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j cj with hjc | hjc
    · exact hJ j hjc
    · have hjc' : j = cj := by omega
      subst j
      rw [hw0, hw16, hw8]
      refine ⟨fun t ht => ?_, le_refl _, by omega, fun k hk => ?_⟩
      · rw [hsl, Repr.addr_add]
        exact hk _ ((hmapB x hxm).1 (24 * cj + t) (by simp only [hx]; omega))
      · obtain ⟨-, -, -, -, hle, hlt⟩ := he' k hk
        obtain ⟨h8', -, h24'⟩ := elem_words (he' k hk)
        refine ⟨fun t ht => ?_, by rw [h24', h8']; exact hle, by rw [h8']; exact hlt⟩
        unfold elemAddr
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Repr.addr_add]
        exact hm' _ (by omega)
  · rw [hg 31 (by decide), hg 65 (by decide), hbb', List.append_nil]
    refine RtIn.perm hrt' ?_
    rw [hnb]
    unfold bytecodeBlocks
    simp only [List.cons_append, List.append_assoc]
    refine List.Perm.cons _ (List.Perm.append_left _ ?_)
    rw [List.perm_iff_count]
    intro y
    simp only [List.count_append]
    omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
