module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Step
import ProverAsm.Heavy

/-!
# The entry of a function

`AtO.start`: the entry cut `startC F objs syms ret ro`. Its regions are the frame, the objects at the argument registers
`objs`, and the GOT slots of `syms`, which are read-only.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff NoH blks scratchRet_of_scratch byte_of_wordAt)
open ProverX64V3Clmul.KeccakGkr (scratch_iff inRange_num toNat_sub_of_le not_isNone_of_isSome scratchRet_iff)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The objects' addresses and sizes. -/
def objAt (m : MachineData) (objs : List (Reg64 × Nat)) : List Blk := objs.map fun o ↦ (reg m o.1, o.2)

/-- The entry cut; `ro` are the read-only objects. -/
def startC (F : Nat) (objs : List (Reg64 × Nat)) (syms : List Label) (ret : Nat) (ro : List Nat) : Cut2 :=
  Cut2.entry F (objs.map fun o ↦ (o.1.idx, o.2)) (gotLabs syms) (gotWords (objs.map fun o ↦ (o.1.idx, o.2)).length syms)
    ret (ro ++ gotRo (objs.map fun o ↦ (o.1.idx, o.2)).length syms.length)

/-- The entry's ghosts. -/
abbrev startG [Kraken.Labels] (z : Pm) (syms : List Label) : Nat → BitVec 64 := entryG z.m0 z.F (gotLabs syms)

/-- **What the entry asks of its objects**: data memory that the runtime does not hand out, off the stack and off the
GOT slots, each apart from the others; those of `wr` are among the ranges that the function writes. -/
structure ObjOk [Kraken.Labels] (z : Pm) (objs : List (Reg64 × Nat)) (wr : List Nat) : Prop where
  each : ∀ b ∈ objAt z.m0 objs, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → (z.m0.dmem.get? a).isSome ∧
    ¬ z.Src a ∧ ¬ scratchRet z.m0 z.S a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a
  apart : (objAt z.m0 objs).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  wr : ∀ r ∈ wr, ∃ j b, r = j + 1 ∧ (objAt z.m0 objs)[j]? = some b ∧ b ∈ z.wl

end

public section

variable [Host] {z : Pm} {k : Nat} {objs : List (Reg64 × Nat)} {syms : List Label} {ret : Nat} {ro wr : List Nat}
  {P : (Nat → BitVec 64) → DataMem → Prop}

/-- The regions of the entry cut. -/
theorem start_region {r : Nat} {b : BitVec 64} {n : Nat}
    (h : ((startC z.F objs syms ret ro).regions (startG z syms))[r]? = some (b, n)) :
    (r = 0 ∧ b = z.base ∧ n = z.F + 8) ∨ (∃ j, r = j + 1 ∧ (objAt z.m0 objs)[j]? = some (b, n)) ∨
      ∃ j l, r = objs.length + 1 + j ∧ syms[j]? = some l ∧ b = gotAddr l ∧ n = 8 := by
  rw [Cut.regions_get] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [startC, Cut2.entry, Cut.entry] at hp
  match r with
  | 0 =>
    cases hp
    exact .inl ⟨rfl, entryG_low (Nat.lt_succ_self 17), rfl⟩
  | j + 1 =>
    rw [List.getElem?_cons_succ] at hp
    by_cases hj : j < objs.length
    · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map] at hp
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hp
      refine .inr (.inl ⟨j, rfl, ?_⟩)
      rw [objAt, List.getElem?_map, ho]
      have : o.1.idx < 18 := by cases o.1 <;> decide
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact ((entryG_low this).trans (fixedG_reg z.m0 z.F o.1)).symm
    · rw [List.getElem?_append_right (by simpa using hj), List.getElem?_mapIdx, List.length_map] at hp
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [gotLabs, List.getElem?_map] at hq
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hq
      refine .inr (.inr ⟨j - objs.length, l, by omega, hl, ?_, rfl⟩)
      have hq' : (gotLabs syms)[j - objs.length]? = some (gotLabel l, 8) := by rw [gotLabs, List.getElem?_map, hl]; rfl
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hq'
      show startG z syms (18 + (j - objs.length)) = _
      unfold startG entryG
      rw [dite_eq_left ⟨by omega, by omega⟩]
      simp only [show 18 + (j - objs.length) - 18 = j - objs.length by omega, h2]
      rfl

/-- **The function starts at its entry cut.** -/
theorem AtO.start (C : z.Ok) (hob : ObjOk z objs wr) (hsy : ∀ l ∈ syms, l ∈ runtimeSyms) (hF8 : 8 ≤ z.F)
    (hP : ∀ d' : DataMem, (∀ a, InRegions z.gv a → d'.get? a = z.m0.dmem.get? a) → P (startG z syms) d') :
    AtO z k (objs.length + 1 + syms.length) wr (startC z.F objs syms ret ro) (fun _ ↦ z.gv) P (startG z syms)
      ⟨z.m0, Host.addrOf k⟩ := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have hfr : ∀ a, InRange z.base (z.F + 8) a → scratchRet z.m0 z.S a ∧
      ¬ InRange (rspOf z.m0 - BitVec.ofNat 64 z.S) (z.S - z.F) a := fun a ha ↦ by
    rw [inRange_num s4 (by omega)] at ha
    rw [scratchRet_iff s1 s2, inRange_num (toNat_sub_of_le s1) (by omega)]
    omega
  have hlow : ∀ a, InRange (rspOf z.m0 - BitVec.ofNat 64 z.S) (z.S - z.F) a → scratchRet z.m0 z.S a := fun a h ↦ by
    rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h
    rw [scratchRet_iff s1 s2]
    omega
  have hgot : ∀ l ∈ runtimeSyms, ProverAsm.Runtime.WordAt z.m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧
      NoWrap (gotAddr l) 8 ∧ ∀ i < 8, (z.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧
        ¬ z.Src (gotAddr l + BitVec.ofNat 64 i) ∧ ¬ scratchRet z.m0 z.S (gotAddr l + BitVec.ofNat 64 i) := fun l hl ↦ by
    obtain ⟨-, -, -, -, ⟨hg, hgl, -⟩, hgo⟩ := C.pre
    obtain ⟨⟨hm, hv⟩, hnw, ho⟩ := hg l hl
    refine ⟨⟨hm, hv⟩, hnw, fun i hi ↦ ⟨hm i hi, ?_, hgo l hl i hi⟩⟩
    rintro (h | h | ⟨b, hb, h⟩)
    · exact ho i hi h
    · exact not_isNone_of_isSome (hm i hi) h
    · exact hgl b (C.live.mem_iff.mpr (List.mem_append_left _ hb)) l hl i hi h
  -- each region: not wrapping, mapped, off the outer memory
  have hreg : ∀ {r b n}, ((startC z.F objs syms ret ro).regions (startG z syms))[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ a, InRange b n a → (z.m0.dmem.get? a).isSome ∧ ¬ z.Out a := fun {r b n} h ↦ by
    rcases start_region h with ⟨-, rfl, rfl⟩ | ⟨j, -, hj⟩ | ⟨j, l, -, hl, rfl, rfl⟩
    · refine ⟨by omega, by unfold NoWrap; omega, fun a ha ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hfr a ha
      obtain ⟨h3, h4, -⟩ := C.stack_byte h1
      exact ⟨h3, fun h ↦ h.elim h4 h2⟩
    · obtain ⟨h0, h1, h2⟩ := hob.each _ (List.mem_of_getElem? hj)
      refine ⟨h0, h1, fun a ha ↦ ?_⟩
      obtain ⟨h3, h4, h5, -⟩ := h2 a ha
      exact ⟨h3, fun h ↦ h.elim h4 fun h ↦ h5 (hlow a h)⟩
    · obtain ⟨-, h1, h2⟩ := hgot l (hsy l (List.mem_of_getElem? hl))
      refine ⟨by decide, h1, fun a ha ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      obtain ⟨h3, h4, h5⟩ := h2 i hi
      exact ⟨h3, fun h ↦ h.elim h4 fun h ↦ h5 (hlow _ h)⟩
  have hlen : (objAt z.m0 objs).length = objs.length := List.length_map _
  have hdis : ∀ {r r2 b n b2 n2}, r ≤ objs.length → r ≠ r2 →
      ((startC z.F objs syms ret ro).regions (startG z syms))[r]? = some (b, n) →
      ((startC z.F objs syms ret ro).regions (startG z syms))[r2]? = some (b2, n2) → Apart b n b2 n2 :=
    fun {r r2 b n b2 n2} hr hne h h' ↦ by
    obtain ⟨p1, w1, -⟩ := hreg h
    obtain ⟨p2, w2, -⟩ := hreg h'
    -- the frame against another region
    have fr : ∀ {r b n}, ((startC z.F objs syms ret ro).regions (startG z syms))[r]? = some (b, n) → r ≠ 0 →
        ∀ a, InRange b n a → ¬ scratchRet z.m0 z.S a := fun {r b n} h h0 a ha ↦ by
      rcases start_region h with ⟨rfl, -⟩ | ⟨j, -, hj⟩ | ⟨j, l, -, hl, rfl, rfl⟩
      · exact absurd rfl h0
      · exact ((hob.each _ (List.mem_of_getElem? hj)).2.2 a ha).2.2.1
      · obtain ⟨i, hi, rfl⟩ := range_offset ha
        exact ((hgot l (hsy l (List.mem_of_getElem? hl))).2.2 i hi).2.2
    refine apart_of_disjoint w1 w2 p1 p2 fun a ha ha' ↦ ?_
    rcases start_region h with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, hj⟩ | ⟨j, l, rfl, -⟩
    · exact fr h' (Ne.symm hne) a ha' (hfr a ha).1
    · rcases start_region h' with ⟨rfl, rfl, rfl⟩ | ⟨j', rfl, hj'⟩ | ⟨j', l, -, hl, rfl, rfl⟩
      · exact fr h hne a ha (hfr a ha').1
      · have hap : Apart b n b2 n2 := by
          obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.mp hj
          obtain ⟨g1', g2'⟩ := List.getElem?_eq_some_iff.mp hj'
          rcases Nat.lt_or_gt_of_ne (show j ≠ j' by omega) with hlt | hlt
          · have := List.pairwise_iff_getElem.mp hob.apart _ _ g1 g1' hlt
            rwa [g2, g2'] at this
          · have := List.pairwise_iff_getElem.mp hob.apart _ _ g1' g1 hlt
            rw [g2, g2'] at this
            unfold Apart at this ⊢
            simp only at this
            omega
        exact ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte (b := (b, n)) (b' := (b2, n2)) w1 w2 hap ha ha'
      · obtain ⟨i, hi, rfl⟩ := range_offset ha'
        exact ((hob.each _ (List.mem_of_getElem? hj)).2.2 _ ha).2.2.2 l (hsy l (List.mem_of_getElem? hl)) i hi rfl
    · omega
  have hlt : ∀ {r b n}, ((startC z.F objs syms ret ro).regions (startG z syms))[r]? = some (b, n) →
      r < objs.length + 1 + syms.length := fun h ↦ by
    rcases start_region h with ⟨rfl, -⟩ | ⟨j, rfl, hj⟩ | ⟨j, l, rfl, hl, -⟩
    · omega
    · have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    · have := (List.getElem?_eq_some_iff.mp hl).1
      omega
  refine At2.toRel (At2.entry2b ⟨fun r b n h ↦ (hreg h).2.1, fun r b n h i hi ↦ ((hreg h).2.2 _ (inRange_base hi)).1,
    fun r r2 b b2 n n2 hr hne h h' ↦ ?_⟩ (fun w hw i hi ↦ ?_)
    (fun r b n h i hi ↦ ((hreg h).2.2 _ (inRange_base hi)).2) (fun q hq ↦ nomatch hq) ⟨fun r hr ↦ ?_, z.σ0, ?_⟩)
  · refine hdis (Nat.not_lt.mp fun hlt' ↦ hr ?_) hne h h'
    have := hlt h
    refine List.mem_append_right _ (List.mem_map.mpr ⟨r - (objs.length + 1), List.mem_range.mpr (by omega), ?_⟩)
    rw [List.length_map]
    omega
  · simp only [gotWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hq : (gotLabs syms)[j]? = some (gotLabel syms[j], 8) := by
      rw [gotLabs, List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    have hb := entry_label_base (fsz := z.F) (rest := objs.map fun o ↦ (o.1.idx, o.2)) (labs := gotLabs syms)
      (lw := gotWords (objs.map fun o ↦ (o.1.idx, o.2)).length syms) (ret := ret)
      (ro := ro ++ gotRo (objs.map fun o ↦ (o.1.idx, o.2)).length syms.length) (bd := []) (m0 := z.m0) (k := k)
      (List.getElem?_eq_some_iff.mp hq).1
    simp only at hi ⊢
    refine (congrArg _ (congrArg (· + _) hb)).trans ?_
    rw [(List.getElem?_eq_some_iff.mp hq).2, Nat.zero_add]
    exact byte_of_wordAt (hgot _ (hsy _ (List.getElem_mem hj))).1 hi
  · obtain ⟨j, b, rfl, hj, hb⟩ := hob.wr r hr
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by omega, fun b' hb' ↦ ?_⟩
    rcases start_region hb' with ⟨h, -⟩ | ⟨j', h, hj'⟩ | ⟨j', l, h, -⟩
    · omega
    · obtain rfl : j = j' := by omega
      rw [hj] at hj'
      cases hj'
      exact hb
    · omega
  · have hbl : blks (objs.length + 1 + syms.length) (startC z.F objs syms ret ro) (startG z syms) = [] := by
      refine List.drop_eq_nil_of_le ?_
      simp [startC, Cut2.entry, Cut.entry, Cut.regions, gotLabs]
    rw [hbl]
    exact C.held hP

end

#guard_axioms AtO.start

end ProverAsm.Bus.X64.LayoutOf.Fn
