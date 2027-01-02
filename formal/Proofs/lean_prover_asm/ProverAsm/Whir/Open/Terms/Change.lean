module

public import ProverAsm.Whir.Open.Terms.Built
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A step that changes one part of the terms

- `Built.edit`: the step in general: the blocks `old` of the part go and `new` come, and the others, `R`, stay.
- `Built.set_gamma`, `Built.set_ranges`, `Built.set_patterns`, `Built.set_rings`, `Built.set_lanes`: the step for one `Vec`.
- `vec_grown`: a `Vec` after `grow_one`: the same elements in another buffer.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges `L` are clear of what each cut keeps in the frame, but the bytes `lo` to `hi` of the terms. -/
def keepsBut (L : List (Nat × Nat)) (lo hi : Nat) : Bool := fixedWords.all (fun o ↦ clear L o) && clear L 5248 lo && clear L (5248 + hi) (136 - hi) && clear L 11864 24

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData}
  {lines lines' : Nat → BitVec 64 × Nat} {own own' x x' old new R : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {Te Te' : Model.Whir.StackOpen.Terms} {F F' : List E}
  {more more' : List (Nat × Nat)} {L : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw
local notation "Blocks" => fun m Te ↦ builtBlocks m0 m (List.length (Model.Whir.StackOpen.Terms.patterns Te)) (List.length (Model.Whir.StackOpen.Terms.rings Te))

/-- **What a step gives of the blocks**: `old` go, `new` and `x'` come, each new or one of those that may change; the others stay. -/
structure Swaps (own own' x x' old new : List (BitVec 64 × Nat)) : Prop where
  stay : ∀ b ∈ own, b ∉ x ++ old → b ∈ own'
  held : ∀ b ∈ x' ++ new, b ∈ own'
  nodup : (x' ++ new).Nodup
  fresh : ∀ b ∈ x' ++ new, b ∈ x ++ old ∨ b ∉ own

/-- **A step that changes the terms.** -/
theorem Built.edit (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m')
    (hp : (Blocks m Te).Perm (old ++ R)) (hp' : (Blocks m' Te').Perm (new ++ R)) (ht : TermsAt m'.dmem (ofr m0 5248) Te') (hl : VecEOf m'.dmem (ofr m0 11864) F')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ old)) m.dmem m'.dmem) (hL : fixedWords.all (fun o ↦ clear L o) = true) (hw : Swaps own own' x x' old new)
    (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') : Built' σ'' own' x' Te' F' more' m' := by
  have hpm : ∀ b, b ∈ Blocks m Te ↔ b ∈ old ∨ b ∈ R := fun b ↦ by rw [hp.mem_iff, List.mem_append]
  have hpm' : ∀ b, b ∈ Blocks m' Te' ↔ b ∈ new ∨ b ∈ R := fun b ↦ by rw [hp'.mem_iff, List.mem_append]
  have hnd : (x ++ (old ++ R)).Nodup := ((hp.append_left x).nodup_iff).mp h.busy_nodup
  have hR : ∀ b ∈ R, b ∈ own ∧ b ∉ x ++ old := fun b hb ↦ ⟨(h.held ((hpm b).mpr (.inr hb))).1, fun hx ↦ by
    rw [← List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).2.2 b hx b hb rfl⟩
  refine ⟨h.mid.step hk (hs.weaken (L' := L) (fun b hb ↦ ?_) (List.all_eq_true.mpr fun r hr ↦ ?_)) hL (fun b hb hx ↦ hw.stay b hb fun hx' ↦ hx ?_) (fun b hb ↦ ?_) ?_ (fun b hb ↦ ?_) hm, ht, hl⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    have h2 := of_decide_eq_true h2
    refine List.mem_filter.mpr ⟨h1, decide_eq_true fun hx ↦ h2 ?_⟩
    exact (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx ↦ List.mem_append_right _ ((hpm b).mpr (.inl hx))
  · rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩)
  · exact (List.mem_append.mp hx').elim (List.mem_append_left _) fun hx ↦ List.mem_append_right _ ((hpm b).mpr (.inl hx))
  · rcases List.mem_append.mp hb with hb | hb
    · exact hw.held b (List.mem_append_left _ hb)
    · rcases (hpm' b).mp hb with hb | hb
      · exact hw.held b (List.mem_append_right _ hb)
      · exact hw.stay b (hR b hb).1 (hR b hb).2
  · refine ((hp'.append_left x').nodup_iff).mpr ?_
    rw [← List.append_assoc]
    rw [← List.append_assoc] at hnd
    refine List.nodup_append.mpr ⟨hw.nodup, (List.nodup_append.mp hnd).2.1, fun b hb b' hb' he ↦ ?_⟩
    subst he
    exact (hw.fresh b hb).elim (hR b hb').2 fun hx ↦ hx (hR b hb').1
  · have back : ∀ b, b ∈ x ++ old → b ∈ x ++ Blocks m Te := fun b hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx ↦ List.mem_append_right _ ((hpm b).mpr (.inl hx))
    rcases List.mem_append.mp hb with hb | hb
    · exact (hw.fresh b (List.mem_append_left _ hb)).imp_left (back b)
    · rcases (hpm' b).mp hb with hb | hb
      · exact (hw.fresh b (List.mem_append_right _ hb)).imp_left (back b)
      · exact .inl (List.mem_append_right _ ((hpm b).mpr (.inr hb)))

section
variable {lo hi : Nat}

theorem terms_hole {ps : BitVec 64} {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (hs : Same m0 ps L bs d d') (hL : keepsBut L lo hi = true) (hl : lo ≤ 136) (hh : hi ≤ 136) : Hole d d' (ofr m0 5248) 136 lo hi := fun i hi' hn ↦ by
  simp only [keepsBut, Bool.and_eq_true] at hL
  by_cases h : i < lo
  · exact (Eqs.ofFrame (o := 5248) (n := lo) hs.frame hL.1.1.2 (by have : openFrame = 18056 := rfl; omega)) i h
  · have := (Eqs.ofFrame (o := 5248 + hi) (n := 136 - hi) hs.frame hL.1.2 (by have : openFrame = 18056 := rfl; omega)) (i - hi) (by omega)
    have e : slot m0 openFrame (5248 + hi) + BitVec.ofNat 64 (i - hi) = ofr m0 5248 + BitVec.ofNat 64 i := by
      show off (ofr m0 (5248 + hi)) (i - hi) = off (ofr m0 5248) i
      rw [ofr_off, ofr_off]
      congr 1
      omega
    rwa [e] at this

/-- The rest stays, and the lanes' factors. -/
theorem rest_same (h : Built' σ' own x Te F more m) (hp : (Blocks m Te).Perm (old ++ R)) (hs : Same m0 a.ps L (own.filter (· ∉ x ++ old)) m.dmem m'.dmem) : OwnSame R m.dmem m'.dmem := by
  have hnd : (x ++ (old ++ R)).Nodup := ((hp.append_left x).nodup_iff).mp h.busy_nodup
  refine hs.held.sub fun b hb ↦ List.mem_filter.mpr ⟨(h.held (hp.mem_iff.mpr (List.mem_append_right _ hb))).1, decide_eq_true fun hx ↦ ?_⟩
  rw [← List.append_assoc] at hnd
  exact (List.nodup_append.mp hnd).2.2 b hx b hb rfl

theorem lanes_same (hs : Same m0 a.ps L (own.filter (· ∉ x ++ old)) m.dmem m'.dmem) (hL : keepsBut L lo hi = true) : Eqs m.dmem m'.dmem (ofr m0 11864) 24 := by
  simp only [keepsBut, Bool.and_eq_true] at hL
  exact Eqs.ofFrame hs.frame hL.2 (by decide)

end

/-- **Another `gamma`.** -/
theorem Built.set_gamma (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ vecBlock m.dmem (ofr m0 5248) 24)) m.dmem m'.dmem) (hL : keepsBut L 0 24 = true)
    (hw : Swaps own own' x x' (vecBlock m.dmem (ofr m0 5248) 24) (vecBlock m'.dmem (ofr m0 5248) 24)) {g : Array E}
    (hr : VecEOf m'.dmem (ofr m0 5248) g.toList) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built' σ'' own' x' { Te with gamma := g } F more' m' := by
  have ht := terms_hole hs hL (by decide) (by decide)
  have hv := lanes_same hs hL
  have hp : (Blocks m Te).Perm (vecBlock m.dmem (ofr m0 5248) 24 ++ (gammaRest m.dmem (ofr m0 5248) Te.patterns.length Te.rings.length ++ vecBlock m.dmem (ofr m0 11864) 24)) := by
    rw [← List.append_assoc]
    exact (gamma_perm _ _ _ _).append_right _
  have hR := ownSame_append.mp (rest_same h hp hs)
  obtain ⟨t1, t2⟩ := h.terms.set_gamma ht hR.1 hr
  refine h.edit hk hp ?_ t1 (h.lanes.keep hv hR.2) hs (by simp only [keepsBut, Bool.and_eq_true] at hL; exact hL.1.1.1) hw hm
  rw [← List.append_assoc]
  show (termsBlocks m'.dmem (ofr m0 5248) Te.patterns.length Te.rings.length ++ vecBlock m'.dmem (ofr m0 11864) 24).Perm _
  rw [← t2, ← vecBlock_same hv]
  exact (gamma_perm _ _ _ _).append_right _

/-- **Other ranges.** -/
theorem Built.set_ranges (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ vecBlock m.dmem (ofr m0 5272) 16)) m.dmem m'.dmem) (hL : keepsBut L 24 48 = true)
    (hw : Swaps own own' x x' (vecBlock m.dmem (ofr m0 5272) 16) (vecBlock m'.dmem (ofr m0 5272) 16)) {rs : List (Nat × Nat)}
    (hr : ∃ ptr, VecOfAt m'.dmem (ofr m0 5272) ptr 16 8 (fun p r ↦ UsizeAt m'.dmem p r.1 ∧ UsizeAt m'.dmem (off p 8) r.2) rs) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built' σ'' own' x' { Te with ranges := rs } F more' m' := by
  have ht := terms_hole hs hL (by decide) (by decide)
  have hv := lanes_same hs hL
  have e : ofr m0 5272 = off (ofr m0 5248) 24 := (ofr_off m0 5248 24).symm
  rw [e] at hs hw hr
  have hp : (Blocks m Te).Perm (vecBlock m.dmem (off (ofr m0 5248) 24) 16 ++ (rangesRest m.dmem (ofr m0 5248) Te.patterns.length Te.rings.length ++ vecBlock m.dmem (ofr m0 11864) 24)) := by
    rw [← List.append_assoc]
    exact (ranges_perm _ _ _ _).append_right _
  have hR := ownSame_append.mp (rest_same h hp hs)
  obtain ⟨t1, t2⟩ := h.terms.set_ranges ht hR.1 hr
  refine h.edit hk hp ?_ t1 (h.lanes.keep hv hR.2) hs (by simp only [keepsBut, Bool.and_eq_true] at hL; exact hL.1.1.1) hw hm
  rw [← List.append_assoc]
  show (termsBlocks m'.dmem (ofr m0 5248) Te.patterns.length Te.rings.length ++ vecBlock m'.dmem (ofr m0 11864) 24).Perm _
  rw [← t2, ← vecBlock_same hv]
  exact (ranges_perm _ _ _ _).append_right _

/-- **Other patterns**: `old` and `new` are blocks of the patterns, and `Q` the others of them. -/
theorem Built.set_patterns {Q : List (BitVec 64 × Nat)} {ps : List Pattern} (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ old)) m.dmem m'.dmem) (hL : keepsBut L 48 72 = true) (hw : Swaps own own' x x' old new)
    (ho : (patternsBlocks m.dmem (ofr m0 5296) Te.patterns.length).Perm (old ++ Q)) (hn : (patternsBlocks m'.dmem (ofr m0 5296) ps.length).Perm (new ++ Q))
    (hr : ∃ ptr, VecOfAt m'.dmem (ofr m0 5296) ptr 120 8 (PatternAt m'.dmem) ps) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') : Built' σ'' own' x' { Te with patterns := ps } F more' m' := by
  have ht := terms_hole hs hL (by decide) (by decide)
  have hv := lanes_same hs hL
  have e : ofr m0 5296 = off (ofr m0 5248) 48 := (ofr_off m0 5248 48).symm
  rw [e] at ho hn hr
  have hp : (Blocks m Te).Perm (old ++ (Q ++ (patternsRest m.dmem (ofr m0 5248) Te.rings.length ++ vecBlock m.dmem (ofr m0 11864) 24))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    refine List.Perm.append_right _ ((patterns_perm _ _ _ _).trans ?_)
    exact ho.append_right _
  have hR := ownSame_append.mp (ownSame_append.mp (rest_same h hp hs)).2
  obtain ⟨t1, t2⟩ := h.terms.set_patterns ht hR.1 hr
  refine h.edit hk hp ?_ t1 (h.lanes.keep hv hR.2) hs (by simp only [keepsBut, Bool.and_eq_true] at hL; exact hL.1.1.1) hw hm
  rw [← List.append_assoc, ← List.append_assoc]
  show (termsBlocks m'.dmem (ofr m0 5248) ps.length Te.rings.length ++ vecBlock m'.dmem (ofr m0 11864) 24).Perm _
  rw [← t2, ← vecBlock_same hv]
  refine List.Perm.append_right _ ((patterns_perm _ _ _ _).trans ?_)
  exact hn.append_right _

/-- **Other rings**, in the same way. -/
theorem Built.set_rings {Q : List (BitVec 64 × Nat)} {rs : List Ring} (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ old)) m.dmem m'.dmem) (hL : keepsBut L 72 96 = true) (hw : Swaps own own' x x' old new)
    (ho : (ringsBlocks m.dmem (ofr m0 5320) Te.rings.length).Perm (old ++ Q)) (hn : (ringsBlocks m'.dmem (ofr m0 5320) rs.length).Perm (new ++ Q))
    (hr : ∃ ptr, VecOfAt m'.dmem (ofr m0 5320) ptr 120 8 (RingAt m'.dmem) rs) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') : Built' σ'' own' x' { Te with rings := rs } F more' m' := by
  have ht := terms_hole hs hL (by decide) (by decide)
  have hv := lanes_same hs hL
  have e : ofr m0 5320 = off (ofr m0 5248) 72 := (ofr_off m0 5248 72).symm
  rw [e] at ho hn hr
  have hp : (Blocks m Te).Perm (old ++ (Q ++ (ringsRest m.dmem (ofr m0 5248) Te.patterns.length ++ vecBlock m.dmem (ofr m0 11864) 24))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    refine List.Perm.append_right _ ((rings_perm _ _ _ _).trans ?_)
    exact ho.append_right _
  have hR := ownSame_append.mp (ownSame_append.mp (rest_same h hp hs)).2
  obtain ⟨t1, t2⟩ := h.terms.set_rings ht hR.1 hr
  refine h.edit hk hp ?_ t1 (h.lanes.keep hv hR.2) hs (by simp only [keepsBut, Bool.and_eq_true] at hL; exact hL.1.1.1) hw hm
  rw [← List.append_assoc, ← List.append_assoc]
  show (termsBlocks m'.dmem (ofr m0 5248) Te.patterns.length rs.length ++ vecBlock m'.dmem (ofr m0 11864) 24).Perm _
  rw [← t2, ← vecBlock_same hv]
  refine List.Perm.append_right _ ((rings_perm _ _ _ _).trans ?_)
  exact hn.append_right _

/-- **Other factors of the lanes.** -/
theorem Built.set_lanes (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ vecBlock m.dmem (ofr m0 11864) 24)) m.dmem m'.dmem) (hL : fixedWords.all (fun o ↦ clear L o) = true) (hL' : clear L 5248 136 = true)
    (hw : Swaps own own' x x' (vecBlock m.dmem (ofr m0 11864) 24) (vecBlock m'.dmem (ofr m0 11864) 24)) (hr : VecEOf m'.dmem (ofr m0 11864) F') (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built' σ'' own' x' Te F' more' m' := by
  have hp : (Blocks m Te).Perm (vecBlock m.dmem (ofr m0 11864) 24 ++ termsBlocks m.dmem (ofr m0 5248) Te.patterns.length Te.rings.length) := List.perm_append_comm
  obtain ⟨t1, t2⟩ := h.terms.keep (Eqs.ofFrame hs.frame hL' (by decide)) (rest_same h hp hs)
  refine h.edit hk hp ?_ t1 hr hs hL hw hm
  show (termsBlocks m'.dmem (ofr m0 5248) Te.patterns.length Te.rings.length ++ vecBlock m'.dmem (ofr m0 11864) 24).Perm _
  rw [t2]
  exact List.perm_append_comm

/-! ## A `Vec` that grew -/

/-- **The elements in another buffer.** -/
theorem vec_grown {α : Type} {d d' : DataMem} {v p p' : BitVec 64} {size cap : Nat} {elem elem' : BitVec 64 → α → Prop} {xs : List α} (h : VecOfAt d v p size 8 elem xs) (hc : UsizeAt d' v cap)
    (hl : xs.length ≤ cap) (hc' : cap < 2 ^ 63) (hp : UsizeAt d' (off v 8) p'.toNat) (h16 : Eqs d d' (off v 16) 8) (h0 : p' ≠ 0) (ha : p'.toNat % 8 = 0) (hw : NoWrap p' (size * cap))
    (hb : BytesAt d' p' (NativeRustcX64.bytesOf d p (size * xs.length))) (hx : ∀ i (hi : i < xs.length), Moves d d' (off p (size * i)) (off p' (size * i)) size → elem (off p (size * i)) xs[i] → elem' (off p' (size * i)) xs[i])
    (hm : Mapped d p (size * xs.length)) : VecOfAt d' v p' size 8 elem' xs := by
  have hle := Nat.mul_le_mul_left size hl
  refine ⟨⟨cap, hc, hl, hc'⟩, hp, h16.usize h.2.2.1, h0, ha, by unfold NoWrap at *; omega, fun i hi ↦ hx i hi (fun j hj ↦ ?_) (h.2.2.2.2.2.2 i hi)⟩
  have hij : size * i + j < size * xs.length := by
    have := Nat.mul_le_mul_left size hi
    rw [Nat.mul_succ] at this
    omega
  have := hb (size * i + j) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hij)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at this
  have e : ∀ q : BitVec 64, off q (size * i) + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (size * i + j) := fun q ↦ by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, e, this]
  have hs := hm _ hij
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  rw [hz]
  rfl

#guard_axioms Built.set_gamma
#guard_axioms Built.set_ranges
#guard_axioms Built.set_patterns
#guard_axioms Built.set_rings
#guard_axioms Built.set_lanes
#guard_axioms vec_grown

end

end ProverAsm.Whir.Open
