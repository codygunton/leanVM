module

public import ProverAsm.Whir.Rec.OpenFirst.Mid8
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: numbers that are changed in place

- `num_word`: a number of a held block, as a word of memory. `one_part`, `two_parts`: one or two parts of a held block as the regions of a template.
- `place_leaf`, `still_leaf`: what stays at the leaf of a walk that writes a part of a held block, or nothing.
- `has_put`: the numbers of the block after such a walk.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk

set_option linter.unusedSectionVars false

public section

theorem toNat_of {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem up8 (p : BitVec 64) {w : Nat} (h : 0 < w) : p + BitVec.ofNat 64 (8 * w) = p + BitVec.ofNat 64 (8 * (w - 1)) + BitVec.ofInt 64 8 := by
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, HeapWalk.shift_add, show 8 * (w - 1) + 8 = 8 * w by omega]

theorem dn8 (p : BitVec 64) (a : Nat) : p + BitVec.ofNat 64 (8 * a) = p + BitVec.ofNat 64 (8 * (a + 1)) + BitVec.ofInt 64 (-8) := by
  rw [show 8 * (a + 1) = 8 * a + 8 by omega, ← HeapWalk.shift_add, show BitVec.ofInt 64 (-8) = -(BitVec.ofNat 64 8) by decide]
  generalize p + BitVec.ofNat 64 (8 * a) = x
  generalize BitVec.ofNat 64 8 = y
  rw [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem at0 (p : BitVec 64) : p = p + BitVec.ofInt 64 0 := (BitVec.add_zero p).symm

/-- **The numbers of a block after `c` of them, from `o` on, got the values `G'`.** -/
theorem has_put {d d' : MachineData} {p : BitVec 64} {n o c : Nat} {G G' : Nat → Nat} (h : Has n G p d)
    (hs : ∀ i < 8 * n, i < 8 * o ∨ 8 * (o + c) ≤ i → d'.dmem.get? (p + BitVec.ofNat 64 i) = d.dmem.get? (p + BitVec.ofNat 64 i)) (hv : ∀ j < c, wordOf d'.dmem (p + BitVec.ofNat 64 (8 * (o + j))) 8 = G' (o + j))
    (he : ∀ j < n, j < o ∨ o + c ≤ j → G' j = G j) : Has n G' p d' := fun j hj ↦ by
  by_cases hx : o ≤ j ∧ j < o + c
  · have := hv (j - o) (by omega)
    rwa [show o + (j - o) = j by omega] at this
  · rw [he j hj (by omega), ← h j hj]
    refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_
    rw [HeapWalk.shift_add]
    exact hs (8 * j + i) (by omega) (by omega)

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA m : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {f f' k : Nat} {A : Cut2} {st st' : MachineState}
  {es : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {sp : BitVec 64} {cS n : Nat} {G : Nat → Nat}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0)

/-- A number of a held block. -/
theorem num_word (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hb : (sp, cS) ∈ own) (hc : 8 * n ≤ cS) (hh : Has n G sp m) {j : Nat} (hj : j < n) {o i : Nat} (e : 8 * j = 8 * o + i) :
    WordAt m.dmem (sp + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i) 8 (BitVec.ofNat 64 (G j)).toNat ∧ G j < 2 ^ 64 := by
  have hw := hh j hj
  have hl : G j < 2 ^ 64 := hw ▸ word_lt _ _
  refine ⟨?_, hl⟩
  rw [HeapWalk.shift_add, ← e, toNat_of hl]
  exact ⟨(part_ok h hb (o := 8 * j) (n := 8) (by show _ ≤ cS; omega) (by decide)).1, hw⟩

include H

theorem one_part (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hb : (sp, cS) ∈ own) {o c : Nat} (hc : 8 * (o + c) ≤ cS) (h0 : 0 < c) :
    Extra S m0 m [(sp + BitVec.ofNat 64 (8 * o), 8 * c)] ∧ InOwn own [(sp + BitVec.ofNat 64 (8 * o), 8 * c)] := by
  have p := part_ok h hb (o := 8 * o) (n := 8 * c) (by show _ ≤ cS; omega) (by omega)
  refine ⟨extra_of H h (fun r hr ↦ ?_) (List.pairwise_singleton _ _), fun r hr ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨by show 0 < 8 * c; omega, _, hb, 8 * o, rfl, by show 8 * o + 8 * c ≤ cS; omega⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨_, hb, p.2.2.2.2⟩

theorem two_parts (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hb : (sp, cS) ∈ own) {o c o' c' : Nat} (h1 : o + c ≤ o') (hc : 8 * (o' + c') ≤ cS) (h0 : 0 < c) (h0' : 0 < c') :
    Extra S m0 m [(sp + BitVec.ofNat 64 (8 * o), 8 * c), (sp + BitVec.ofNat 64 (8 * o'), 8 * c')] ∧ InOwn own [(sp + BitVec.ofNat 64 (8 * o), 8 * c), (sp + BitVec.ofNat 64 (8 * o'), 8 * c')] := by
  have p := part_ok h hb (o := 8 * o) (n := 8 * c) (by show _ ≤ cS; omega) (by omega)
  have p' := part_ok h hb (o := 8 * o') (n := 8 * c') (by show _ ≤ cS; omega) (by omega)
  refine ⟨extra_of H h (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩), fun r hr ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by show 0 < 8 * c; omega, _, hb, 8 * o, rfl, by show 8 * o + 8 * c ≤ cS; omega⟩
    · exact ⟨by show 0 < 8 * c'; omega, _, hb, 8 * o', rfl, by show 8 * o' + 8 * c' ≤ cS; omega⟩
  · obtain rfl := List.mem_singleton.mp hr
    refine Fragment.apart_of_disjoint (by omega) (by omega) p.2.1 p'.2.1 fun q h3 h4 ↦ ?_
    rw [inRange_iff p.2.1, p.2.2.1] at h3
    rw [inRange_iff p'.2.1, p'.2.2.1] at h4
    have h3 : q.toNat < sp.toNat + 8 * o + 8 * c := h3.2
    have h4 : sp.toNat + 8 * o' ≤ q.toNat := h4.1
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hb, p.2.2.2.2⟩
    · exact ⟨_, hb, p'.2.2.2.2⟩

variable (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
include hAr

/-- **A leaf of a walk that writes the bytes from `lo` to `hi` of a part of a held block.** -/
theorem place_leaf (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L ((ps, proverStateBytes) :: R) recFrame st.data) (hS : recFrame + 8 ≤ S) (hA : Mid8At m0 es A g) (hE : Extra S m0 st.data es) (hO : InOwn own es)
    (hR : ∀ b ∈ R, b ∈ own) (hb : (sp, cS) ∈ own) (hn : (sp, cS) ∉ R) {r o c lo hi : Nat} (hr : es[r]? = some (sp + BitVec.ofNat 64 (8 * o), 8 * c)) (hc : 8 * (o + c) ≤ cS) (hhi : hi ≤ 8 * c) (h0 : 0 < c)
    {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) (hw : writesWithin lf.S [(r + 1, lo, hi)] = true) (h14 : lf.S.reg .r14 = some (.reg .r14) := by rfl) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L ((ps, proverStateBytes) :: R) recFrame st'.data ∧
      ∀ i < cS, i < 8 * o + lo ∨ 8 * o + hi ≤ i → st'.data.dmem.get? (sp + BitVec.ofNat 64 i) = st.data.dmem.get? (sp + BitVec.ofNat 64 i) := by
  have p := part_ok h.kept hb (o := 8 * o) (n := 8 * c) (by show _ ≤ cS; omega) (by omega)
  have hps : (sp, cS) ≠ (ps, proverStateBytes) := fun e ↦ h.kept.own_ps H hb (q := ps) (by rw [e]; exact inRange_self (show 0 < proverStateBytes by decide)) (inRange_self (by decide))
  obtain ⟨hm, hs⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(r + 1, lo, hi)]) H hAr h hS hA hE hO (fun b hb ↦ (List.mem_cons.mp hb).imp_right (hR b)) hl hsp (by omega) hw rfl
    ⟨.inr ⟨r, _, rfl, hr, hhi, _, hb, fun hx ↦ (List.mem_cons.mp hx).elim hps hn, p.2.2.2.2⟩, trivial⟩ h14
  refine ⟨hm, fun i hic hx ↦ ?_⟩
  have hq := part_ok h.kept hb (o := i) (n := 1) (by show _ ≤ cS; omega) (by decide)
  refine hs _ (h.kept.own_stk H hb (hq.2.2.2.2 _ (inRange_self (by decide)))) fun y hy i' r' e1 e2 ↦ ?_
  obtain rfl := List.mem_singleton.mp hy
  obtain rfl : i' = r := by simpa using e1.symm
  rw [hr] at e2
  cases e2
  show ¬ ((sp + BitVec.ofNat 64 (8 * o)).toNat + lo ≤ _ ∧ _)
  rw [p.2.2.1, hq.2.2.1]
  show ¬ (sp.toNat + 8 * o + lo ≤ sp.toNat + i ∧ sp.toNat + i < sp.toNat + 8 * o + hi)
  omega

/-- **A leaf of a walk that writes nothing.** -/
theorem still_leaf (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L ((ps, proverStateBytes) :: R) recFrame st.data) (hS : recFrame + 8 ≤ S) (hA : Mid8At m0 es A g) (hE : Extra S m0 st.data es) (hO : InOwn own es)
    (hR : ∀ b ∈ R, b ∈ own) (hb : (sp, cS) ∈ own) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) (hw : writesWithin lf.S [] = true)
    (h14 : lf.S.reg .r14 = some (.reg .r14) := by rfl) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L ((ps, proverStateBytes) :: R) recFrame st'.data ∧ ∀ i < cS, st'.data.dmem.get? (sp + BitVec.ofNat 64 i) = st.data.dmem.get? (sp + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hs⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr h hS hA hE hO (fun b hb ↦ (List.mem_cons.mp hb).imp_right (hR b)) hl hsp (by omega) hw rfl trivial h14
  exact ⟨hm, fun i hi ↦ hs _ (h.kept.own_stk H hb (inRange_lt (by show i < cS; omega))) fun _ hx ↦ absurd hx List.not_mem_nil⟩

end

end

end ProverAsm.Whir.Rec.OpenFirst
