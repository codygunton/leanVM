module

public import ProverAsm.Bus.X64.Sort.Cells.Fn
public import ProverAsm.Bus.X64.Sort.Cells.Adi
public import ProverAsm.Bus.X64.Sort.Cells.Bidi
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort: the insertion into the two halves

Each half of the words goes from the slice to the scratch one by one, each into its place among those before it. The code has the loop twice: `loop1` for the first half (directives 576 to 595), `loop2` for the second (612 to 631).
`InsO`: the first `i` words are in place. `InsJ`: word `i` is being inserted, the hole at `j`. `ins_done`: a word put at its place in a sorted list.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

/-- **A word at its place** `p` in a sorted list. -/
theorem ins_done {K : BitVec 64 → BitVec 64} {F L : Nat → BitVec 64} {x : BitVec 64} {i p : Nat} (hs : Srt K ((List.range i).map L)) (hx : ∀ t < i, Cells.Ord K (L t) x) (hp : p ≤ i) (h1 : ∀ t, p ≤ t → t < i → (K x).toNat < (K (L t)).toNat)
    (h2 : p = 0 ∨ (K (L (p - 1))).toNat ≤ (K x).toNat) (f1 : ∀ t < p, F t = L t) (f2 : F p = x) (f3 : ∀ t, p < t → t ≤ i → F t = L (t - 1)) :
    Srt K ((List.range (i + 1)).map F) ∧ ((List.range (i + 1)).map F).Perm ((List.range i).map L ++ [x]) := by
  have srt : ∀ a b, a < b → b < i → Lt' K (L a) (L b) := fun a b h1 h2 ↦ by
    have := List.pairwise_iff_getElem.mp hs a b (by simp; omega) (by simp; omega) h1
    simpa only [List.getElem_map, List.getElem_range] using this
  have eF : (List.range (i + 1)).map F = (List.range p).map L ++ x :: (List.range (i - p)).map fun t ↦ L (p + t) := by
    refine List.ext_getElem (by simp; omega) fun t h3 h4 ↦ ?_
    simp only [List.length_map, List.length_range] at h3
    rw [List.getElem_map, List.getElem_range]
    rcases Nat.lt_trichotomy t p with h | h | h
    · rw [List.getElem_append_left (by simpa using h), f1 t h]; simp
    · subst h; rw [List.getElem_append_right (by simp), f2]; simp
    · rw [List.getElem_append_right (by simp; omega), f3 t h (by omega)]
      obtain ⟨u, rfl⟩ : ∃ u, t = p + u + 1 := ⟨t - p - 1, by omega⟩
      simp only [List.length_map, List.length_range, show p + u + 1 - p = u + 1 by omega, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rfl
  have eL : (List.range i).map L = (List.range p).map L ++ (List.range (i - p)).map fun t ↦ L (p + t) := by
    conv => lhs; rw [show i = p + (i - p) by omega]
    rw [List.range_add, List.map_append, List.map_map]; rfl
  refine ⟨?_, ?_⟩
  · rw [eF]
    rw [eL] at hs
    obtain ⟨s1, s2, s3⟩ := List.pairwise_append.mp hs
    refine List.pairwise_append.mpr ⟨s1, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, s2⟩, fun y hy z hz ↦ ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      have ht := List.mem_range.mp ht
      exact .inl (h1 _ (by omega) (by omega))
    · rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
        have ht := List.mem_range.mp ht
        have h2 := h2.resolve_left (by omega)
        have h3 := hx t (by omega)
        have h4 : (K (L t)).toNat ≤ (K (L (p - 1))).toNat := by
          rcases Nat.lt_or_eq_of_le (show t ≤ p - 1 by omega) with h | h
          · have := srt t (p - 1) h (by omega); unfold Lt' at this; omega
          · rw [h]; exact Nat.le_refl _
        unfold Cells.Ord at h3; unfold Lt'; omega
      · exact s3 y hy z hz
  · rw [eF, eL, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_singleton _ _).symm

/-- **The first `i` of `n` words are in place**: those of the slice from `lo`, sorted in the scratch from `o`. Nothing else has changed since `A0`, but for the registers `vol`. -/
structure InsO (K : BitVec 64 → BitVec 64) (vol : List Reg64) (A0 A : Abs) (lo o n i : Nat) : Prop where
  srt : Srt K (seg A.M .b o i)
  perm : (seg A.M .b o i).Perm (seg A0.M .v lo i)
  others : ∀ l, (∀ t < n, l ≠ .b (o + t)) → A.M l = A0.M l
  regs : ∀ r, r ∉ vol → A.r r = A0.r r

/-- **Word `i`, `x`, is being inserted** among the sorted `L`, the hole at `j`; it is below word `j - 1` too. -/
structure InsJ (K : BitVec 64 → BitVec 64) (vol : List Reg64) (A0 A : Abs) (o n i j : Nat) (L : Nat → BitVec 64) (x : BitVec 64) : Prop where
  hj : 0 < j ∧ j ≤ i
  below : ∀ t, j - 1 ≤ t → t < i → (K x).toNat < (K (L t)).toNat
  lt : ∀ t < j, A.M (.b (o + t)) = L t
  gt : ∀ t, j < t → t ≤ i → A.M (.b (o + t)) = L (t - 1)
  others : ∀ l, (∀ t < n, l ≠ .b (o + t)) → A.M l = A0.M l
  regs : ∀ r, r ∉ vol → A.r r = A0.r r

/-- The word is in place. -/
theorem InsJ.done {K : BitVec 64 → BitVec 64} {vol : List Reg64} {A0 A B : Abs} {lo o n i j p : Nat} {L : Nat → BitVec 64} {x : BitVec 64} (h : InsJ K vol A0 A o n i j L x) (hi : i < n) (hst : Stb K (seg A0.M .v lo n)) (hs : Srt K ((List.range i).map L))
    (hL : ((List.range i).map L).Perm (seg A0.M .v lo i)) (hx : A0.M (.v (lo + i)) = x) (hp : p = j - 1) (h2 : p = 0 ∨ (K (L (p - 1))).toNat ≤ (K x).toNat) (hM : ∀ l, B.M l = if l = .b (o + p) then x else if l = .b (o + j) then L (j - 1) else A.M l)
    (hr : ∀ r, r ∉ vol → B.r r = A.r r) : InsO K vol A0 B lo o n (i + 1) := by
  obtain ⟨j1, j2⟩ := h.hj
  have es : seg A0.M .v lo (i + 1) = seg A0.M .v lo i ++ [x] := by rw [seg_add, ← hx]; rfl
  have hst : Stb K (seg A0.M .v lo (i + 1)) := by rw [show n = i + 1 + (n - (i + 1)) by omega, seg_add] at hst; exact (List.pairwise_append.mp hst).1
  rw [es] at hst
  have ne : ∀ a b : Nat, a ≠ b → Loc.b (o + a) ≠ .b (o + b) := fun a b h e ↦ by simp only [Loc.b.injEq] at e; omega
  obtain ⟨r1, r2⟩ := ins_done (F := fun t ↦ B.M (.b (o + t))) (L := L) (x := x) (p := p) hs (fun t ht ↦ (List.pairwise_append.mp hst).2.2 _ (hL.subset (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)) _ (List.mem_singleton_self _)) (by omega)
    (fun t h3 h4 ↦ h.below t (by omega) h4) h2 (fun t ht ↦ by rw [hM, ite_eq_right (ne _ _ (by omega)), ite_eq_right (ne _ _ (by omega)), h.lt t (by omega)]) (by rw [hM, ite_eq_left rfl]) fun t h3 h4 ↦ by
      rw [hM, ite_eq_right (ne _ _ (by omega))]
      by_cases e : t = j
      · subst e; rw [ite_eq_left rfl]
      · rw [ite_eq_right (ne _ _ e), h.gt t (by omega) h4]
  exact ⟨r1, by rw [es]; exact r2.trans (hL.append_right _), fun l hl ↦ by rw [hM, ite_eq_right (hl p (by omega)), ite_eq_right (hl j (by omega)), h.others l hl], fun r h3 ↦ (hr r h3).trans (h.regs r h3)⟩

/-- One word moves up, the hole goes down. -/
theorem InsJ.step {K : BitVec 64 → BitVec 64} {vol : List Reg64} {A0 A B : Abs} {o n i j : Nat} {L : Nat → BitVec 64} {x : BitVec 64} (h : InsJ K vol A0 A o n i j L x) (hi : i < n) (h2 : 2 ≤ j) (hk : (K x).toNat < (K (L (j - 2))).toNat)
    (hM : ∀ l, B.M l = if l = .b (o + j) then L (j - 1) else A.M l) (hr : ∀ r, r ∉ vol → B.r r = A.r r) : InsJ K vol A0 B o n i (j - 1) L x := by
  obtain ⟨j1, j2⟩ := h.hj
  have ne : ∀ a b : Nat, a ≠ b → Loc.b (o + a) ≠ .b (o + b) := fun a b h e ↦ by simp only [Loc.b.injEq] at e; omega
  refine ⟨by omega, fun t h3 h4 ↦ ?_, fun t ht ↦ by rw [hM, ite_eq_right (ne _ _ (by omega)), h.lt t (by omega)], fun t h3 h4 ↦ ?_, fun l hl ↦ by rw [hM, ite_eq_right (hl j (by omega)), h.others l hl], fun r h3 ↦ (hr r h3).trans (h.regs r h3)⟩
  · by_cases e : t = j - 2
    · rw [e]; exact hk
    · exact h.below t (by omega) h4
  · rw [hM]
    by_cases e : t = j
    · subst e; rw [ite_eq_left rfl]
    · rw [ite_eq_right (ne _ _ e), h.gt t (by omega) h4]

/-! ## The loop for the first half -/

@[expose] def rsO1 : List Rg := [{ al := [(.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rsi) (.lit 8)), 0)] }, { ro := true, al := [(.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rsi) (.lit 8)), 0)] },
  { ro := true, al := [(.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rsi) (.lit 8))) (.lit 18446744073709551608), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 1 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 2 0 8) (.lit 32), 0)] }]
@[expose] def rsI1 : List Rg := [{ al := [(.bin .add .W64 (.reg .rbx) (.reg .r8), 0)] }, { al := [(.bin .add .W64 (.reg .rbx) (.bin .add .W64 (.lit 18446744073709551608) (.reg .r8)), 0)] },
  { ro := true, al := [(.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.reg .r8)) (.lit 18446744073709551600), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 2 0 8) (.lit 32), 0)] }]
@[expose] def rsZ1 : List Rg := [{ al := [(.bin .add .W64 (.reg .rbx) (.reg .r8), 0)] }, { al := [(.reg .rbx, 0)] }]

sym_walk wO1 := run code jumpTargets [576, 585, 595] 576 (S0 rsO1)
sym_walk wI1 := run code jumpTargets [576, 585, 595] 585 (S0 rsI1)
sym_walk wZ1 := run code jumpTargets [576, 585, 595] 585 (S0 rsZ1)

/-- The registers that the loop changes. -/
@[expose] def vol1 : List Reg64 := [.rsi, .rax, .rdi, .r9, .r10, .r8]

section
variable [Host] {k : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {A0 : Abs} {m : MachineData} {lo o n : Nat} {Q : MachineState → Prop}

/-- What the loop reads all along. -/
structure Loop1 (Z : Ctx) (K : BitVec 64 → BitVec 64) (A0 : Abs) (lo o n : Nat) : Prop where
  hv : lo + n ≤ Z.N
  hb : o + n ≤ Z.NB
  src : A0.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo)
  base : A0.r .rbx = Z.b + BitVec.ofNat 64 (8 * o)
  lim : A0.r .r12 = BitVec.ofNat 64 n
  hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P
  hK : ∀ p ∈ Z.P, A0.M (.k p) = K p
  hst : Stb K (seg A0.M .v lo n)

set_option maxHeartbeats 1000000 in
/-- **One word goes down to its place.** -/
theorem inner1 (hp : Placed code k) (hY : Z.Ok) (c : Loop1 Z K A0 lo o n) {i : Nat} (hi : i < n) {L : Nat → BitVec 64} {x : BitVec 64} (hs : Srt K ((List.range i).map L)) (hL : ((List.range i).map L).Perm (seg A0.M .v lo i)) (hx : A0.M (.v (lo + i)) = x)
    (cont : ∀ A st, InsO K vol1 A0 A lo o n (i + 1) → A.r .rsi = BitVec.ofNat 64 (i + 1) → A.r .rax = BitVec.ofNat 64 (8 * (i + 1)) → Rel Z A m st.data → (i + 1 = n ∧ st.pc = Host.addrOf (k + 595) ∨ i + 1 < n ∧ st.pc = Host.addrOf (k + 576)) → Eventually (step1 Host.exe) Q st) :
    ∀ j A st, InsJ K vol1 A0 A o n i j L x → A.r .rsi = BitVec.ofNat 64 i → A.r .rax = BitVec.ofNat 64 (8 * i) → A.r .rdi = x → A.r .r9 = K x → A.r .r10 = L (j - 1) → A.r .r8 = BitVec.ofNat 64 (8 * j) → Rel Z A m st.data → st.pc = Host.addrOf (k + 585) →
      Eventually (step1 Host.exe) Q st := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro A st h e1 e2 e3 e4 e5 e6 hR hpc
  have hvs := hY.vs
  have hbs := hY.bs
  have hv := c.hv
  have hb := c.hb
  obtain ⟨j1, j2⟩ := h.hj
  have bb := (h.regs .rbx (by simp [vol1])).trans c.base
  have bl := (h.regs .r12 (by simp [vol1])).trans c.lim
  have bsz : 8 * n < 2 ^ 64 := by omega
  have inj : ∀ a b, a ≤ n → b ≤ n → (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := fun a b h1 h2 ↦ ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this, congrArg _⟩
  by_cases h1 : j = 1
  · subst h1
    refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (o + 1), .b o]) hp wZ1 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
    · simp only [rsZ1, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; omega
    · simp [rsZ1, ApAll, ApOne, Loc.Apart]
    · simp only [rsZ1, AlAll, AlOne, and_true]
      cells [Abs.ret, oi_zero, Ctx.addr, bb, e6]
      adr
    · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
      all_goals cells [Abs.ret, e6, bl, e1] at hc2
      · have e := (inj _ _ (by omega) (by omega)).mp ((BitVec.ofNat_add i 1).trans hc2)
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
        have b1 : B.r .rsi = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + 0) then x else if l = .b (o + 1) then L (1 - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inl rfl) hM hr) b1 b2 hR2 (.inl ⟨e, hs2⟩)
      · have e : i + 1 ≠ n := fun h ↦ hc2 ((BitVec.ofNat_add i 1).symm.trans ((inj _ _ (by omega) (by omega)).mpr h))
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
        have b1 : B.r .rsi = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + 0) then x else if l = .b (o + 1) then L (1 - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inl rfl) hM hr) b1 b2 hR2 (.inr ⟨by omega, hs2⟩)
      · exact absurd trivial hc2
  · have hx2 := h.lt (j - 2) (by omega)
    have hx3 := h.lt (j - 1) (by omega)
    have hxP : L (j - 2) ∈ Z.P := by
      have := hL.subset (List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), rfl⟩)
      obtain ⟨t, ht, e⟩ := List.mem_map.mp this
      rw [← e]; exact c.hP t (by have := List.mem_range.mp ht; omega)
    have kx : A.M (.k (L (j - 2))) = K (L (j - 2)) := (h.others _ (by simp)).trans (c.hK _ hxP)
    refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (o + j), .b (o + (j - 1)), .b (o + (j - 2)), .k (L (j - 2))]) hp wI1 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
    · simp only [rsI1, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; and_intros <;> first | omega | exact hxP | exact ⟨rfl, hxP⟩ | exact .inl trivial
    · simp only [rsI1, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_true, and_self]; omega
    · simp only [rsI1, AlAll, AlOne, and_true]
      cells [Abs.ret, oi_zero, Ctx.addr, bb, e6, hx2]
      refine ⟨?_, ?_, ?_⟩ <;> adr
    · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
      all_goals cells [Abs.ret, e6, bl, e1, e4, hx2, kx] at hc2
      · exact absurd (congrArg BitVec.toNat hc2) (by rw [BitVec.toNat_ofNat]; show 8 * j % 2 ^ 64 ≠ 8; omega)
      · generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
        have hM : ∀ l, B.M l = if l = .b (o + j) then L (j - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e5]
        refine ih (j - 1) (by omega) B st' (h.step hi (by omega) hc2.1 hM hr) ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
        all_goals rw [← hB]; states; cells [Abs.ret, e1, e2, e3, e4, hx2, e6, Nat.sub_sub, Nat.reduceAdd]
        adr
      · have e := (inj _ _ (by omega) (by omega)).mp ((BitVec.ofNat_add i 1).trans hc2.1)
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
        have b1 : B.r .rsi = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + (j - 1)) then x else if l = .b (o + j) then L (j - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inr (Nat.le_of_not_lt hc2.2.1)) hM hr) b1 b2 hR2 (.inl ⟨e, hs2⟩)
      · have e : i + 1 ≠ n := fun h ↦ hc2.1 ((BitVec.ofNat_add i 1).symm.trans ((inj _ _ (by omega) (by omega)).mpr h))
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
        have b1 : B.r .rsi = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + (j - 1)) then x else if l = .b (o + j) then L (j - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inr (Nat.le_of_not_lt hc2.2.1)) hM hr) b1 b2 hR2 (.inr ⟨by omega, hs2⟩)

set_option maxHeartbeats 1000000 in
/-- **The loop**: from `i` words in place to all `n`. -/
theorem loop1 (hp : Placed code k) (hY : Z.Ok) (c : Loop1 Z K A0 lo o n) (cont : ∀ A st, InsO K vol1 A0 A lo o n n → Rel Z A m st.data → st.pc = Host.addrOf (k + 595) → Eventually (step1 Host.exe) Q st) :
    ∀ u i A st, u = n - i → 0 < i → i < n → InsO K vol1 A0 A lo o n i → A.r .rsi = BitVec.ofNat 64 i → A.r .rax = BitVec.ofNat 64 (8 * i) → Rel Z A m st.data → st.pc = Host.addrOf (k + 576) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i A st hu h0 hi h e1 e2 hR hpc
  have hvs := hY.vs
  have hbs := hY.bs
  have hv := c.hv
  have hb := c.hb
  have bb := (h.regs .rbx (by simp [vol1])).trans c.base
  have bs := (h.regs .r15 (by simp [vol1])).trans c.src
  have bl := (h.regs .r12 (by simp [vol1])).trans c.lim
  have inj : ∀ a b, a ≤ n → b ≤ n → (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := fun a b h1 h2 ↦ ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this, congrArg _⟩
  have mx : A.M (.v (lo + i)) = A0.M (.v (lo + i)) := h.others _ (by simp)
  generalize hx : A0.M (.v (lo + i)) = x at mx
  have hxP : x ∈ Z.P := hx ▸ c.hP i hi
  generalize hy : A.M (.b (o + (i - 1))) = y
  have hyP : y ∈ Z.P := by
    have := h.perm.subset (List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨t, ht, e⟩ := List.mem_map.mp this
    rw [← hy, ← e]; exact c.hP t (by have := List.mem_range.mp ht; omega)
  have kx : A.M (.k x) = K x := (h.others _ (by simp)).trans (c.hK _ hxP)
  have ky : A.M (.k y) = K y := (h.others _ (by simp)).trans (c.hK _ hyP)
  have nxt : ∀ B st', InsO K vol1 A0 B lo o n (i + 1) → B.r .rsi = BitVec.ofNat 64 (i + 1) → B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) → Rel Z B m st'.data → (i + 1 = n ∧ st'.pc = Host.addrOf (k + 595) ∨ i + 1 < n ∧ st'.pc = Host.addrOf (k + 576)) → Eventually (step1 Host.exe) Q st' := by
    intro B st' h1 h2 h3 h4 h5
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact cont B st' (by rw [h5] at h1; exact h1) h4 h6
    · exact ih _ (by omega) (i + 1) B st' rfl (by omega) h5 h1 h2 h3 h4 h6
  have push : ∀ B : Abs, (K y).toNat ≤ (K x).toNat → (∀ l, B.M l = if l = .b (o + i) then x else A.M l) → (∀ r, r ∉ vol1 → B.r r = A.r r) → InsO K vol1 A0 B lo o n (i + 1) := by
    intro B hk hM hr
    have es : seg A0.M .v lo (i + 1) = seg A0.M .v lo i ++ [x] := by rw [seg_add, ← hx]; rfl
    have hst : Stb K (seg A0.M .v lo (i + 1)) := by have := c.hst; rw [show n = i + 1 + (n - (i + 1)) by omega, seg_add] at this; exact (List.pairwise_append.mp this).1
    rw [es] at hst
    have ne : ∀ a b : Nat, a ≠ b → Loc.b (o + a) ≠ .b (o + b) := fun a b h e ↦ by simp only [Loc.b.injEq] at e; omega
    obtain ⟨r1, r2⟩ := ins_done (F := fun t ↦ B.M (.b (o + t))) (L := fun t ↦ A.M (.b (o + t))) (x := x) (p := i) h.srt (fun t ht ↦ (List.pairwise_append.mp hst).2.2 _ (h.perm.subset (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)) _ (List.mem_singleton_self _))
      (Nat.le_refl _) (fun t h3 h4 ↦ by omega) (.inr (by rw [hy]; exact hk)) (fun t ht ↦ by simp only [hM]; rw [ite_eq_right (ne _ _ (by omega))]) (by show B.M _ = _; rw [hM, ite_eq_left rfl]) fun t h3 h4 ↦ by omega
    exact ⟨r1, by rw [es]; exact r2.trans (h.perm.append_right _), fun l hl ↦ by rw [hM, ite_eq_right (hl i hi), h.others l hl], fun r h3 ↦ (hr r h3).trans (h.regs r h3)⟩
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (o + i), .v (lo + i), .b (o + (i - 1)), .k x, .k y]) hp wO1 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsO1, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; and_intros <;> first | omega | exact hxP | exact hyP | exact ⟨rfl, hxP⟩ | exact ⟨rfl, hyP⟩ | exact .inl trivial
  · simp only [rsO1, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.false_eq_true, ↓reduceIte, and_true, true_and]; omega
  · simp only [rsO1, AlAll, AlOne, and_true]
    cells [Abs.ret, oi_zero, Ctx.addr, bb, bs, e1, mx, hy]
    refine ⟨?_, ?_, ?_⟩ <;> adr
  · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals cells [Abs.ret, bl, e1, mx, hy, kx, ky] at hc2
    · have e := (inj _ _ (by omega) (by omega)).mp ((BitVec.ofNat_add i 1).trans hc2.1)
      generalize hB : next _ _ _ = B at hR2
      have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
      have b1 : B.r .rsi = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
      have b2 : B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
      exact nxt B st' (push B (Nat.le_of_not_lt hc2.2) (fun l ↦ by rw [← hB]; states; cells [Abs.ret, mx]) hr) b1 b2 hR2 (.inl ⟨e, hs2⟩)
    · have e : i + 1 ≠ n := fun h ↦ hc2.1 ((BitVec.ofNat_add i 1).symm.trans ((inj _ _ (by omega) (by omega)).mpr h))
      generalize hB : next _ _ _ = B at hR2
      have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
      have b1 : B.r .rsi = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
      have b2 : B.r .rax = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
      exact nxt B st' (push B (Nat.le_of_not_lt hc2.2) (fun l ↦ by rw [← hB]; states; cells [Abs.ret, mx]) hr) b1 b2 hR2 (.inr ⟨by omega, hs2⟩)
    · generalize hB : next _ _ _ = B at hR2
      have hM : ∀ l, B.M l = if l = .b (o + i) then x else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, mx]
      have hr : ∀ r, r ∉ vol1 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol1]) hr
      refine inner1 hp hY c hi (L := fun t ↦ A.M (.b (o + t))) h.srt h.perm hx nxt i B st' ⟨⟨h0, Nat.le_refl _⟩, fun t h3 h4 ↦ ?_, fun t ht ↦ ?_, fun t h3 h4 ↦ by omega, fun l hl ↦ ?_, fun r h3 ↦ (hr r h3).trans (h.regs r h3)⟩ ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
      · rw [show t = i - 1 by omega, hy]; exact hc2
      · rw [hM, ite_eq_right (by simp only [Loc.b.injEq]; omega)]
      · rw [hM, ite_eq_right (hl i hi), h.others l hl]
      all_goals rw [← hB]; states; cells [Abs.ret, e1, e2, mx, hy, kx]
end

/-! ## The loop for the second half -/

@[expose] def rsO2 : List Rg := [{ al := [(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rcx) (.lit 8)), 0)] }, { ro := true, al := [(.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rcx) (.lit 8)), 0)] },
  { ro := true, al := [(.bin .add .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rcx) (.lit 8))) (.lit 18446744073709551608), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 1 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 2 0 8) (.lit 32), 0)] }]
@[expose] def rsI2 : List Rg := [{ al := [(.bin .add .W64 (.reg .rax) (.reg .r9), 0)] }, { al := [(.bin .add .W64 (.reg .rax) (.bin .add .W64 (.lit 18446744073709551608) (.reg .r9)), 0)] },
  { ro := true, al := [(.bin .add .W64 (.bin .add .W64 (.reg .rax) (.reg .r9)) (.lit 18446744073709551600), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 2 0 8) (.lit 32), 0)] }]
@[expose] def rsZ2 : List Rg := [{ al := [(.bin .add .W64 (.reg .rax) (.reg .r9), 0)] }, { al := [(.reg .rax, 0)] }]

sym_walk wO2 := run code jumpTargets [612, 621, 631] 612 (S0 rsO2)
sym_walk wI2 := run code jumpTargets [612, 621, 631] 621 (S0 rsI2)
sym_walk wZ2 := run code jumpTargets [612, 621, 631] 621 (S0 rsZ2)

/-- The registers that the loop changes. -/
@[expose] def vol2 : List Reg64 := [.rcx, .rdi, .r8, .r10, .r11, .r9]

section
variable [Host] {k : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {A0 : Abs} {m : MachineData} {lo o n : Nat} {Q : MachineState → Prop}

/-- What the loop reads all along. -/
structure Loop2 (Z : Ctx) (K : BitVec 64 → BitVec 64) (A0 : Abs) (lo o n : Nat) : Prop where
  hv : lo + n ≤ Z.N
  hb : o + n ≤ Z.NB
  src : A0.r .rsi = Z.v + BitVec.ofNat 64 (8 * lo)
  base : A0.r .rax = Z.b + BitVec.ofNat 64 (8 * o)
  lim : A0.r .rdx = BitVec.ofNat 64 n
  hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P
  hK : ∀ p ∈ Z.P, A0.M (.k p) = K p
  hst : Stb K (seg A0.M .v lo n)

set_option maxHeartbeats 1000000 in
/-- **One word goes down to its place.** -/
theorem inner2 (hp : Placed code k) (hY : Z.Ok) (c : Loop2 Z K A0 lo o n) {i : Nat} (hi : i < n) {L : Nat → BitVec 64} {x : BitVec 64} (hs : Srt K ((List.range i).map L)) (hL : ((List.range i).map L).Perm (seg A0.M .v lo i)) (hx : A0.M (.v (lo + i)) = x)
    (cont : ∀ A st, InsO K vol2 A0 A lo o n (i + 1) → A.r .rcx = BitVec.ofNat 64 (i + 1) → A.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) → Rel Z A m st.data → (i + 1 = n ∧ st.pc = Host.addrOf (k + 631) ∨ i + 1 < n ∧ st.pc = Host.addrOf (k + 612)) → Eventually (step1 Host.exe) Q st) :
    ∀ j A st, InsJ K vol2 A0 A o n i j L x → A.r .rcx = BitVec.ofNat 64 i → A.r .rdi = BitVec.ofNat 64 (8 * i) → A.r .r8 = x → A.r .r10 = K x → A.r .r11 = L (j - 1) → A.r .r9 = BitVec.ofNat 64 (8 * j) → Rel Z A m st.data → st.pc = Host.addrOf (k + 621) →
      Eventually (step1 Host.exe) Q st := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro A st h e1 e2 e3 e4 e5 e6 hR hpc
  have hvs := hY.vs
  have hbs := hY.bs
  have hv := c.hv
  have hb := c.hb
  obtain ⟨j1, j2⟩ := h.hj
  have bb := (h.regs .rax (by simp [vol2])).trans c.base
  have bl := (h.regs .rdx (by simp [vol2])).trans c.lim
  have bsz : 8 * n < 2 ^ 64 := by omega
  have inj : ∀ a b, a ≤ n → b ≤ n → (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := fun a b h1 h2 ↦ ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this, congrArg _⟩
  by_cases h1 : j = 1
  · subst h1
    refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (o + 1), .b o]) hp wZ2 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
    · simp only [rsZ2, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; omega
    · simp [rsZ2, ApAll, ApOne, Loc.Apart]
    · simp only [rsZ2, AlAll, AlOne, and_true]
      cells [Abs.ret, oi_zero, Ctx.addr, bb, e6]
      adr
    · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
      all_goals cells [Abs.ret, e6, bl, e1] at hc2
      · have e := (inj _ _ (by omega) (by omega)).mp ((BitVec.ofNat_add i 1).trans hc2)
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
        have b1 : B.r .rcx = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + 0) then x else if l = .b (o + 1) then L (1 - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inl rfl) hM hr) b1 b2 hR2 (.inl ⟨e, hs2⟩)
      · have e : i + 1 ≠ n := fun h ↦ hc2 ((BitVec.ofNat_add i 1).symm.trans ((inj _ _ (by omega) (by omega)).mpr h))
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
        have b1 : B.r .rcx = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + 0) then x else if l = .b (o + 1) then L (1 - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inl rfl) hM hr) b1 b2 hR2 (.inr ⟨by omega, hs2⟩)
      · exact absurd trivial hc2
  · have hx2 := h.lt (j - 2) (by omega)
    have hx3 := h.lt (j - 1) (by omega)
    have hxP : L (j - 2) ∈ Z.P := by
      have := hL.subset (List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), rfl⟩)
      obtain ⟨t, ht, e⟩ := List.mem_map.mp this
      rw [← e]; exact c.hP t (by have := List.mem_range.mp ht; omega)
    have kx : A.M (.k (L (j - 2))) = K (L (j - 2)) := (h.others _ (by simp)).trans (c.hK _ hxP)
    refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (o + j), .b (o + (j - 1)), .b (o + (j - 2)), .k (L (j - 2))]) hp wI2 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
    · simp only [rsI2, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; and_intros <;> first | omega | exact hxP | exact ⟨rfl, hxP⟩ | exact .inl trivial
    · simp only [rsI2, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_true, and_self]; omega
    · simp only [rsI2, AlAll, AlOne, and_true]
      cells [Abs.ret, oi_zero, Ctx.addr, bb, e6, hx2]
      refine ⟨?_, ?_, ?_⟩ <;> adr
    · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
      all_goals cells [Abs.ret, e6, bl, e1, e4, hx2, kx] at hc2
      · exact absurd (congrArg BitVec.toNat hc2) (by rw [BitVec.toNat_ofNat]; show 8 * j % 2 ^ 64 ≠ 8; omega)
      · generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
        have hM : ∀ l, B.M l = if l = .b (o + j) then L (j - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e5]
        refine ih (j - 1) (by omega) B st' (h.step hi (by omega) hc2.1 hM hr) ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
        all_goals rw [← hB]; states; cells [Abs.ret, e1, e2, e3, e4, hx2, e6, Nat.sub_sub, Nat.reduceAdd]
        adr
      · have e := (inj _ _ (by omega) (by omega)).mp ((BitVec.ofNat_add i 1).trans hc2.1)
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
        have b1 : B.r .rcx = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + (j - 1)) then x else if l = .b (o + j) then L (j - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inr (Nat.le_of_not_lt hc2.2.1)) hM hr) b1 b2 hR2 (.inl ⟨e, hs2⟩)
      · have e : i + 1 ≠ n := fun h ↦ hc2.1 ((BitVec.ofNat_add i 1).symm.trans ((inj _ _ (by omega) (by omega)).mpr h))
        generalize hB : next _ _ _ = B at hR2
        have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
        have b1 : B.r .rcx = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
        have b2 : B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
        have hM : ∀ l, B.M l = if l = .b (o + (j - 1)) then x else if l = .b (o + j) then L (j - 1) else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, e3, e5]
        exact cont B st' (h.done hi c.hst hs hL hx rfl (.inr (Nat.le_of_not_lt hc2.2.1)) hM hr) b1 b2 hR2 (.inr ⟨by omega, hs2⟩)

set_option maxHeartbeats 1000000 in
/-- **The loop**: from `i` words in place to all `n`. -/
theorem loop2 (hp : Placed code k) (hY : Z.Ok) (c : Loop2 Z K A0 lo o n) (cont : ∀ A st, InsO K vol2 A0 A lo o n n → Rel Z A m st.data → st.pc = Host.addrOf (k + 631) → Eventually (step1 Host.exe) Q st) :
    ∀ u i A st, u = n - i → 0 < i → i < n → InsO K vol2 A0 A lo o n i → A.r .rcx = BitVec.ofNat 64 i → A.r .rdi = BitVec.ofNat 64 (8 * i) → Rel Z A m st.data → st.pc = Host.addrOf (k + 612) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i A st hu h0 hi h e1 e2 hR hpc
  have hvs := hY.vs
  have hbs := hY.bs
  have hv := c.hv
  have hb := c.hb
  have bb := (h.regs .rax (by simp [vol2])).trans c.base
  have bs := (h.regs .rsi (by simp [vol2])).trans c.src
  have bl := (h.regs .rdx (by simp [vol2])).trans c.lim
  have inj : ∀ a b, a ≤ n → b ≤ n → (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := fun a b h1 h2 ↦ ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this, congrArg _⟩
  have mx : A.M (.v (lo + i)) = A0.M (.v (lo + i)) := h.others _ (by simp)
  generalize hx : A0.M (.v (lo + i)) = x at mx
  have hxP : x ∈ Z.P := hx ▸ c.hP i hi
  generalize hy : A.M (.b (o + (i - 1))) = y
  have hyP : y ∈ Z.P := by
    have := h.perm.subset (List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨t, ht, e⟩ := List.mem_map.mp this
    rw [← hy, ← e]; exact c.hP t (by have := List.mem_range.mp ht; omega)
  have kx : A.M (.k x) = K x := (h.others _ (by simp)).trans (c.hK _ hxP)
  have ky : A.M (.k y) = K y := (h.others _ (by simp)).trans (c.hK _ hyP)
  have nxt : ∀ B st', InsO K vol2 A0 B lo o n (i + 1) → B.r .rcx = BitVec.ofNat 64 (i + 1) → B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) → Rel Z B m st'.data → (i + 1 = n ∧ st'.pc = Host.addrOf (k + 631) ∨ i + 1 < n ∧ st'.pc = Host.addrOf (k + 612)) → Eventually (step1 Host.exe) Q st' := by
    intro B st' h1 h2 h3 h4 h5
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact cont B st' (by rw [h5] at h1; exact h1) h4 h6
    · exact ih _ (by omega) (i + 1) B st' rfl (by omega) h5 h1 h2 h3 h4 h6
  have push : ∀ B : Abs, (K y).toNat ≤ (K x).toNat → (∀ l, B.M l = if l = .b (o + i) then x else A.M l) → (∀ r, r ∉ vol2 → B.r r = A.r r) → InsO K vol2 A0 B lo o n (i + 1) := by
    intro B hk hM hr
    have es : seg A0.M .v lo (i + 1) = seg A0.M .v lo i ++ [x] := by rw [seg_add, ← hx]; rfl
    have hst : Stb K (seg A0.M .v lo (i + 1)) := by have := c.hst; rw [show n = i + 1 + (n - (i + 1)) by omega, seg_add] at this; exact (List.pairwise_append.mp this).1
    rw [es] at hst
    have ne : ∀ a b : Nat, a ≠ b → Loc.b (o + a) ≠ .b (o + b) := fun a b h e ↦ by simp only [Loc.b.injEq] at e; omega
    obtain ⟨r1, r2⟩ := ins_done (F := fun t ↦ B.M (.b (o + t))) (L := fun t ↦ A.M (.b (o + t))) (x := x) (p := i) h.srt (fun t ht ↦ (List.pairwise_append.mp hst).2.2 _ (h.perm.subset (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)) _ (List.mem_singleton_self _))
      (Nat.le_refl _) (fun t h3 h4 ↦ by omega) (.inr (by rw [hy]; exact hk)) (fun t ht ↦ by simp only [hM]; rw [ite_eq_right (ne _ _ (by omega))]) (by show B.M _ = _; rw [hM, ite_eq_left rfl]) fun t h3 h4 ↦ by omega
    exact ⟨r1, by rw [es]; exact r2.trans (h.perm.append_right _), fun l hl ↦ by rw [hM, ite_eq_right (hl i hi), h.others l hl], fun r h3 ↦ (hr r h3).trans (h.regs r h3)⟩
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (o + i), .v (lo + i), .b (o + (i - 1)), .k x, .k y]) hp wO2 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsO2, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; and_intros <;> first | omega | exact hxP | exact hyP | exact ⟨rfl, hxP⟩ | exact ⟨rfl, hyP⟩ | exact .inl trivial
  · simp only [rsO2, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.false_eq_true, ↓reduceIte, and_true, true_and]; omega
  · simp only [rsO2, AlAll, AlOne, and_true]
    cells [Abs.ret, oi_zero, Ctx.addr, bb, bs, e1, mx, hy]
    refine ⟨?_, ?_, ?_⟩ <;> adr
  · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals cells [Abs.ret, bl, e1, mx, hy, kx, ky] at hc2
    · have e := (inj _ _ (by omega) (by omega)).mp ((BitVec.ofNat_add i 1).trans hc2.1)
      generalize hB : next _ _ _ = B at hR2
      have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
      have b1 : B.r .rcx = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
      have b2 : B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
      exact nxt B st' (push B (Nat.le_of_not_lt hc2.2) (fun l ↦ by rw [← hB]; states; cells [Abs.ret, mx]) hr) b1 b2 hR2 (.inl ⟨e, hs2⟩)
    · have e : i + 1 ≠ n := fun h ↦ hc2.1 ((BitVec.ofNat_add i 1).symm.trans ((inj _ _ (by omega) (by omega)).mpr h))
      generalize hB : next _ _ _ = B at hR2
      have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
      have b1 : B.r .rcx = BitVec.ofNat 64 (i + 1) := by rw [← hB]; states; cells [Abs.ret, e1]; adr
      have b2 : B.r .rdi = BitVec.ofNat 64 (8 * (i + 1)) := by rw [← hB]; states; cells [Abs.ret, e2]; adr
      exact nxt B st' (push B (Nat.le_of_not_lt hc2.2) (fun l ↦ by rw [← hB]; states; cells [Abs.ret, mx]) hr) b1 b2 hR2 (.inr ⟨by omega, hs2⟩)
    · generalize hB : next _ _ _ = B at hR2
      have hM : ∀ l, B.M l = if l = .b (o + i) then x else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret, mx]
      have hr : ∀ r, r ∉ vol2 → B.r r = A.r r := fun r hr ↦ by rw [← hB]; states; cases r <;> first | (cells [Abs.ret]; done) | exact absurd (by simp [vol2]) hr
      refine inner2 hp hY c hi (L := fun t ↦ A.M (.b (o + t))) h.srt h.perm hx nxt i B st' ⟨⟨h0, Nat.le_refl _⟩, fun t h3 h4 ↦ ?_, fun t ht ↦ ?_, fun t h3 h4 ↦ by omega, fun l hl ↦ ?_, fun r h3 ↦ (hr r h3).trans (h.regs r h3)⟩ ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
      · rw [show t = i - 1 by omega, hy]; exact hc2
      · rw [hM, ite_eq_right (by simp only [Loc.b.injEq]; omega)]
      · rw [hM, ite_eq_right (hl i hi), h.others l hl]
      all_goals rw [← hB]; states; cells [Abs.ret, e1, e2, mx, hy, kx]
end

end

#guard_axioms loop1
#guard_axioms loop2

end ProverAsm.Bus.X64.Sort.SmallB
