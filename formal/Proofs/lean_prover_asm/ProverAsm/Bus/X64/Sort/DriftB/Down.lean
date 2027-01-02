module

public import ProverAsm.Bus.X64.Sort.DriftB.Up
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04

import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the merge from the back

The left run `l` is in the slice from word `lo` on, the right run `r` in the scratch; the loop (directive 360) writes their merge from its end. `down_loop`: it comes to the copy of what is left of `r` (247) with the merge's elements from
`a + c` on in place.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

public section

@[expose] def rsD : List Rg := [{ ro := true, al := [(.bin .add .W64 (.reg .rdx) (.lit 18446744073709551608), 0)] }, { ro := true, al := [(.bin .add .W64 (.reg .r14) (.lit 18446744073709551608), 0)] },
  { ro := true, al := [(.bin .add .W64 (.load 0 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 1 0 8) (.lit 32), 0)] }, { al := [(.reg .rax, 0)] }]

sym_walk wDn := run code jumpTargets [360, 247] 360 (S0 rsD)

/-- **The merge from the back**, `a` elements of the left run and `c` of the right one left. -/
structure Down (Y : Ctx) (K : BitVec 64 → BitVec 64) (lo : Nat) (l r : List (BitVec 64)) (A0 A : Abs) (a c : Nat) : Prop where
  ha : a ≤ l.length
  hc : c ≤ r.length
  rdx : A.r .rdx = Y.b + BitVec.ofNat 64 (8 * c)
  r10 : A.r .r10 = Y.b
  left : ∀ i (h : i < l.length), i < a → A.M (.v (lo + i)) = l[i]
  right : ∀ i (h : i < r.length), A.M (.b i) = r[i]
  done : ∀ i (_ : a + c ≤ i) (h : i < (l.merge r (le K)).length), A.M (.v (lo + i)) = (l.merge r (le K))[i]
  rest : (l.merge r (le K)).take (a + c) = (l.take a).merge (r.take c) (le K)
  out : ∀ i, i < lo ∨ lo + l.length + r.length ≤ i → A.M (.v i) = A0.M (.v i)
  others : ∀ p, (∀ i, p ≠ .v i) → A.M p = A0.M p
  rsp : ∀ r ∈ keepR, A.r r = A0.r r

/-- **One element written.** -/
theorem Down.step {Y : Ctx} {K : BitVec 64 → BitVec 64} {lo : Nat} {l r : List (BitVec 64)} {A0 A A' : Abs} {a c a' c' : Nat} {w : BitVec 64} (h : Down Y K lo l r A0 A a c) (hn : a + c = a' + c' + 1) (ha' : a' ≤ a) (hc' : c' ≤ c)
    (hM : ∀ p, A'.M p = if p = .v (lo + a' + c') then w else A.M p) (hw : ∀ h : a + c - 1 < (l.merge r (le K)).length, (l.merge r (le K))[a + c - 1] = w) (hrest : (l.merge r (le K)).take (a + c - 1) = (l.take a').merge (r.take c') (le K))
    (e1 : A'.r .rdx = Y.b + BitVec.ofNat 64 (8 * c')) (e2 : A'.r .r10 = A.r .r10) (e4 : ∀ r ∈ keepR, A'.r r = A.r r) : Down Y K lo l r A0 A' a' c' where
  ha := Nat.le_trans ha' h.ha
  hc := Nat.le_trans hc' h.hc
  rdx := e1
  r10 := e2.trans h.r10
  left i hi hia := by rw [hM, ite_eq_right (by simp only [Loc.v.injEq]; omega)]; exact h.left i hi (by omega)
  right i hi := by rw [hM, ite_eq_right (by simp)]; exact h.right i hi
  done i hi hl := by
    rw [hM]
    by_cases e : i = a + c - 1
    · subst e; rw [ite_eq_left (by simp only [Loc.v.injEq]; omega), hw]
    · rw [ite_eq_right (by simp only [Loc.v.injEq]; omega)]; exact h.done i (by omega) hl
  rest := by rw [show a' + c' = a + c - 1 by omega]; exact hrest
  out i hi := by have := h.hc; have := h.ha; rw [hM, ite_eq_right (by simp only [Loc.v.injEq]; omega)]; exact h.out i hi
  others p hp := by rw [hM, ite_eq_right (hp _)]; exact h.others p hp
  rsp r hr := (e4 r hr).trans (h.rsp r hr)

theorem le_trans' (K : BitVec 64 → BitVec 64) : ∀ x y z, le K x y → le K y z → le K x z := fun x y z h1 h2 ↦ by simp only [le, decide_eq_true_eq] at *; omega
theorem le_total' (K : BitVec 64 → BitVec 64) : ∀ x y, le K x y || le K y x := fun x y ↦ by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega

variable [Host] {k : Nat} {Y : Ctx} {K : BitVec 64 → BitVec 64} {lo : Nat} {l r : List (BitVec 64)} {A0 : Abs} {m0 : MachineData} {R : MachineState → Prop}

set_option maxHeartbeats 1000000 in
theorem down_loop (hp : Placed code k) (hY : Y.Ok) (hlo : lo + l.length + r.length ≤ Y.N) (hb : r.length ≤ Y.NB) (hl : ∀ x ∈ l, x ∈ Y.P) (hr : ∀ x ∈ r, x ∈ Y.P) (hK : ∀ p, A0.M (.k p) = K p)
    (sl : l.Pairwise (le K · ·)) (sr : r.Pairwise (le K · ·))
    (cont : ∀ A st a c, Down Y K lo l r A0 A a c → a = 0 ∨ c = 0 → A.r .r13 = Y.v + BitVec.ofNat 64 (8 * (lo + a)) → A.r .rsi = Y.b → Rel Y A m0 st.data → st.pc = Host.addrOf (k + 247) → Eventually (step1 Host.exe) R st) :
    ∀ n A st a c, n = a + c → 0 < a → 0 < c → Down Y K lo l r A0 A a c → A.r .r14 = Y.v + BitVec.ofNat 64 (8 * (lo + a)) → A.r .r13 = Y.v + BitVec.ofNat 64 (8 * lo) → A.r .rax = Y.v + BitVec.ofNat 64 (8 * (lo + a + c - 1)) →
      Rel Y A m0 st.data → st.pc = Host.addrOf (k + 360) → Eventually (step1 Host.exe) R st := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro A st a c hn ha hc h h14 h13 hax hR hpc
  have hvw := hY.vw
  have hbw := hY.bw
  unfold NoWrap at hvw hbw
  have hal := h.ha
  have hcl := h.hc
  have hx := h.right (c - 1) (by omega)
  have hy := h.left (a - 1) (by omega) (by omega)
  have hkx : A.M (.k r[c - 1]) = K r[c - 1] := (h.others _ fun _ ↦ by simp).trans (hK _)
  have hky : A.M (.k l[a - 1]) = K l[a - 1] := (h.others _ fun _ ↦ by simp).trans (hK _)
  have hR' : Rel Y { A with x := (Host.addrOf (k + 0)).toBitVec } m0 st.data := ⟨hR.regs, hR.mem, hR.df, hR.same, hR.kept⟩
  have hlen : (l.merge r (le K)).length = l.length + r.length := by rw [List.length_merge]
  obtain ⟨hM1, hM2, hM3⟩ := ProverAsm.Model.Sort.merge_back (le := le K) (M := l.merge r (le K)) (j := a + c) (le_trans' K) (le_total' K) sl sr (by omega) h.rest ha hal hc hcl
  have h10 := h.r10
  refine go (ri := 0) (ls := [.b (c - 1), .v (lo + (a - 1)), .k r[c - 1], .k l[a - 1], .v (lo + a + c - 1)]) hp wDn (by decide +kernel) hY rfl hR' hpc ?_ ?_ ?_ ?_
  · simp only [rsD, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one]
    exact ⟨by omega, by omega, hr _ (List.getElem_mem _), hl _ (List.getElem_mem _), by omega⟩
  · simp [rsD, ApAll, ApOne, Loc.Apart]
    omega
  · simp only [rsD, AlAll, AlOne, and_true]
    cells [hx, hy]
    simp only [Ctx.addr, h14, h.rdx, hax, oi_zero, and_true]
    exact ⟨by adr, by adr⟩
  · have next_dn : ∀ A', A'.r .r10 = A.r .r10 → (∀ r ∈ keepR, A'.r r = A.r r) → (∀ p, A'.M p = if p = .v (lo + a + c - 1) then (if (K r[c - 1]).toNat < (K l[a - 1]).toNat then l[a - 1] else r[c - 1]) else A.M p) →
        A'.r .rdx = A.r .rdx - BitVec.ofNat 64 (8 * if (K r[c - 1]).toNat < (K l[a - 1]).toNat then 0 else 1) →
        Down Y K lo l r A0 A' (if (K r[c - 1]).toNat < (K l[a - 1]).toNat then a - 1 else a) (if (K r[c - 1]).toNat < (K l[a - 1]).toNat then c else c - 1) := by
      intro A' e3 e4 eM e1
      have hle : le K l[a - 1] r[c - 1] = decide ¬(K r[c - 1]).toNat < (K l[a - 1]).toNat := by simp [le]
      rw [hle] at hM2 hM3
      by_cases hk : (K r[c - 1]).toNat < (K l[a - 1]).toNat
      · simp only [hk, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hM2 hM3 eM e1 ⊢
        exact h.step (by omega) (by omega) (by omega) (fun p ↦ by rw [eM, show lo + a + c - 1 = lo + (a - 1) + c by omega]) (fun _ ↦ hM2) hM3 (by rw [e1, h.rdx]; adr) e3 e4
      · simp only [hk, not_false_eq_true, decide_true, ↓reduceIte] at hM2 hM3 eM e1 ⊢
        exact h.step (by omega) (by omega) (by omega) (fun p ↦ by rw [eM, show lo + a + c - 1 = lo + a + (c - 1) by omega]) (fun _ ↦ hM2) hM3 (by rw [e1, h.rdx]; adr) e3 e4
    refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals
      generalize hB : next _ _ _ = B at hR2
      have up := next_dn B (by vals hB []) (by simp only [keepR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> vals hB []) (fun p ↦ by rw [← hB]; states; cells [hx, hy, hkx, hky]) (by vals hB [hx, hy, hkx, hky])
      simp only [StopA] at hs2
      cells [hx, hy, hkx, hky, h.rdx, h14, h13, h10] at hc2
      by_cases hk : (K r[c - 1]).toNat < (K l[a - 1]).toNat <;> simp only [hk, ↓reduceIte] at up hc2
    all_goals first
      | exact cont B st' _ _ up (.inl (by idx hc2)) (by vals hB [hx, hy, hkx, hky, hk, h14]) (by vals hB [h10]) hR2 hs2
      | (obtain ⟨hc2, hc3⟩ := hc2
         first
         | exact cont B st' _ _ up (.inr (by idx hc2)) (by vals hB [hx, hy, hkx, hky, hk, h14]) (by vals hB [h10]) hR2 hs2
         | exact ih _ (by omega) B st' _ _ rfl (by ndx hc3) (by ndx hc2) up (by vals hB [hx, hy, hkx, hky, hk, h14]) (by vals hB [h13]) (by vals hB [hax]) hR2 hs2)

end

#guard_axioms down_loop

end ProverAsm.Bus.X64.Sort.DriftB
