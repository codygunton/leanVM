module

public import ProverAsm.Bus.X64.Sort.Cells.Tac
public import ProverAsm.Model.Sort.Merge
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04

import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the merge from the front

The left run `l` is in the scratch, the right run `r` in the slice from word `lo + l.length` on; the loop (directive 385) writes their merge from word `lo` on. `up_loop`: it comes to the copy of what is left of `l` (247) with the merge's first
`a + c` elements in place.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

public section

/-- The registers that a merge leaves alone. -/
@[expose] def keepR : List Reg64 := [.rsp, .r12, .r15, .rbp]

/-- The order by the keys `K`. -/
@[expose] def le (K : BitVec 64 → BitVec 64) (x y : BitVec 64) : Bool := decide ((K x).toNat ≤ (K y).toNat)

@[expose] def rsU : List Rg := [{ ro := true, al := [(.reg .r14, 0)] }, { ro := true, al := [(.reg .rsi, 0)] }, { ro := true, al := [(.bin .add .W64 (.load 0 0 8) (.lit 32), 0)] },
  { ro := true, al := [(.bin .add .W64 (.load 1 0 8) (.lit 32), 0)] }, { al := [(.reg .r13, 0)] }]

sym_walk wUp := run code jumpTargets [385, 247] 385 (S0 rsU)

/-- **The merge from the front**, `a` elements of the left run and `c` of the right one taken. -/
structure Up (Y : Ctx) (K : BitVec 64 → BitVec 64) (lo : Nat) (l r : List (BitVec 64)) (A0 A : Abs) (a c : Nat) : Prop where
  ha : a ≤ l.length
  hc : c ≤ r.length
  rsi : A.r .rsi = Y.b + BitVec.ofNat 64 (8 * a)
  r13 : A.r .r13 = Y.v + BitVec.ofNat 64 (8 * (lo + a + c))
  rdx : A.r .rdx = Y.b + BitVec.ofNat 64 (8 * l.length)
  left : ∀ i (h : i < l.length), A.M (.b i) = l[i]
  right : ∀ i (h : i < r.length), c ≤ i → A.M (.v (lo + l.length + i)) = r[i]
  done : ∀ i (_ : i < a + c) (h : i < (l.merge r (le K)).length), A.M (.v (lo + i)) = (l.merge r (le K))[i]
  rest : (l.merge r (le K)).drop (a + c) = (l.drop a).merge (r.drop c) (le K)
  out : ∀ i, i < lo ∨ lo + l.length + r.length ≤ i → A.M (.v i) = A0.M (.v i)
  others : ∀ p, (∀ i, p ≠ .v i) → A.M p = A0.M p
  rsp : ∀ r ∈ keepR, A.r r = A0.r r

/-- **One element written.** -/
theorem Up.step {Y : Ctx} {K : BitVec 64 → BitVec 64} {lo : Nat} {l r : List (BitVec 64)} {A0 A A' : Abs} {a c a' c' : Nat} {w : BitVec 64} (h : Up Y K lo l r A0 A a c) (hn : a + c + 1 = a' + c') (ha' : a' ≤ l.length) (hc' : c ≤ c' ∧ c' ≤ r.length)
    (hM : ∀ p, A'.M p = if p = .v (lo + a + c) then w else A.M p) (hw : ∀ h : a + c < (l.merge r (le K)).length, (l.merge r (le K))[a + c] = w) (hrest : (l.merge r (le K)).drop (a + c + 1) = (l.drop a').merge (r.drop c') (le K))
    (e1 : A'.r .rsi = Y.b + BitVec.ofNat 64 (8 * a')) (e2 : A'.r .r13 = Y.v + BitVec.ofNat 64 (8 * (lo + a' + c'))) (e3 : A'.r .rdx = A.r .rdx) (e4 : ∀ r ∈ keepR, A'.r r = A.r r) : Up Y K lo l r A0 A' a' c' where
  ha := ha'
  hc := hc'.2
  rsi := e1
  r13 := e2
  rdx := e3.trans h.rdx
  left i hi := by rw [hM, ite_eq_right (by simp)]; exact h.left i hi
  right i hi hci := by rw [hM, ite_eq_right (by simp only [Loc.v.injEq]; omega)]; exact h.right i hi (by omega)
  done i hi hl := by
    rw [hM]
    by_cases e : i = a + c
    · subst e; rw [ite_eq_left (by rw [Nat.add_assoc]), hw]
    · rw [ite_eq_right (by simp only [Loc.v.injEq]; omega)]; exact h.done i (by omega) hl
  rest := by rw [← hn]; exact hrest
  out i hi := by have := h.hc; rw [hM, ite_eq_right (by simp only [Loc.v.injEq]; omega)]; exact h.out i hi
  others p hp := by rw [hM, ite_eq_right (hp _)]; exact h.others p hp
  rsp r hr := (e4 r hr).trans (h.rsp r hr)

variable [Host] {k : Nat} {Y : Ctx} {K : BitVec 64 → BitVec 64} {lo : Nat} {l r : List (BitVec 64)} {A0 : Abs} {m0 : MachineData} {R : MachineState → Prop}

theorem up_loop (hp : Placed code k) (hY : Y.Ok) (hlo : lo + l.length + r.length ≤ Y.N) (hb : l.length ≤ Y.NB) (hl : ∀ x ∈ l, x ∈ Y.P) (hr : ∀ x ∈ r, x ∈ Y.P) (hK : ∀ p, A0.M (.k p) = K p)
    (cont : ∀ A st a c, Up Y K lo l r A0 A a c → a = l.length ∨ c = r.length → Rel Y A m0 st.data → st.pc = Host.addrOf (k + 247) → Eventually (step1 Host.exe) R st) :
    ∀ n A st a c, n = l.length + r.length - (a + c) → a < l.length → c < r.length → Up Y K lo l r A0 A a c → A.r .r14 = Y.v + BitVec.ofNat 64 (8 * (lo + l.length + c)) → A.r .r10 = Y.v + BitVec.ofNat 64 (8 * (lo + l.length + r.length)) →
      Rel Y A m0 st.data → st.pc = Host.addrOf (k + 385) → Eventually (step1 Host.exe) R st := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro A st a c hn ha hc h h14 h10 hR hpc
  have hvw := hY.vw
  have hbw := hY.bw
  unfold NoWrap at hvw hbw
  have hx := h.right c hc (Nat.le_refl _)
  have hy := h.left a ha
  have hkx : A.M (.k r[c]) = K r[c] := (h.others _ fun _ ↦ by simp).trans (hK _)
  have hky : A.M (.k l[a]) = K l[a] := (h.others _ fun _ ↦ by simp).trans (hK _)
  have hR' : Rel Y { A with x := (Host.addrOf (k + 0)).toBitVec } m0 st.data := ⟨hR.regs, hR.mem, hR.df, hR.same, hR.kept⟩
  obtain ⟨hM1, hM2, hM3⟩ := ProverAsm.Model.Sort.merge_front (le := le K) (M := l.merge r (le K)) (i := a + c) h.rest ha hc
  refine go (ri := 0) (ls := [.v (lo + l.length + c), .b a, .k r[c], .k l[a], .v (lo + a + c)]) hp wUp (by decide +kernel) hY rfl hR' hpc ?_ ?_ ?_ ?_
  · simp only [rsU, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one]
    exact ⟨by omega, by omega, hr _ (List.getElem_mem hc), hl _ (List.getElem_mem ha), by omega⟩
  · simp [rsU, ApAll, ApOne, Loc.Apart]
    omega
  · simp only [rsU, AlAll, AlOne, and_true]
    cells [hx, hy]
    simp only [Ctx.addr, h14, h.rsi, h.r13]
    simp
  · have next_up : ∀ A', (A'.r .rdx = A.r .rdx) → (∀ r ∈ keepR, A'.r r = A.r r) → (∀ p, A'.M p = if p = .v (lo + a + c) then (if (K r[c]).toNat < (K l[a]).toNat then r[c] else l[a]) else A.M p) →
        A'.r .rsi = A.r .rsi + BitVec.ofNat 64 (8 * if (K r[c]).toNat < (K l[a]).toNat then 0 else 1) → A'.r .r13 = A.r .r13 + BitVec.ofNat 64 8 →
        Up Y K lo l r A0 A' (if (K r[c]).toNat < (K l[a]).toNat then a else a + 1) (if (K r[c]).toNat < (K l[a]).toNat then c + 1 else c) := by
      intro A' e3 e4 eM e1 e2
      have hle : le K l[a] r[c] = decide ¬(K r[c]).toNat < (K l[a]).toNat := by simp [le]
      rw [hle] at hM2 hM3
      by_cases hk : (K r[c]).toNat < (K l[a]).toNat
      · simp only [hk, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hM2 hM3 eM e1 ⊢
        exact h.step (by omega) (by omega) (by omega) eM (fun _ ↦ hM2) hM3 (by rw [e1, h.rsi]; adr) (by rw [e2, h.r13]; adr) e3 e4
      · simp only [hk, not_false_eq_true, decide_true, ↓reduceIte] at hM2 hM3 eM e1 ⊢
        exact h.step (by omega) (by omega) (by omega) eM (fun _ ↦ hM2) hM3 (by rw [e1, h.rsi]; adr) (by rw [e2, h.r13]; adr) e3 e4
    refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals
      generalize hB : next _ _ _ = B at hR2
      have up := next_up B (by vals hB []) (by simp only [keepR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> vals hB []) (fun p ↦ by rw [← hB]; states; cells [hx, hy, hkx, hky]) (by vals hB [hx, hy, hkx, hky]) (by vals hB [])
      simp only [StopA] at hs2
      cells [hx, hy, hkx, hky, h.rsi, h.rdx, h14, h10] at hc2
      by_cases hk : (K r[c]).toNat < (K l[a]).toNat <;> simp only [hk, ↓reduceIte] at up hc2
    all_goals first
      | exact cont B st' _ _ up (.inl (by idx hc2)) hR2 hs2
      | (obtain ⟨hc2, hc3⟩ := hc2
         first
         | exact cont B st' _ _ up (.inr (by idx hc2)) hR2 hs2
         | exact ih _ (by omega) B st' _ _ rfl (by ndx hc3) (by ndx hc2) up (by vals hB [hx, hy, hkx, hky, hk, h14]) (by vals hB [h10]) hR2 hs2)

end

#guard_axioms up_loop

end ProverAsm.Bus.X64.Sort.DriftB
