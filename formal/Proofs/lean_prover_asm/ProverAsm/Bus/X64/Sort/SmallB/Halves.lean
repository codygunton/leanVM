module

public import ProverAsm.Bus.X64.Sort.SmallB.Last
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort: from two sorted halves to the epilogue

`halves_merged`: from directive 631, the two halves of `n` words sorted in the scratch, to directive 689, the words sorted in the slice.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

@[expose] def rsH : List Rg := [{ c := 13, al := [(.reg .rsp, 8)] }]

sym_walk wH := run code jumpTargets [645] 631 (S0 rsH)

variable [Host] {k : Nat} {Z : Ctx} {A : Abs} {m : MachineData} {lo n : Nat} {K : BitVec 64 → BitVec 64} {Q : MachineState → Prop}

/-- **The two sorted halves merged into the slice.** -/
theorem halves_merged (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 104) (hh2 : Z.h2 = 0) (hq : 104 ≤ Z.q) (hn : 2 ≤ n) (hv : lo + n ≤ Z.N) (hb : n < Z.NB) (hP : ∀ i < n, A.M (.b i) ∈ Z.P) (hK : ∀ p ∈ Z.P, A.M (.k p) = K p) (hsp : A.r .rsp = Z.fb + 8#64)
    (h15 : A.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo)) (h14 : A.r .r14 = BitVec.ofNat 64 n) (hbx : A.r .rbx = Z.b) (hax : A.r .rax = Z.b + BitVec.ofNat 64 (8 * (n / 2))) (h12 : A.r .r12 = BitVec.ofNat 64 (n / 2))
    (hst : Stb K (seg A.M .b 0 (n / 2) ++ seg A.M .b (n / 2) (n - n / 2))) (sl : Srt K (seg A.M .b 0 (n / 2))) (sr : Srt K (seg A.M .b (n / 2) (n - n / 2))) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 631))
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Srt K (seg D.M .v lo n) → (seg D.M .v lo n).Perm (seg A.M .b 0 (n / 2) ++ seg A.M .b (n / 2) (n - n / 2)) → (∀ l, (∀ t < n, l ≠ .v (lo + t)) → l ≠ .f 8 → l ≠ .f 16 → l ≠ .f 24 → D.M l = A.M l) →
      (∀ r ∈ keepM, D.r r = A.r r) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs
  have hbs := hY.bs
  obtain ⟨h, eh⟩ : ∃ h, n / 2 = h := ⟨_, rfl⟩
  obtain ⟨h', eh'⟩ : ∃ h', n - h = h' := ⟨_, rfl⟩
  simp only [eh, eh'] at hax h12 hst sl sr cont
  obtain rfl : n = h + h' := by omega
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0]) hp wH (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsH, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF, hh2, and_true, true_and]; exact ⟨⟨by decide, .inr trivial⟩, by omega, .inr (Nat.le_refl _), .inl hq⟩
  · simp [rsH, ApAll, ApOne]
  · simp only [rsH, AlAll, AlOne, and_true]; cells [Abs.ret, Ctx.addr, hsp]; adi
  · refine ⟨fun st' hR2 _ hs2 ↦ ?_, trivial⟩
    generalize hB : Cells.next _ _ _ = B at hR2
    have bo : ∀ l, l ≠ .f 8 → l ≠ .f 16 → l ≠ .f 24 → B.M l = A.M l := fun l h1 h2 h3 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2, h3]
    have bb : ∀ i, B.M (.b i) = A.M (.b i) := fun i ↦ bo _ (by simp) (by simp) (by simp)
    have bk : ∀ p, B.M (.k p) = A.M (.k p) := fun i ↦ bo _ (by simp) (by simp) (by simp)
    have br : ∀ r ∈ keepM, B.r r = A.r r := fun r hr ↦ by rw [← hB]; simp only [keepM, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (states; cells [Abs.ret])
    have e1 : seg A.M .b 0 h = run (fun i ↦ B.M (.b i)) 0 h := List.map_congr_left fun i _ ↦ (bb _).symm
    have e2 : seg A.M .b h h' = run (fun i ↦ B.M (.b i)) h h' := List.map_congr_left fun i _ ↦ (bb _).symm
    have mem : ∀ x ∈ seg A.M .b 0 h ++ seg A.M .b h h', x ∈ Z.P := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx <;> exact hP _ (by have := List.mem_range.mp hi; omega)
    have hKB : ∀ x ∈ seg A.M .b 0 h ++ seg A.M .b h h', B.M (.k x) = K x := fun x hx ↦ (bk x).trans (hK x (mem x hx))
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := bidi (K := fun p ↦ B.M (.k p)) (X := fun i ↦ B.M (.b i)) (h := h) (h' := h') (by omega) (by omega) (by rw [← e1, ← e2]; exact stbK hKB hst)
      (by rw [← e1]; exact srtK (fun x hx ↦ hKB x (List.mem_append_left _ hx)) sl) (by rw [← e2]; exact srtK (fun x hx ↦ hKB x (List.mem_append_right _ hx)) sr)
    refine both_loop (A0 := B) (lo := lo) (h := h) (h' := h') hp hY hF hh2 hq (by omega) (by omega) (by omega) (fun i hi ↦ by rw [bb]; exact hP i hi) ((br _ (by simp [keepM])).trans hsp) (by rw [← hB]; states; cells [Abs.ret, h12]; rw [oN, oI_neg]) (by rw [← hB]; states; cells [Abs.ret, h15, h14]; adi)
      (fun C st2 g hR3 hpc3 ↦ ?_) h 0 B st' rfl (by omega) ?_ hR2 hs2
    · refine last_walk (lo := lo) (h := h) (h' := h') hp hY (by omega) (by omega) (by omega) hb ((g.regs _ (by simp [keepM])).trans ((br _ (by simp [keepM])).trans h14)) g m6 m7 hR3 hpc3 fun D st3 hR4 hpc4 d1 d2 d3 ↦ ?_
      have eM : seg D.M .v lo (h + h') = (run (fun i ↦ B.M (.b i)) 0 h).merge (run (fun i ↦ B.M (.b i)) h h') (leK fun p ↦ B.M (.k p)) := seg_eq m3 fun i hi ↦ by
        have hi8 : i < h + h' := by rw [m3] at hi; exact hi
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hi]
        rcases Nat.lt_trichotomy i h with h4 | h4 | h4
        · rw [d2 _ (.inl (by simp only [ne_eq, Loc.v.injEq]; omega)), g.front i h4]; exact (m4 i h4).symm
        · subst h4
          by_cases e : h' = i + 1
          · rw [d1 e]; exact (m8 e).symm
          · have e := g.back (h' - 1) (by omega)
            have e' := m5 (h' - 1) (by omega)
            rw [show i + h' - 1 - (h' - 1) = i by omega] at e e'
            rw [d2 _ (.inr (by omega)), e, e']
        · have e := g.back (h + h' - 1 - i) (by omega)
          have e' := m5 (h + h' - 1 - i) (by omega)
          rw [show h + h' - 1 - (h + h' - 1 - i) = i by omega] at e e'
          rw [d2 _ (.inl (by simp only [ne_eq, Loc.v.injEq]; omega)), e, e']
      refine cont D st3 hR4 hpc4 ?_ ?_ (fun l h1 h2 h3 h4 ↦ ?_) fun r hr ↦ (d3 r hr).trans ((g.regs r hr).trans (br r hr))
      · rw [eM]; exact srtK (fun x hx ↦ (hKB x (by rw [e1, e2]; exact m2.subset hx)).symm) m1
      · rw [eM, e1, e2]; exact m2
      · rw [d2 _ (.inl (h1 h (by omega))), g.others l h1, bo l h2 h3 h4]
    · have f0 : frR (fun p ↦ B.M (.k p)) (fun i ↦ B.M (.b i)) h 0 = 0 := rfl
      have q0 : bkR (fun p ↦ B.M (.k p)) (fun i ↦ B.M (.b i)) h h' 0 = 0 := rfl
      constructor
      case hi => omega
      case front => intro t ht; omega
      case back => intro t ht; omega
      case others => intro l _; rfl
      case regs => intro r _; rfl
      case rax => rw [f0, ← hB]; states; cells [Abs.ret, hax]; adi
      case rsi => rw [f0, ← hB]; states; cells [Abs.ret, hbx]; exact (BitVec.add_zero _).symm
      case rdx => rw [q0, ← hB]; states; cells [Abs.ret, hbx, h14]; adi
      case rcx => rw [q0, ← hB]; states; cells [Abs.ret, hax]; adi
      case rdi => rw [← hB]; states; cells [Abs.ret, h15]
      case r9 => rw [← hB]; states; cells [Abs.ret]; rfl

end

#guard_axioms halves_merged

end ProverAsm.Bus.X64.Sort.SmallB
