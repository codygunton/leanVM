module

public import ProverAsm.Bus.X64.Sort.SmallB.Rest
public import ProverAsm.Bus.X64.Sort.Sort8B.Fn
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort: four words at the head of each half

For `8 ≤ n < 16` the code has two `sort4_stable` in line (directives 449 to 576 or 595): the heads of the two halves come sorted into the scratch.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05
open ProverAsm.Bus.X64.Sort.Sort8B (ite_add' xor_ite tr_02 tr_12 xr_0 xr_1 four_idx)

public section

@[expose] def rsF : List Rg := [{ c := 13, al := [(.reg .rsp, 8), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 0)] },
  { c := 4, al := [((.reg .rbx), 0)] },
  { c := 4, al := [((.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r12) (.lit 8))), 0)] },
  { ro := true, al := [((.reg .r15), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.lit 8)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 4 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 3 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.lit 24)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.lit 16)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 7 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 8 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 9 0 8) (.load 10 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 0 8) (.load 6 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 11 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 12 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 9 0 8) (.load 10 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 5 0 8) (.load 6 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 15 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 16 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 17 0 8) (.load 18 0 8)) (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 9 0 8) (.load 10 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.un .trunc .W32 (.ite (.cmp .ult .W64 (.load 13 0 8) (.load 14 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 5 0 8) (.load 6 0 8))) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 9 0 8) (.load 10 0 8)) (.lit 1) (.lit 0))) (.lit 2)))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 13 0 8) (.load 14 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.ite (.cmp .ult .W64 (.load 17 0 8) (.load 18 0 8)) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 9 0 8) (.load 10 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 5 0 8) (.load 6 0 8))) (.lit 1) (.lit 0))))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 19 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 20 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.lit 8)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 24 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 23 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.lit 24)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.lit 16)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 27 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 28 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 29 0 8) (.load 30 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 25 0 8) (.load 26 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 31 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 32 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.bin .mul .W64 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 29 0 8) (.load 30 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 25 0 8) (.load 26 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 35 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 36 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 37 0 8) (.load 38 0 8)) (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 29 0 8) (.load 30 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.un .trunc .W32 (.ite (.cmp .ult .W64 (.load 33 0 8) (.load 34 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 25 0 8) (.load 26 0 8))) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 29 0 8) (.load 30 0 8)) (.lit 1) (.lit 0))) (.lit 2)))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 33 0 8) (.load 34 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 25 0 8) (.load 26 0 8)) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.ite (.cmp .ult .W64 (.load 37 0 8) (.load 38 0 8)) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 29 0 8) (.load 30 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 25 0 8) (.load 26 0 8))) (.lit 1) (.lit 0))))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 39 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 40 0 8) (.lit 32)), 0)] }]

sym_walk wF := run code jumpTargets [576, 595] 449 (S0 rsF)

variable [Host] {k : Nat} {Z : Ctx} {A : Abs} {m : MachineData} {lo h n : Nat} {Q : MachineState → Prop}

/-- The regions of the two fours. -/
@[expose] def lsF (K : BitVec 64 → BitVec 64) (X X' : Nat → BitVec 64) (lo h : Nat) : List Loc :=
  [.f 0, .b 0, .b h, .v (lo + 0), .v (lo + 1), .k (X 1), .k (X 0), .v (lo + 3), .v (lo + 2), .k (X 3), .k (X 2), .v (lo + i2 K X), .v (lo + i0 K X), .k (X (i2 K X)), .k (X (i0 K X)), .v (lo + i3 K X), .v (lo + i1 K X), .k (X (i3 K X)), .k (X (i1 K X)),
    .v (lo + iR K X), .v (lo + iL K X), .k (X (iR K X)), .k (X (iL K X)),
    .v (lo + h + 0), .v (lo + h + 1), .k (X' 1), .k (X' 0), .v (lo + h + 3), .v (lo + h + 2), .k (X' 3), .k (X' 2), .v (lo + h + i2 K X'), .v (lo + h + i0 K X'), .k (X' (i2 K X')), .k (X' (i0 K X')), .v (lo + h + i3 K X'), .v (lo + h + i1 K X'), .k (X' (i3 K X')), .k (X' (i1 K X')),
    .v (lo + h + iR K X'), .v (lo + h + iL K X'), .k (X' (iR K X')), .k (X' (iL K X'))]

/-- **After the two fours**, from the state `A`. -/
structure FoursS (A C : Abs) (lo h n : Nat) : Prop where
  l0 : C.M (.b 0) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 0
  l1 : C.M (.b 1) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 1
  l2 : C.M (.b 2) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 2
  l3 : C.M (.b 3) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 3
  r0 : C.M (.b h) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + h + i))) 0
  r1 : C.M (.b (h + 1)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + h + i))) 1
  r2 : C.M (.b (h + 2)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + h + i))) 2
  r3 : C.M (.b (h + 3)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + h + i))) 3
  others : ∀ l, (∀ j < 4, l ≠ .b j) → (∀ j < 4, l ≠ .b (h + j)) → l ≠ .f 8 → l ≠ .f 16 → C.M l = A.M l
  regs : ∀ r ∈ [Reg64.rsp, .r15, .r14, .rbx, .r12], C.r r = A.r r
  rdx : C.r .rdx = BitVec.ofNat 64 (n - h)
  rcx : C.r .rcx = BitVec.ofNat 64 4

set_option maxHeartbeats 4000000 in
theorem fours_small (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 104) (h2 : Z.h2 = 0) (hq : 104 ≤ Z.q) (h4 : 4 ≤ h) (hn : n = h + h ∨ n = h + h + 1) (hn2 : n ≤ 32) (hv : lo + n ≤ Z.N) (hb : n ≤ Z.NB) (hP : ∀ i < n, A.M (.v (lo + i)) ∈ Z.P) (hsp : A.r .rsp = Z.fb + 8#64)
    (h15 : A.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo)) (h14 : A.r .r14 = BitVec.ofNat 64 n) (hbx : A.r .rbx = Z.b) (h12 : A.r .r12 = BitVec.ofNat 64 h) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 449))
    (cont : ∀ C st', Rel Z C m st'.data → FoursS A C lo h n → (4 = h ∧ st'.pc = Host.addrOf (k + 595) ∨ 4 < h ∧ st'.pc = Host.addrOf (k + 576) ∧ C.r .rsi = BitVec.ofNat 64 4 ∧ C.r .rax = BitVec.ofNat 64 (8 * 4)) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs
  have hbs := hY.bs
  have a0 := i0_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a1 := i1_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a2 := i2_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a3 := i3_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a4 := iL_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a5 := iR_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have b0 := i0_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + h + i)))
  have b1 := i1_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + h + i)))
  have b2 := i2_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + h + i)))
  have b3 := i3_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + h + i)))
  have b4 := iL_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + h + i)))
  have b5 := iR_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + h + i)))
  have hP' : ∀ i < 4, A.M (.v (lo + h + i)) ∈ Z.P := fun i hi ↦ by rw [Nat.add_assoc]; exact hP _ (by omega)
  have hP0 : ∀ i < 4, A.M (.v (lo + i)) ∈ Z.P := fun i hi ↦ hP _ (by omega)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u0, ua, ub⟩ := four_idx (fun p ↦ A.M (.k p)) fun i ↦ A.M (.v (lo + i))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w0, wa, wb⟩ := four_idx (fun p ↦ A.M (.k p)) fun i ↦ A.M (.v (lo + h + i))
  simp only [Nat.add_zero] at u1 u2 w1 w2
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := lsF (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) (fun i ↦ A.M (.v (lo + h + i))) lo h) hp wF (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsF, lsF, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one, hF, h2]
    refine ⟨by omega, ?_⟩
    and_intros
    all_goals first | omega | exact hP0 _ (by omega) | exact hP' _ (by omega)
  · simp [rsF, lsF, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rsF, lsF, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, ite_add', xor_ite, tr_02, tr_12, xr_0, xr_1, oi_zero, Ctx.addr, hsp, h15, hbx, h12, u1, u2, u3, u4, u5, u6, u7, u8, u9, u0, ua, ub, w1, w2, w3, w4, w5, w6, w7, w8, w9, w0, wa, wb]
    all_goals first | with_reducible rfl | adi | adr
  · have n0 : ∀ i j, i < 4 → ¬ i = h + j := fun i j h1 h2 ↦ by omega
    have n1 : ∀ i, i < 4 → ¬ i = h := fun i h1 h2 ↦ by omega
    have n2 : ∀ i, i < 4 → ¬ h = i := fun i h1 h2 ↦ by omega
    have n3 : ∀ i j, i < 4 → ¬ h + j = i := fun i j h1 h2 ↦ by omega
    have nl : ∀ n, n ≠ 0 → h ≠ h + n := fun n h e ↦ h (by omega)
    have nr : ∀ n, n ≠ 0 → h + n ≠ h := fun n h e ↦ h (by omega)
    refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals
      cells [Abs.ret, lsF, h12, BitVec.toNat_ofNat] at hc2
      generalize hB : next _ _ _ = B at hR2
      have g : FoursS A B lo h n := by
        constructor
        case others =>
          intro l h1 h2 h3 h4
          have e0 : l ≠ .b h := h2 0 (by decide)
          rw [← hB]; states
          cells [Abs.ret, lsF, Nat.reduceMul, e0, h1, h2, h3, h4, Nat.reduceLT]
        case regs => intro r hr; rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
        case rdx => rw [← hB]; states; cells [Abs.ret, h14, h12]; adr
        case rcx => rw [← hB]; states; cells [Abs.ret]
        all_goals rw [← hB]; states; cells [Abs.ret, lsF, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.reduceLT, n0, n1, n2, n3, nl, nr, ne_eq, not_false_eq_true]
        all_goals try rfl
    · exact cont B st' hR2 g (.inr ⟨by omega, hs2, by rw [← hB]; states; cells [Abs.ret], by rw [← hB]; states; cells [Abs.ret]; try rfl⟩)
    · exact cont B st' hR2 g (.inl ⟨by omega, hs2⟩)

end

#guard_axioms fours_small

end ProverAsm.Bus.X64.Sort.SmallB
