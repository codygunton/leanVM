module

public import ProverAsm.Bus.X64.Sort.SmallB.Both
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort: after the merge loop

From directive 678 to the epilogue (689): of an odd number of words the one in the middle is written, and the check that the two ends have met passes, so the code does not come to the panic.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

@[expose] def rsL : List Rg := [{ ro := true, al := [(.reg .rax, 0)] }, { ro := true, al := [(.reg .rsi, 0)] }, { al := [(.reg .rdi, 0)] }]

sym_walk wL := run code jumpTargets [689] 678 (S0 rsL)

/-- The test of a number's lowest bit. -/
theorem flag_odd (n : Nat) : cop .eq .W8 (bop .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n % 2 = 0) := by
  show decide (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 n) &&& low .W8 (BitVec.ofNat 64 1))) = low .W8 (BitVec.ofNat 64 0)) = _
  have e : (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 n) &&& low .W8 (BitVec.ofNat 64 1)))).toNat = n % 2 := by
    simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show 1 % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]; omega
  congr 1
  apply propext
  constructor
  · intro h; rw [h] at e; exact e.symm
  · intro h; exact BitVec.eq_of_toNat_eq (e.trans h)

variable [Host] {k : Nat} {Z : Ctx} {A0 A : Abs} {m : MachineData} {lo h h' : Nat} {Q : MachineState → Prop}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- **From the loop's end to the epilogue.** -/
theorem last_walk (hp : Placed code k) (hY : Z.Ok) (h0 : 0 < h) (hh' : h' = h ∨ h' = h + 1) (hv : lo + h + h' ≤ Z.N) (hb : h + h' < Z.NB) (h14 : A.r .r14 = BitVec.ofNat 64 (h + h')) (g : MgO Z (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) A0 A lo h h' h)
    (c1 : h - frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h ≤ bkR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h' h) (c2 : frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h + bkR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h' h ≤ h')
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 678))
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → (h' = h + 1 → D.M (.v (lo + h)) = if h - frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h < bkR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h' h then
      A0.M (.b (h - frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h)) else A0.M (.b (h + frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h))) → (∀ l, l ≠ .v (lo + h) ∨ h' = h → D.M l = A.M l) → (∀ r ∈ keepM, D.r r = A.r r) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs
  have hbs := hY.bs
  have cle := frR_le (K := fun p ↦ A0.M (.k p)) (X := fun i ↦ A0.M (.b i)) h h
  have qle := bkR_le (K := fun p ↦ A0.M (.k p)) (X := fun i ↦ A0.M (.b i)) h h' h
  have ga := g.rax; have gs := g.rsi; have gd := g.rdx; have gc := g.rcx; have gi := g.rdi
  generalize frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h = c at *
  generalize bkR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h' h = q at *
  have ab : ∀ j, A.M (.b j) = A0.M (.b j) := fun j ↦ g.others _ (by simp)
  have ba : A.r .rax = Z.b + BitVec.ofNat 64 (8 * (h + c)) := by rw [ga]; adi
  have bs : A.r .rsi = Z.b + BitVec.ofNat 64 (8 * (h - c)) := by rw [gs]; adi
  have bd : 8#64 + A.r .rdx = Z.b + BitVec.ofNat 64 (8 * (h + h' - q)) := by rw [BitVec.add_comm, gd]; adi
  have bc : 8#64 + A.r .rcx = Z.b + BitVec.ofNat 64 (8 * q) := by rw [BitVec.add_comm, gc]; adi
  have up8 : ∀ a : Nat, Z.b + BitVec.ofNat 64 (8 * a) + 8#64 = Z.b + BitVec.ofNat 64 (8 * (a + 1)) := fun a ↦ by adi
  have nb : ∀ a, a < Z.NB → (Z.b + BitVec.ofNat 64 (8 * a)).toNat = Z.b.toNat + 8 * a := fun a h ↦ toNat_add_ofNat _ _ (by omega)
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (h + c), .b (h - c), .v (lo + h)]) hp wL (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsL, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one]
    refine ⟨by omega, by omega, by omega⟩
  · simp [rsL, ApAll, ApOne, Loc.Apart]
  · simp only [rsL, AlAll, AlOne, and_true]
    cells [Abs.ret, oi_zero, Ctx.addr, ba, bs, gi, and_self]
  · simp only [AllOf]
    with_reducible and_intros
    all_goals try intro st' hR2 hc2 hs2
    all_goals try cells [Abs.ret, h14, ba, bs, bd, bc, flag_odd] at hc2
    all_goals rcases (show (h' = h ∧ q = h - c) ∨ (h' = h + 1 ∧ q = h - c + 1) ∨ (h' = h + 1 ∧ q = h - c) by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    all_goals first
      | trivial
      | (exfalso
         have lt : ((Z.b + BitVec.ofNat 64 (8 * (h - c))).toNat < (Z.b + BitVec.ofNat 64 (8 * q)).toNat) = (h - c < q) := by rw [nb _ (by omega), nb _ (by omega)]; apply propext; omega
         rw [e2] at lt
         simp only [lt, e1, e2, Nat.lt_irrefl, Nat.lt_add_one, ↓reduceIte, show h + h - (h - c) = h + c by omega, show h + (h + 1) - (h - c + 1) = h + c by omega, show h + (h + 1) - (h - c) = h + c + 1 by omega, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, up8,
           flag_none, show (h + h) % 2 = 0 by omega, show ¬(h + (h + 1)) % 2 = 0 by omega, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, not_true_eq_false, and_true] at hc2
         done)
      | skip
    all_goals
      generalize hB : Cells.next _ _ _ = B at hR2
      refine cont B st' hR2 hs2 (fun e ↦ ?_) (fun l hl ↦ ?_) fun r hr ↦ ?_
      · first
        | (exfalso; omega)
        | (have lt : ((Z.b + BitVec.ofNat 64 (8 * (h - c))).toNat < (Z.b + BitVec.ofNat 64 (8 * q)).toNat) = (h - c < q) := by rw [nb _ (by omega), nb _ (by omega)]; apply propext; omega
           rw [← hB]; states; cells [Abs.ret, bs, bc, ab, lt])
      · rw [← hB]; states; cells [Abs.ret]
        try rw [ite_eq_right (hl.resolve_right (by omega))]
      · rw [← hB]; simp only [keepM, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (states; cells [Abs.ret])

end

#guard_axioms last_walk

end ProverAsm.Bus.X64.Sort.SmallB
