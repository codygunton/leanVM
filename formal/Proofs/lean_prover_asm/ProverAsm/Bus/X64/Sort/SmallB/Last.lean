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

variable [Host] {k : Nat} {Z : Ctx} {A0 A : Abs} {m : MachineData} {lo h h' : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 2000000 in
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
  have bd : A.r .rdx + 8#64 = Z.b + BitVec.ofNat 64 (8 * (h + h' - q)) := by rw [gd]; adi
  have bc : A.r .rcx + 8#64 = Z.b + BitVec.ofNat 64 (8 * q) := by rw [gc]; adi
  have i1 := fun a b (h1 : a < Z.NB) (h2 : b < Z.NB) ↦ addr8_inj (x := Z.b) (i := a) (j := b) (by omega) (by omega)
  have nb : ∀ a, a < Z.NB → (Z.b + BitVec.ofNat 64 (8 * a)).toNat = Z.b.toNat + 8 * a := fun a h ↦ toNat_add_ofNat _ _ (by omega)
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (h + c), .b (h - c), .v (lo + h)]) hp wL (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsL, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one]
    sorry
  · simp [rsL, ApAll, ApOne, Loc.Apart]
  · simp only [rsL, AlAll, AlOne, and_true]
    cells [Abs.ret, oi_zero, Ctx.addr, ba, bs, gi, and_self]
  · simp only [AllOf]
    with_reducible and_intros
    all_goals try intro st' hR2 hc2 hs2
    all_goals try cells [Abs.ret, h14, ba, bs, bd, bc] at hc2
    all_goals trace_state
    all_goals sorry

end

end ProverAsm.Bus.X64.Sort.SmallB
