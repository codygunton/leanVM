module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickFirst
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickSecond
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickThird
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: all picks of a row's sources (x86-64)

`pick_go`: from the head of row `j` to where `fold_row` starts (`AtFold`), for one or three other rows.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- **Where `fold_row` starts**: the rows' addresses are in the registers. -/
@[expose] def AtFold (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (k t j : Nat) (s : MachineState) : Prop :=
  RowSt x P W T a v t j s.data ∧ reg s.data .rbx = rowPtr x W T (rowU W P t j 0) ∧
    (W.nE = 2 ∧ s.pc = Host.addrOf (k + 275) ∧ reg s.data .rax + reg s.data .rdi * 8#64 = rowPtr x W T (rowU W P t j 1) ∨
      W.nE = 4 ∧ s.pc = Host.addrOf (k + 482) ∧ reg s.data .r8 = rowPtr x W T (rowU W P t j 1) ∧ reg s.data .r10 = rowPtr x W T (rowU W P t j 2) ∧
        reg s.data .rax = rowPtr x W T (rowU W P t j 3) ∧ reg s.data .r12 = T.eqs)

/-- **From the head of row `j` to `fold_row`.** -/
theorem pick_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 137))
    (h : RowSt x P W T a v t j st.data) : Eventually (x.tr bs) (AtFold x P W T a v k t j) st := by
  have hE := hx.inv.2.2.2.2.2.2.1
  have hj' : j ≤ x.M.group := by have := (hx.toOk.task ht).2.2.2.2.1; omega
  have u := fun {b : Nat} (hb : b < W.nE) ↦ hx.bound ht hj hb
  refine (head_go hx hb hp ht hj hpc h).bindR fun s1 h1 ↦ (div_both hx hp ht hj' (by decide +kernel) (by decide +kernel) (u (by omega)).1 ⟨(u (b := 0) (by omega)).2.1,
    (u (b := 0) (by omega)).2.2.1⟩ (fun m m' e ⟨h1, h2⟩ ↦ ⟨(e _ (by decide) (by decide)).trans h1, by rw [e .r8 (by decide) (by decide)]; exact h2⟩) h1).bindR fun s2 ⟨p2, h2⟩ ↦
    (first_pick hx hb hp ht hj p2 h2).bindR fun s3 h3 ↦ ?_
  rcases h3 with ⟨hE2, h3⟩ | ⟨hE4, h3⟩
  · refine (div_both hx hp ht hj' (by decide +kernel) (by decide +kernel) (u (by omega)).1 ⟨(u (b := 0) (by omega)).2.1, (u (b := 0) (by omega)).2.2.1⟩
      (fun m m' e h ↦ (e _ (by decide) (by decide)).trans h) h3).bindR fun s4 ⟨p4, h4⟩ ↦
      (second2_pick hx hb hp ht hj hE2 (fun m m' e h ↦ e.trans h) p4 h4).monoR fun s5 ⟨q1, q2, q3, q4⟩ ↦ ⟨q2, q3, .inl ⟨hE2, q1, q4⟩⟩
  · refine (div_both hx hp ht hj' (by decide +kernel) (by decide +kernel) (u (by omega)).1 ⟨(u (b := 0) (by omega)).2.1, (u (b := 0) (by omega)).2.2.1⟩
      (fun m m' e ⟨h1, h2⟩ ↦ ⟨(e _ (by decide) (by decide)).trans h1, (e _ (by decide) (by decide)).trans h2⟩) h3).bindR fun s4 ⟨p4, h4⟩ ↦
      (second4_pick hx hb hp ht hj hE4 p4 h4).bindR fun s5 h5 ↦
      (div_both hx hp ht hj' (by decide +kernel) (by decide +kernel) (u (by omega)).1 ⟨(u (b := 0) (by omega)).2.1, (u (b := 0) (by omega)).2.2.1⟩
        (fun m m' e ⟨h1, h2, h3, h4⟩ ↦ ⟨(e _ (by decide) (by decide)).trans h1, (e _ (by decide) (by decide)).trans h2, (e _ (by decide) (by decide)).trans h3,
          (e _ (by decide) (by decide)).trans h4⟩) h5).bindR fun s6 ⟨p6, h6⟩ ↦
      (third_pick hx hb hp ht hj hE4 p6 h6).bindR fun s7 h7 ↦
      (div_both hx hp ht hj' (by decide +kernel) (by decide +kernel) (u (by omega)).1 ⟨(u (b := 0) (by omega)).2.1, (u (b := 0) (by omega)).2.2.1⟩
        (fun m m' e ⟨h1, h2, h3, h4⟩ ↦ ⟨(e _ (by decide) (by decide)).trans h1, (e _ (by decide) (by decide)).trans h2, (e _ (by decide) (by decide)).trans h3,
          (e _ (by decide) (by decide)).trans h4⟩) h7).bindR fun s8 ⟨p8, h8⟩ ↦
      (fourth_pick hx hb hp ht hj hE4 p8 h8).monoR fun s9 ⟨q1, q2, q3, q4, q5, q6, q7⟩ ↦ ⟨q2, q3, .inr ⟨hE4, q1, q4, q5, q6, q7⟩⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
