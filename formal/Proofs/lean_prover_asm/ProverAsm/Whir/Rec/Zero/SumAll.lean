module

public import ProverAsm.Whir.Rec.Zero.SumStart
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Heavy

/-!
# All rows are added up and freed (x86-64)

`sums_all`: from 503, where `P` holds zeros, to 621: `P` holds the sum of all rows, and the rows' blocks and their output are freed.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (BdStay own_live own_nodup)
open ProverAsm.Whir.Rec.Commit (nat64)
open ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

theorem rowBlocks_mem {pn : Nat → BitVec 64} {nT n t : Nat} (ht : t < n) : (pn t, 24 * nT) ∈ rowBlocks pn nT 0 n := List.mem_map.mpr ⟨t, List.mem_range'_1.mpr (by omega), rfl⟩

/-- The blocks of the rows and the output, with the new one behind them. -/
theorem perm_sum {α : Type} {b o : α} {A B : List α} : (b :: (A ++ o :: B)).Perm (A ++ (o :: b :: B)) := by
  rw [show A ++ (o :: b :: B) = (A ++ [o]) ++ b :: B by simp, show A ++ o :: B = (A ++ [o]) ++ B by simp]
  exact List.perm_middle.symm

/-- What the order of the blocks says: the output and the rows are not `P`. -/
theorem sum_apart {α : Type} {b o : α} {A B : List α} (h : (A ++ (o :: b :: B)).Nodup) : o ≠ b ∧ ∀ x ∈ A, x ≠ b := by
  obtain ⟨-, h2, h3⟩ := List.nodup_append.mp h
  exact ⟨fun e ↦ (List.nodup_cons.mp h2).1 (e ▸ List.mem_cons_self), fun x hx ↦ h3 x hx b (List.mem_cons_of_mem _ List.mem_cons_self)⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData}
  {rest : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {p out : BitVec 64} {nL nT nR : Nat} {pn : Nat → BitVec 64} {rows : Nat → Array E} {R : MachineState → Prop}

/-- **From 503 to 621.** -/
theorem sums_all (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hpl : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hG : ∀ i < 8, GotApart (off (off (rspOf m0) 8) i) 1) (ck : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' ((p, 24 * (nL * nT)) :: (rowBlocks pn nT 0 (nL * nR) ++ (out, 24 * (nL * nR)) :: rest)) st.data)
    (hT : 0 < nT) (hnT : nT < 2 ^ 64) (h1 : nL * nT < 2 ^ 60) (h2 : 0 < nL * nR) (h3 : nL * nR < 2 ^ 32) (h4 : nR < 2 ^ 32) (hrow : ∀ t < nL * nR, RowAt st.data.dmem (out + BitVec.ofNat 64 (24 * t)) (pn t) (rows t)) (hz : ∀ t, (rows t).size = nT)
    (els : Els st.data.dmem p (nL * nT) fun _ ↦ 0) (w288 : FrWord m0 288 nR st.data) (w376 : FrWord m0 376 nT st.data) (w40 : FrWord m0 40 (nL * nR) st.data) (w224 : FrWord m0 224 out.toNat st.data)
    (rbx : reg st.data .rbx = p) (r12 : reg st.data .r12 = BitVec.ofNat 64 (nL * nT)) (r13 : reg st.data .r13 = BitVec.ofNat 64 (nL * nR)) (r10 : reg st.data .r10 = out) (r8 : reg st.data .r8 = BitVec.ofNat 64 0)
    (rbp : reg st.data .rbp = out + BitVec.ofNat 64 (24 * (nL * nR))) (hpc : st.pc = Host.addrOf (k + 503)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines' ((p, 24 * (nL * nT)) :: rest) st'.data → BdStay m0 recFrame ps [] rest st.data.dmem st'.data.dmem → Els st'.data.dmem p (nL * nT) (rowsSum rows nR nT (nL * nR)) →
      reg st'.data .rbx = p → reg st'.data .r12 = BitVec.ofNat 64 (nL * nT) → st'.pc = Host.addrOf (k + 621) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have perm := perm_sum (b := (p, 24 * (nL * nT))) (o := (out, 24 * (nL * nR))) (A := rowBlocks pn nT 0 (nL * nR)) (B := rest)
  have k2 := ProverAsm.Whir.Rec.Rounds.kept_sub ck (fun b hb ↦ perm.mem_iff.mpr hb) (perm.nodup_iff.mp (own_nodup ck))
  have hnd := own_nodup k2
  obtain ⟨neO, neR⟩ := sum_apart hnd
  have hnR : 0 < nR := Nat.pos_of_ne_zero fun e ↦ by rw [e, Nat.mul_zero] at h2; omega
  have V : SumEnv S rt σ T pool wp tb cell sc blocks ps m0 (rowBlocks pn nT 0 (nL * nR) ++ ((out, 24 * (nL * nR)) :: (p, 24 * (nL * nT)) :: rest)) p nL nT nR out pn rows st.data k :=
    ⟨H, hAr, hS, hpl, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), List.mem_append_right _ List.mem_cons_self, neO, fun t ht ↦ ⟨List.mem_append_left _ (rowBlocks_mem ht), neR _ (rowBlocks_mem ht)⟩, hrow, hz, ⟨h1, h3, hnR, h4⟩, w288, w376⟩
  refine sums_loop V (fun c1 D p1 hr1 ↦ ?_) (nL * nR - 1) 0 st (by omega) ⟨k2, .refl, els, rbx, r12, r13⟩ (r10.trans (BitVec.add_zero _).symm) r8 rbp hpc hr
  have keep : ∀ b ∈ rest, b ∈ (rowBlocks pn nT 0 (nL * nR) ++ ((out, 24 * (nL * nR)) :: (p, 24 * (nL * nT)) :: rest)).filter (· ∉ [(p, 24 * (nL * nT))]) := fun b hb ↦
    List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), decide_eq_true fun e ↦
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2).1 (List.mem_singleton.mp e ▸ hb)⟩
  have hfr : recFrame = 7816 := rfl
  have v224 : FrWord m0 224 out.toNat c1.data := D.stay.frame.frWord w224 rfl (by omega)
  have v40 : FrWord m0 40 (nL * nR) c1.data := D.stay.frame.frWord w40 rfl (by omega)
  refine rows_free H hAr hpl hfree hSr hG hT hnT List.mem_cons_self h2 h3 (fun t ht ↦ V.row ht D.stay) hz ⟨D.ck, .refl, rfl, rfl⟩ v224 D.r13 p1 hr1 fun c2 σ2 F2 p2 hr2 ↦ ?_
  refine out_free H hAr hpl hfree hSr hG h2 h3 F2 (F2.stay.frame.frWord v40 rfl (by omega)) (F2.stay.frame.frWord v224 rfl (by omega)) p2 hr2 fun c3 σ3 F3 p3 hr3 ↦ ?_
  refine cont c3 σ3 F3.ck ((D.stay.weaken (L' := []) keep rfl).trans (F3.stay.weaken (L' := []) (fun _ hb ↦ List.mem_cons_of_mem _ hb) rfl)) (D.els.same fun i hi ↦ F3.stay.own _ List.mem_cons_self _ (inRange_lt' hi)) (F3.rbx.trans D.rbx) (F3.r12.trans D.r12) p3 hr3

end

end

#guard_axioms sums_all

end ProverAsm.Whir.Rec.Zero
