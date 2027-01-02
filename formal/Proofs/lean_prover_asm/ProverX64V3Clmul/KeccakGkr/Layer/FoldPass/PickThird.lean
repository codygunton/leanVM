module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickKit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: after a row's third and fourth division (x86-64)

`third_pick`, `fourth_pick`: to the fourth division, and to `fold_row`. No slice check's panic is reached.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

sym_walk w247 := run code jt cuts 247 frS
sym_walk w431 := run code jt cuts 431 frS
sym_walk w451 := run code jt cuts 451 frS
sym_walk w468 := run code jt cuts 468 frS

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- **After the third division.** -/
theorem third_pick (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) (h4 : W.nE = 4) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 247) ∨ st.pc = Host.addrOf (k + 431))
    (h : DivSt x P W T a v t j (rowU W P t j 2) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0) ∧
      reg m .r8 = rowPtr x W T (rowU W P t j 1) ∧ reg m .r12 = T.eqs) st.data) :
    Eventually (x.tr bs) (AtDiv x P W T a v t j k 450 467 (rowU W P t j 3) fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r8 = rowPtr x W T (rowU W P t j 1) ∧
      reg m .r10 = rowPtr x W T (rowU W P t j 2) ∧ reg m .r12 = T.eqs) st := by
  obtain ⟨q, r, V⟩ := vals hx ht hj (b := 2) (by omega) h (rs := []) (ro := [])
  obtain ⟨b1, -⟩ := hx.bound ht hj (b := 3) (by omega)
  have W1 := h.row.win hx hb
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.row.rsp
  have eu : rowU W P t j 3 = rowU W P t j 0 + 3 := rfl
  have e9 : ((Sym.reg .r9).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = rowU W P t j 0 := (congrArg _ h.more.2.1).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  obtain ⟨-, n1⟩ := next_u (c := 3) e9 (by omega)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := V
  have v9a := fun h ↦ (v9 h).1
  have v10a := fun h ↦ (v10 h).1
  have fin : ∀ {S : SState} {s : MachineState} {y z : Sym}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data →
      leafB S [(.rbx, .reg .rbx), (.rax, z), (.rdx, .lit 0), (.r8, .reg .r8), (.r10, y), (.r12, .reg .r12)] = true →
      y.eval (wenv st.data [(x.B, x.F)] [] 0) = rowPtr x W T (rowU W P t j 2) →
      (s.pc = Host.addrOf (k + 450) ∧ z = r9q ∨ s.pc = Host.addrOf (k + 467) ∧ z = lo32 r9q ∧ (3 + rowU W P t j 0) % 18446744073709551616 < 4294967296 ∧ W.fromM < 4294967296) →
      AtDiv x P W T a v t j k 450 467 (rowU W P t j 3) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r8 = rowPtr x W T (rowU W P t j 1) ∧
        reg m .r10 = rowPtr x W T (rowU W P t j 2) ∧ reg m .r12 = T.eqs) s := fun {S s y z} h1 hS hy hz ↦ by
    obtain ⟨k1, k2⟩ := leaf_row hx ht hj W1.wf h1 h.row hS
    refine ⟨k1, ?_, (k2 (.rax, z) (by simp)).trans ?_, k2 (.rdx, .lit 0) (by simp), (k2 (.rbx, .reg .rbx) (by simp)).trans h.more.1,
      (k2 (.r8, .reg .r8) (by simp)).trans h.more.2.2.1, (k2 (.r10, y) (by simp)).trans hy, (k2 (.r12, .reg .r12) (by simp)).trans h.more.2.2.2⟩
    · rcases hz with ⟨z1, -⟩ | ⟨z1, -, z2⟩
      · exact .inl z1
      · exact .inr ⟨z1, by omega, z2.2⟩
    · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl, z2⟩
      · exact n1
      · exact trunc_u n1 (by omega)
  rcases hpc with hpc | hpc
  · refine W1.walk hx.toOk.lift hp w247 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7, e9] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inl ⟨h3, rfl⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inl ⟨h3, rfl⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩))
  · refine W1.walk hx.toOk.lift hp w431 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7, e9] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inl ⟨h3, rfl⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inl ⟨h3, rfl⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩))

/-- **After the fourth division**: to `fold_row`. -/
theorem fourth_pick (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) (h4 : W.nE = 4) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 451) ∨ st.pc = Host.addrOf (k + 468))
    (h : DivSt x P W T a v t j (rowU W P t j 3) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r8 = rowPtr x W T (rowU W P t j 1) ∧
      reg m .r10 = rowPtr x W T (rowU W P t j 2) ∧ reg m .r12 = T.eqs) st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 482) ∧ RowSt x P W T a v t j s.data ∧ reg s.data .rbx = rowPtr x W T (rowU W P t j 0) ∧
      reg s.data .r8 = rowPtr x W T (rowU W P t j 1) ∧ reg s.data .r10 = rowPtr x W T (rowU W P t j 2) ∧ reg s.data .rax = rowPtr x W T (rowU W P t j 3) ∧
      reg s.data .r12 = T.eqs) st := by
  obtain ⟨q, r, V⟩ := vals hx ht hj (b := 3) (by omega) h (rs := []) (ro := [])
  have W1 := h.row.win hx hb
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.row.rsp
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := V
  have v9a := fun h ↦ (v9 h).1
  have v10a := fun h ↦ (v10 h).1
  have fin : ∀ {S : SState} {s : MachineState} {y : Sym}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data →
      leafB S [(.rbx, .reg .rbx), (.rax, y), (.r8, .reg .r8), (.r10, .reg .r10), (.r12, .reg .r12)] = true → y.eval (wenv st.data [(x.B, x.F)] [] 0) = rowPtr x W T (rowU W P t j 3) →
      s.pc = Host.addrOf (k + 482) → s.pc = Host.addrOf (k + 482) ∧ RowSt x P W T a v t j s.data ∧ reg s.data .rbx = rowPtr x W T (rowU W P t j 0) ∧
        reg s.data .r8 = rowPtr x W T (rowU W P t j 1) ∧ reg s.data .r10 = rowPtr x W T (rowU W P t j 2) ∧ reg s.data .rax = rowPtr x W T (rowU W P t j 3) ∧
        reg s.data .r12 = T.eqs := fun {S s y} h1 hS hy hpc' ↦ by
    obtain ⟨k1, k2⟩ := leaf_row hx ht hj W1.wf h1 h.row hS
    exact ⟨hpc', k1, (k2 (.rbx, .reg .rbx) (by simp)).trans h.more.1, (k2 (.r8, .reg .r8) (by simp)).trans h.more.2.1, (k2 (.r10, .reg .r10) (by simp)).trans h.more.2.2.1,
      (k2 (.rax, y) (by simp)).trans hy, (k2 (.r12, .reg .r12) (by simp)).trans h.more.2.2.2⟩
  rcases hpc with hpc | hpc
  · refine W1.walk hx.toOk.lift hp w451 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 h3)
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 h3)
  · refine W1.walk hx.toOk.lift hp w468 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 h3)
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 h3)

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
