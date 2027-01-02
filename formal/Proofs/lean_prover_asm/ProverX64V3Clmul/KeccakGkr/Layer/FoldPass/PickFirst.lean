module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickKit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: after a row's first division (x86-64)

`first_pick`: to the second division, of one other row or of three. No slice check's panic is reached.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

sym_walk w147 := run code jt cuts 147 frS
sym_walk w188 := run code jt cuts 188 frS

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- **After the first division.** -/
theorem first_pick (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 147) ∨ st.pc = Host.addrOf (k + 188))
    (h : DivSt x P W T a v t j (rowU W P t j 0) (fun m ↦ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0) ∧
      ((reg m .r8).toNat = 0 ↔ rowU W P t j 0 < 2 ^ 32 ∧ W.fromM < 2 ^ 32)) st.data) :
    Eventually (x.tr bs) (fun s ↦
      W.nE = 2 ∧ AtDiv x P W T a v t j k 207 263 (rowU W P t j 1) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0)) s ∨
      W.nE = 4 ∧ AtDiv x P W T a v t j k 169 223 (rowU W P t j 1) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0)) s) st := by
  have hE := hx.inv.2.2.2.2.2.2.1
  obtain ⟨q, r, V⟩ := vals hx ht hj (b := 0) (by omega) h (rs := []) (ro := [])
  obtain ⟨b1, -⟩ := hx.bound ht hj (b := 1) (by omega)
  have W1 := h.row.win hx hb
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.row.rsp
  have eu : rowU W P t j 1 = rowU W P t j 0 + 1 := rfl
  have even : W.nE = 2 → rowU W P t j 0 % 2 = 0 := fun h2 ↦ by unfold rowU; rw [h2]; omega
  have e9 : ((Sym.reg .r9).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = rowU W P t j 0 := (congrArg _ h.more.1).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have f8 : ((Sym.reg .r8).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = 0 ↔ rowU W P t j 0 < 4294967296 ∧ W.fromM < 4294967296 := h.more.2
  obtain ⟨n1, -⟩ := next_u (c := 1) e9 (by omega)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := V
  have v9a := fun h ↦ (v9 h).1
  have v10a := fun h ↦ (v10 h).1
  -- the leaves at the next division: for one other row, and for three
  have two : ∀ {S : SState} {s : MachineState} {y z : Sym}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → leafB S [(.rbx, y), (.rax, z), (.rdx, .lit 0)] = true →
      W.nE = 2 → y.eval (wenv st.data [(x.B, x.F)] [] 0) = rowPtr x W T (rowU W P t j 0) →
      (s.pc = Host.addrOf (k + 207) ∧ z = r9p 1 ∨ s.pc = Host.addrOf (k + 263) ∧ z = lo32 (r9p 1) ∧ rowU W P t j 0 < 2 ^ 32 ∧ W.fromM < 2 ^ 32) →
      W.nE = 2 ∧ AtDiv x P W T a v t j k 207 263 (rowU W P t j 1) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0)) s := fun {S s y z} h1 hS h2 hy hz ↦ by
    obtain ⟨k1, k2⟩ := leaf_row hx ht hj W1.wf h1 h.row hS
    have ev := even h2
    refine ⟨h2, k1, ?_, (k2 (.rax, z) (by simp)).trans ?_, k2 (.rdx, .lit 0) (by simp), (k2 (.rbx, y) (by simp)).trans hy⟩
    · rcases hz with ⟨z1, -⟩ | ⟨z1, -, z2⟩
      · exact .inl z1
      · exact .inr ⟨z1, by omega, z2.2⟩
    · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl, z2⟩
      · exact n1
      · exact trunc_u n1 (by omega)
  have four : ∀ {S : SState} {s : MachineState} {y z : Sym}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → leafB S [(.rbx, y), (.rax, z), (.rdx, .lit 0), (.r9, .reg .r9)] = true →
      W.nE ≠ 2 → y.eval (wenv st.data [(x.B, x.F)] [] 0) = rowPtr x W T (rowU W P t j 0) →
      (s.pc = Host.addrOf (k + 169) ∧ z = r9p 1 ∨ s.pc = Host.addrOf (k + 223) ∧ z = r9p 1 ∧ (rowU W P t j 0 + 1) % 18446744073709551616 < 4294967296 ∧ W.fromM < 4294967296) →
      W.nE = 4 ∧ AtDiv x P W T a v t j k 169 223 (rowU W P t j 1) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0)) s :=
    fun {S s y z} h1 hS h2 hy hz ↦ by
      obtain ⟨k1, k2⟩ := leaf_row hx ht hj W1.wf h1 h.row hS
      refine ⟨by omega, k1, ?_, (k2 (.rax, z) (by simp)).trans ?_, k2 (.rdx, .lit 0) (by simp), (k2 (.rbx, y) (by simp)).trans hy,
        (k2 (.r9, .reg .r9) (by simp)).trans h.more.1⟩
      · rcases hz with ⟨z1, -⟩ | ⟨z1, -, z2⟩
        · exact .inl z1
        · exact .inr ⟨z1, by omega, z2.2⟩
      · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl, -⟩ <;> exact n1
  rcases hpc with hpc | hpc
  · refine W1.walk hx.toOk.lift hp w147 (ret := 0) hpc hm (by ats)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;> ev [v1, v2, v3, v4, v5, v6, v7, e9, f8] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
  · refine W1.walk hx.toOk.lift hp w188 (ret := 0) hpc hm (by ats)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;> ev [v1, v2, v3, v4, v5, v6, v7, e9, f8] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
      | exact .done _ (.inl (two h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inl ⟨h3, rfl⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v9 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))
      | exact .done _ (.inr (four h1 (by decide +kernel) (by omega) (v10 (by omega)).2 (.inr ⟨h3, rfl, by omega⟩)))


end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
