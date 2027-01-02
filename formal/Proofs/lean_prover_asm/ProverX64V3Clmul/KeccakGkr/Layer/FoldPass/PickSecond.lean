module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickKit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: after a row's second division (x86-64)

`second2_pick`: to `fold_row`, for one other row; `second4_pick`: to the third division, for three. No slice check's panic is reached.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

sym_walk w208 := run code jt cuts 208 frS
sym_walk w264 := run code jt cuts 264 frS
sym_walk w170 := run code jt cuts 170 sEq
sym_walk w224 := run code jt cuts 224 sEq

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- **After the second division, for one other row**: to `fold_row`. -/
theorem second2_pick (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) (h2 : W.nE = 2) {X : MachineData → Prop}
    (hX : ∀ m m' : MachineData, reg m' .rbx = reg m .rbx → X m → X m') {st : MachineState} (hpc : st.pc = Host.addrOf (k + 208) ∨ st.pc = Host.addrOf (k + 264))
    (h : DivSt x P W T a v t j (rowU W P t j 1) X st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 275) ∧ RowSt x P W T a v t j s.data ∧ X s.data ∧
      reg s.data .rax + reg s.data .rdi * 8#64 = rowPtr x W T (rowU W P t j 1)) st := by
  obtain ⟨q, r, V⟩ := vals hx ht hj (b := 1) (by omega) h (rs := []) (ro := [])
  have W1 := h.row.win hx hb
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.row.rsp
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := V
  have v9a := fun h ↦ (v9 h).1
  have v10a := fun h ↦ (v10 h).1
  have fin : ∀ {S : SState} {s : MachineState} {o : Nat} {z : Sym}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data →
      leafB S [(.rbx, .reg .rbx), (.rax, .load 0 o 8), (.rdi, z)] = true → s.pc = Host.addrOf (k + 275) →
      (Sym.bin .add .W64 (.load 0 o 8) (.bin .mul .W64 z (.lit 8))).eval (wenv st.data [(x.B, x.F)] [] 0) = rowPtr x W T (rowU W P t j 1) →
      s.pc = Host.addrOf (k + 275) ∧ RowSt x P W T a v t j s.data ∧ X s.data ∧ reg s.data .rax + reg s.data .rdi * 8#64 = rowPtr x W T (rowU W P t j 1) :=
    fun {S s o z} h1 hS hpc' hz ↦ by
      obtain ⟨k1, k2⟩ := leaf_row hx ht hj W1.wf h1 h.row hS
      refine ⟨hpc', k1, hX _ _ (k2 (.rbx, .reg .rbx) (by simp)) h.more, ?_⟩
      rw [k2 (.rax, .load 0 o 8) (by simp), k2 (.rdi, z) (by simp), ← hz]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rcases hpc with hpc | hpc
  · refine W1.walk hx.toOk.lift hp w208 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) h3 (v9 (by omega)).2)
      | exact .done _ (fin h1 (by decide +kernel) h3 (v10 (by omega)).2)
  · refine W1.walk hx.toOk.lift hp w264 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) h3 (v9 (by omega)).2)
      | exact .done _ (fin h1 (by decide +kernel) h3 (v10 (by omega)).2)

/-- **After the second division, for three other rows.** -/
theorem second4_pick (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) (h4 : W.nE = 4) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 170) ∨ st.pc = Host.addrOf (k + 224))
    (h : DivSt x P W T a v t j (rowU W P t j 1) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0)) st.data) :
    Eventually (x.tr bs) (AtDiv x P W T a v t j k 246 430 (rowU W P t j 2) fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0) ∧
      reg m .r8 = rowPtr x W T (rowU W P t j 1) ∧ reg m .r12 = T.eqs) st := by
  obtain ⟨q, r, V⟩ := vals hx ht hj (b := 1) (by omega) h (rs := [(T.eqV, 24)]) (ro := [1])
  obtain ⟨b1, -⟩ := hx.bound ht hj (b := 2) (by omega)
  obtain ⟨eR, eW⟩ := hx.eqV (p := some a)
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (T.eqV, 24)] [1] :=
    h.row.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, T.eqV, 24)]) ⟨hx.toOk.locR, eR, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (T.eqV, 24)] [1] 0) sEq st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.row.rsp, trivial⟩ trivial trivial
    ⟨(h.row.body.mem.load (v := T.eqV) (by simp [lTask])).trans (ptr0 _).symm, trivial⟩
  have eu : rowU W P t j 2 = rowU W P t j 0 + 2 := rfl
  have e9 : ((Sym.reg .r9).eval (wenv st.data [(x.B, x.F), (T.eqV, 24)] [1] 0)).toNat = rowU W P t j 0 :=
    (congrArg _ h.more.2).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  obtain ⟨n1, -⟩ := next_u (c := 2) e9 (by omega)
  have e12 : (Sym.load 1 8 8).eval (wenv st.data [(x.B, x.F), (T.eqV, 24)] [1] 0) = T.eqs := ldW (b := T.eqV) rfl (eW h.row.body.mem)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := V
  have v9a := fun h ↦ (v9 h).1
  have v10a := fun h ↦ (v10 h).1
  have fin : ∀ {S : SState} {s : MachineState} {y : Sym}, Match (wenv st.data [(x.B, x.F), (T.eqV, 24)] [1] 0) S s.data →
      leafB S [(.rbx, .reg .rbx), (.rax, r9p 2), (.rdx, .lit 0), (.r9, .reg .r9), (.r8, y), (.r12, .load 1 8 8)] = true →
      y.eval (wenv st.data [(x.B, x.F), (T.eqV, 24)] [1] 0) = rowPtr x W T (rowU W P t j 1) →
      (s.pc = Host.addrOf (k + 246) ∨ s.pc = Host.addrOf (k + 430) ∧ (rowU W P t j 0 + 2) % 18446744073709551616 < 4294967296 ∧ W.fromM < 4294967296) →
      AtDiv x P W T a v t j k 246 430 (rowU W P t j 2) (fun m ↦ reg m .rbx = rowPtr x W T (rowU W P t j 0) ∧ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0) ∧
        reg m .r8 = rowPtr x W T (rowU W P t j 1) ∧ reg m .r12 = T.eqs) s := fun {S s y} h1 hS hy hpc' ↦ by
    obtain ⟨k1, k2⟩ := leaf_row hx ht hj W1.wf h1 h.row hS
    exact ⟨k1, hpc'.imp_right fun ⟨p1, p2, p3⟩ ↦ ⟨p1, by omega, p3⟩, (k2 (.rax, r9p 2) (by simp)).trans n1, k2 (.rdx, .lit 0) (by simp),
      (k2 (.rbx, .reg .rbx) (by simp)).trans h.more.1, (k2 (.r9, .reg .r9) (by simp)).trans h.more.2, (k2 (.r8, y) (by simp)).trans hy, (k2 (.r12, .load 1 8 8) (by simp)).trans e12⟩
  rcases hpc with hpc | hpc
  · refine W1.walk hx.toOk.lift hp w170 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7, e9] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inl h3))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inl h3))
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inr ⟨h3, by omega⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inr ⟨h3, by omega⟩))
  · refine W1.walk hx.toOk.lift hp w224 (ret := 0) hpc hm (by ats) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rintro s ⟨h1, c1, h3⟩ <;>
      ev [v1, v2, v3, v4, v5, v6, v7, e9] at c1
    all_goals first
      | (exfalso; omega)
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inl h3))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inl h3))
      | exact .done _ (fin h1 (by decide +kernel) (v9 (by omega)).2 (.inr ⟨h3, by omega⟩))
      | exact .done _ (fin h1 (by decide +kernel) (v10 (by omega)).2 (.inr ⟨h3, by omega⟩))

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
