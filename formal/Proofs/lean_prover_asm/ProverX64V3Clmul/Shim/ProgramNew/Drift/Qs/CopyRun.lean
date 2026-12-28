module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Copy

/-!
# `quicksort`: the right parts' copies, run

`copy1` and `copy2`: from after the `memcpy` of the left part to `rd1` and `rd2`, `cur` partitioned. The
first partition's right part holds the pivot, so it is not empty; the equal partition's may be: then the
function is done.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverX64V3Clmul.Isa.FieldKClosure04
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

theorem c_rc1 : WCut rc1 [(43, 32), (46, 32), (47, 64)]
    [(.var 43, 2, 0), (add64 (.var 44) (shl5 (.bin .xor .W64 (.var 40) cL)), 3, 0), (.var 42, 4, 32)] :=
  wcut_q _ _ _ _ _ _
theorem c_ro1 : WCut ro1 [(46, 32), (47, 32)]
    [(add64 (.var 44) (shl5 (.un .not .W64 (.var 40))), 2, 0),
      (add64 (add64 (.var 20) (.var 38)) (shl5 (.var 40)), 3, 0)] :=
  wcut_q _ _ _ _ _ _
theorem c_rd1 : WCut rd1 [] [] := wcut_q _ _ _ _ _ _
theorem c_rc2 : WCut rc2 [(43, 32), (46, 32), (47, 64)]
    [(.var 43, 2, 0), (add64 (.var 44) (shl5 (.bin .xor .W64 (.var 40) cL)), 3, 0), (.var 42, 4, 32)] :=
  wcut_q _ _ _ _ _ _
theorem c_ro2 : WCut ro2 [(46, 32), (47, 32)]
    [(add64 (.var 44) (shl5 (.un .not .W64 (.var 40))), 2, 0), (add64 (.var 48) (shl5 (.var 40)), 3, 0)] :=
  wcut_q _ _ _ _ _ _
theorem c_rd2 : WCut rd2 [] [] := wcut_q _ _ _ _ _ _

/-! ## The first partition's -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {st : MachineState}

/-- The odd entry. -/
theorem ro1_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h : AtQ rt σ S m0 k ro1 (PRo false m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k rd1 (PRd false m0 xs rm L A cur B)) st := by
  obtain ⟨g, hA⟩ := h
  exact At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRo1 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨_, leafN hb hS c_ro1.frame (c_ro1.got hA) c_rd1 hA hm hpc okRo1 rfl
      (ro_facts hb hS hK c_ro1 hA hm st_Ro10)⟩, trivial⟩

/-- Two entries. -/
theorem rc1_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) {i : Nat} (h : AtQ rt σ S m0 k rc1 (PRc false m0 xs rm L A cur B i) st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k rc1 (PRc false m0 xs rm L A cur B (i + 2)) s ∨
      AtQ rt σ S m0 k rd1 (PRd false m0 xs rm L A cur B) s) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_rc1.got hA
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRc1 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := rc_facts hb hS hK c_rc1 hA hm st_Rc10
    have hl := h.rgt.two.loop.size
    exact .done _ (.inl (to_rc hb hS hK h14 c_rc1.frame e18 c_rc1 hA hm hpc okRc1 rfl
      (rc_next h hbk h2 hx (by omega) e41 e42 e43 e46 hc.1)))
  · obtain ⟨pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := rc_facts hb hS hK c_rc1 hA hm st_Rc11
    have hl := h.rgt.two.loop.size
    obtain ⟨h3, h4⟩ := rc_end h (by omega) e41 hc.2.1 hc.1
    have h5 : i + 2 = Y.length := by have := of_decide_eq_true h4.symm; omega
    rw [h5] at hbk
    exact .done _ (.inr ⟨_, leafN hb hS c_rc1.frame e18 c_rd1 hA hm hpc okRc1Rd rfl
      ⟨pp, X, Y, h.rgt.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl, hbk⟩⟩)
  · obtain ⟨pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := rc_facts hb hS hK c_rc1 hA hm st_Rc11
    have hl := h.rgt.two.loop.size
    obtain ⟨h3, h4⟩ := rc_end h (by omega) e41 hc.2.1 hc.1
    have h5 : i + 3 = Y.length := by have := of_decide_eq_false h4.symm; omega
    have h6 : AtQ rt σ S m0 k ro1 (PRo false m0 xs rm L A cur B) s :=
      to_ro hb hS hK c_rc1.frame e18 c_ro1 hA hm hpc okRc1Ro rfl
        (fun _ _ _ h => by
          show BinOp.apply .add .W64 (gOf _ _ 20) (gOf _ _ 38) = _
          rw [h.two.loop.adr, h.two.cntB]; exact addR (by omega))
        (rc_odd h hbk h5 (by omega) e43)
    exact (ro1_step hp hS hb hK h6).mono fun _ h => .inr h

/-- **The first partition's right part copied back.** -/
theorem copy1 (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) (h : AtQ rt σ S m0 k cl1 (PCl false m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k rd1 (PRd false m0 xs rm L A cur B)) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_cl1.got hA
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hbk⟩ := hA.p
  have hl := h.loop.size
  have hsum := h.sum
  have hpos := h.pos
  have hbig := h.loop.big
  have ec : BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (X.length + 1) := by
    rw [ad, ofN h.cnt, ← BitVec.ofNat_add]
  obtain ⟨v44, v43⟩ := cl_vals hA h
  have v42 : BinOp.apply .add .W64 (g 24) (g 38) = Vo m0 (32 * (A.length + X.length) + 32) := by
    rw [h.loop.adr1, h.cntB]; exact addR (by omega)
  have v47 : BinOp.apply .add .W64 (g 20) (g 38) = Vo m0 (32 * (A.length + X.length)) := by
    rw [h.loop.adr, h.cntB]; exact addR (by omega)
  have ho : ∀ s, AtQ rt σ S m0 k ro1 (PRo false m0 xs rm L A cur B) s →
      Eventually (step1 Host.exe) (AtQ rt σ S m0 k rd1 (PRd false m0 xs rm L A cur B)) s := fun s h =>
    ro1_step hp hS hb hK h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wCl1 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : CmpOp.apply .eq .W64 (g 21) (g 32) = true := hc.1
    rw [eqN h.loop.len h.cnt, decide_eq_true_eq] at hc1
    simp only [pside, Bool.false_eq_true, ↓reduceIte] at hpos
    omega
  · have hc1 : CmpOp.apply .eq .W64 (g 21) (g 32) = false := hc.2.1
    have hc2 : (!CmpOp.apply .eq .W64 (g 21) (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1))) = true := hc.1
    rw [eqN h.loop.len h.cnt, decide_eq_false_iff_not] at hc1
    rw [ec, eqN h.loop.len (toN (by omega)), Bool.not_eq_true', decide_eq_false_iff_not] at hc2
    have h1 := to_rc hb hS hK h14 c_cl1.frame e18 c_rc1 hA hm hpc okCl1Rc rfl
      (cl_rc (g' := gOf σRc1 (cl1.envAt k g st.data)) h
        (back_leaf hb hS hK hA c_cl1.frame hm fr_Cl11 hl hsum (Nat.zero_le _) hbk) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ v44 rfl rfl rfl v42 v43
        (congrArg (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)) v43) (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
          (BinOp.apply .add .W64 (g 24) (g 38)) = _
        rw [v42]; exact subL rfl) (fun h => nomatch h))
    have h2 := copy_run (Rc := fun i => AtQ rt σ S m0 k rc1 (PRc false m0 xs rm L A cur B i)) (n := cur.length)
      (fun _ _ ⟨_, h⟩ => by
        obtain ⟨-, -, -, -, -, _, _, _, h, -⟩ := h.p
        have := h.lt
        have := h.rgt.two.sum
        omega) (fun _ _ h => rc1_step hp hS hb hK h14 h) _ 0 s le_rfl h1
    exact h2
  · have hc2 : (!CmpOp.apply .eq .W64 (g 21) (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1))) = false := hc.1
    rw [ec, eqN h.loop.len (toN (by omega)), Bool.not_eq_false', decide_eq_true_eq] at hc2
    exact ho s (to_ro hb hS hK c_cl1.frame e18 c_ro1 hA hm hpc okCl1Ro rfl
        (fun _ _ _ h => by
          show BinOp.apply .add .W64 (gOf _ _ 20) (gOf _ _ 38) = _
          rw [h.two.loop.adr, h.two.cntB]; exact addR (by omega))
      (cl_ro (g' := gOf σRo1 (cl1.envAt k g st.data)) h
        (back_leaf hb hS hK hA c_cl1.frame hm fr_Cl12 hl hsum (Nat.zero_le _) hbk) (by omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ v44 rfl rfl v43 v47 (fun h => nomatch h)))

end

/-! ## The equal partition's -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {st : MachineState}

/-- The odd entry. -/
theorem ro2_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h : AtQ rt σ S m0 k ro2 (PRo true m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k rd2 (PRd true m0 xs rm L A cur B)) st := by
  obtain ⟨g, hA⟩ := h
  exact At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRo2 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨_, leafN hb hS c_ro2.frame (c_ro2.got hA) c_rd2 hA hm hpc okRo2 rfl
      (ro_facts hb hS hK c_ro2 hA hm st_Ro20)⟩, trivial⟩

/-- Two entries. -/
theorem rc2_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) {i : Nat} (h : AtQ rt σ S m0 k rc2 (PRc true m0 xs rm L A cur B i) st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k rc2 (PRc true m0 xs rm L A cur B (i + 2)) s ∨
      AtQ rt σ S m0 k rd2 (PRd true m0 xs rm L A cur B) s) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_rc2.got hA
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRc2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := rc_facts hb hS hK c_rc2 hA hm st_Rc20
    have hl := h.rgt.two.loop.size
    exact .done _ (.inl (to_rc hb hS hK h14 c_rc2.frame e18 c_rc2 hA hm hpc okRc2 rfl
      (rc_next h hbk h2 hx (by omega) e41 e42 e43 e46 hc.1)))
  · obtain ⟨pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := rc_facts hb hS hK c_rc2 hA hm st_Rc21
    have hl := h.rgt.two.loop.size
    obtain ⟨h3, h4⟩ := rc_end h (by omega) e41 hc.2.1 hc.1
    have h5 : i + 2 = Y.length := by have := of_decide_eq_true h4.symm; omega
    rw [h5] at hbk
    exact .done _ (.inr ⟨_, leafN hb hS c_rc2.frame e18 c_rd2 hA hm hpc okRc2Rd rfl
      ⟨pp, X, Y, h.rgt.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl, hbk⟩⟩)
  · obtain ⟨pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := rc_facts hb hS hK c_rc2 hA hm st_Rc21
    have hl := h.rgt.two.loop.size
    obtain ⟨h3, h4⟩ := rc_end h (by omega) e41 hc.2.1 hc.1
    have h5 : i + 3 = Y.length := by have := of_decide_eq_false h4.symm; omega
    have h6 : AtQ rt σ S m0 k ro2 (PRo true m0 xs rm L A cur B) s :=
      to_ro hb hS hK c_rc2.frame e18 c_ro2 hA hm hpc okRc2Ro rfl
        (fun _ _ _ h => h.start rfl)
        (rc_odd h hbk h5 (by omega) e43)
    exact (ro2_step hp hS hb hK h6).mono fun _ h => .inr h

/-- **The equal partition's right part copied back.** -/
theorem copy2 (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) (h : AtQ rt σ S m0 k cl2 (PCl true m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k rd2 (PRd true m0 xs rm L A cur B) s ∨
      AtQ rt σ S m0 k x (fun _ d => ∃ ys, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) s) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_cl2.got hA
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hbk⟩ := hA.p
  have hl := h.loop.size
  have hsum := h.sum
  have hpos := h.pos
  have hbig := h.loop.big
  have ec : BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (X.length + 1) := by
    rw [ad, ofN h.cnt, ← BitVec.ofNat_add]
  obtain ⟨v44, v43⟩ := cl_vals hA h
  have v47 : BinOp.apply .add .W64 (g 38) (g 20) = Vo m0 (32 * (A.length + X.length)) := by
    rw [h.loop.adr, h.cntB]; exact addL (by omega)
  have ho : ∀ s, AtQ rt σ S m0 k ro2 (PRo true m0 xs rm L A cur B) s →
      Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k rd2 (PRd true m0 xs rm L A cur B) s ∨
      AtQ rt σ S m0 k x (fun _ d => ∃ ys, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) s) s := fun s h =>
    (ro2_step hp hS hb hK h).mono fun _ h => .inl h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wCl2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : CmpOp.apply .eq .W64 (g 21) (g 32) = true := hc.1
    rw [eqN h.loop.len h.cnt, decide_eq_true_eq] at hc1
    have hY : Y.length = 0 := by omega
    have hb1 := back_leaf hb hS hK hA c_cl2.frame hm fr_Cl20 hl hsum (Nat.zero_le _) hbk
    rw [← hY] at hb1
    refine .done _ (.inr ⟨_, leafN hb hS c_cl2.frame e18 c_x hA hm hpc okCl2X rfl
      ⟨A ++ X ++ (Y.reverse ++ B), ?_, (hb1.done hsum).1.all⟩⟩)
    obtain rfl := List.eq_nil_of_length_eq_zero hY
    have hq := h.perm
    rw [List.append_nil] at hq
    exact ((hq.append_left A).append_right B).trans h.loop.perm
  · have hc1 : CmpOp.apply .eq .W64 (g 21) (g 32) = false := hc.2.1
    have hc2 : (!CmpOp.apply .eq .W64 (g 21) (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1))) = true := hc.1
    rw [eqN h.loop.len h.cnt, decide_eq_false_iff_not] at hc1
    rw [ec, eqN h.loop.len (toN (by omega)), Bool.not_eq_true', decide_eq_false_iff_not] at hc2
    have h1 := to_rc hb hS hK h14 c_cl2.frame e18 c_rc2 hA hm hpc okCl2Rc rfl
      (cl_rc (g' := gOf σRc2 (cl2.envAt k g st.data)) h
        (back_leaf hb hS hK hA c_cl2.frame hm fr_Cl21 hl hsum (Nat.zero_le _) hbk) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ v44 rfl rfl rfl (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (g 38) (g 20)) = _
        rw [v47]; exact addL rfl) v43
        (congrArg (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)) v43) v47 (fun _ => v47))
    have h2 := copy_run (Rc := fun i => AtQ rt σ S m0 k rc2 (PRc true m0 xs rm L A cur B i)) (n := cur.length)
      (fun _ _ ⟨_, h⟩ => by
        obtain ⟨-, -, -, -, -, _, _, _, h, -⟩ := h.p
        have := h.lt
        have := h.rgt.two.sum
        omega) (fun _ _ h => rc2_step hp hS hb hK h14 h) _ 0 s le_rfl h1
    exact h2.mono fun _ h => .inl h
  · have hc2 : (!CmpOp.apply .eq .W64 (g 21) (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1))) = false := hc.1
    rw [ec, eqN h.loop.len (toN (by omega)), Bool.not_eq_false', decide_eq_true_eq] at hc2
    exact ho s (to_ro hb hS hK c_cl2.frame e18 c_ro2 hA hm hpc okCl2Ro rfl
        (fun _ _ _ h => h.start rfl)
      (cl_ro (g' := gOf σRo2 (cl2.envAt k g st.data)) h
        (back_leaf hb hS hK hA c_cl2.frame hm fr_Cl22 hl hsum (Nat.zero_le _) hbk) (by omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ v44 rfl rfl v43 v47 (fun _ => v47)))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
