module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CRoot

/-!
# `Program::new`'s collect: the loop's head with nothing moved

`hd0_run`: from the loop's head with nothing moved (`hd0`), the first leaf (`rt`): the root a leaf,
or its descent a step at a time (`rd`) then by eight (`rx 0`). The panic at `.LBB188_346` (the
front's tag `0`) is not reached: the tag is set (`Tag`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.NodeD
  BTree.frontEdge)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none sb_not envAt_vars
  and7_toNat)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat}

/-- **The lazy root's descent, a step at a time, to the first leaf.** -/
theorem rd_run (hr : r.Ok rt S) (hS : fsz ≤ S) : ∀ m, ∀ g st, (g 82).toNat - (g 83).toNat = m →
    r.At S rd (PRd rt r cj) g st →
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S Coll.rt (PRt rt r cj) g' st') st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g st hm hA
    refine Eventually.bind (rd_step hr hS hA) fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2, hlt⟩ | h | ⟨g2, hA2⟩
    · exact ih _ (by omega) g2 st2 rfl hA2
    · exact .done _ h
    · exact rx_run hr hS _ g2 st2 rfl hA2

/-- The front's tag at the head's test. -/
theorem tag_test {c : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : Tag g) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 79) (.lit 1)) (.lit 0)).eval (c.envAt k g d) = false := by
  rw [c_odd]
  simp only [Sym.eval, envAt_vars]
  exact decide_eq_false (by unfold Tag at h; omega)

/-- **From the loop's head with nothing moved**: the first leaf, or the root's descent. -/
theorem hd0_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S hd0 (PHd0 rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S Coll.rt (PRt rt r cj) g' st') ∨
      (∃ g', r.At S (rx 0) (PRx rt r cj 0) g' st') ∨ (∃ g', r.At S rd (PRd rt r cj) g' st')) st := by
  obtain ⟨t, hh, D, live, hcs, hc0, h69, h70, h78, htag⟩ := hA.p
  have hsh := hcs.2.1
  have hSh := shapeAt_of_pshape t hh none hsh
  have hrootL : ∀ n, (t.addr, n) ∈ BTree.nodeBlocks progGeom t →
      BTree.Live (BTree.restBlocks progGeom t 0) [] (t.addr, n) := fun n hn =>
    ⟨by rw [ProverAsm.Bus.X64.BTree.restBlocks_zero]; exact hn, List.not_mem_nil⟩
  have hd1 : ∀ g' : Nat → BitVec 64, g' 74 = 0 →
      g' 78 = BinOp.apply .sub .W64 (g 78) (BitVec.ofNat 64 1) → Hd1 t 0 g' := by
    intro g' h74 h78'
    refine ⟨hc0, h74, ?_⟩
    rw [h78', h78]
    apply BitVec.eq_of_toNat_eq
    have : t.count < 2 ^ 64 := by have := hcs.2.2.2.1; omega
    rw [sub_toNat' (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; simp; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    omega
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wHd0 ⟨trivial, trivial, trivial, trivial, trivial,
    trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `.LBB188_346`: the tag is set
    simp only [CondsOk, AllOf, tag_test htag] at hc
    cases hc.1
  · -- a leaf root
    simp only [CondsOk, AllOf, c_zero] at hc
    have h0 : hh = 0 := by rw [← h70]; exact of_decide_eq_true hc.1
    subst h0
    let σ : List (Nat × Sym) := (74, .lit 0) :: (75, .var 69) :: σH0
    have hg : ∀ q, q ≠ 74 → q ≠ 75 → q ≠ 78 → gOf σ (hd0.envAt r.k g st.data) q = g q := fun q a b c =>
      gOf_none (by simp [σ, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr c])
    have h75 : gOf σ (hd0.envAt r.k g st.data) 75 = t.addr := by rw [gOf_some rfl]; exact h69
    have hmem := root_mem hSh
    simp only [↓reduceIte] at hmem
    have hreg := one_reg (B := Coll.rt) rfl rfl (g' := gOf σ (hd0.envAt r.k g st.data))
      (cs_nb hcs (hrootL _ hmem)) (by decide) le_rfl h75
    refine .done _ (.inl ⟨_, next_c (B := Coll.rt) (σ := σ) hr hS hA (by decide +kernel) (by decide +kernel)
      hm hpc e_h0_rt (keys_none (by decide)) (l1 := hd0.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (List.append_nil _).symm cov_h0_rt rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨t, 0, D, live, cs_frame hr hS hA rfl hcs hm ww_h0_1 fun j hj => hg j (by revert j; decide)
        (by revert j; decide) (by revert j; decide),
        hd1 _ (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; rfl), ?_, ?_⟩⟩)
    · rw [h75, ((ProverAsm.Bus.X64.BTree.descend hSh).1 rfl).1]; rfl
    · rw [((ProverAsm.Bus.X64.BTree.descend hSh).1 rfl).1]
  · -- a height below eight, a multiple of eight, not zero: none
    simp only [CondsOk, AllOf, c_zero, c_lt8, c_and7, envAt_vars, Sym.eval] at hc
    have := of_decide_eq_true hc.1
    have := of_decide_eq_true hc.2.1
    have := of_decide_eq_false hc.2.2.1
    omega
  · -- the descent by eight
    simp only [CondsOk, AllOf, c_zero, c_lt8, c_and7, envAt_vars, Sym.eval] at hc
    have h8 : ¬(g 70).toNat < 8 := of_decide_eq_false hc.1
    have h7 : (g 70).toNat % 8 = 0 := of_decide_eq_true hc.2.1
    let σ : List (Nat × Sym) := (74, .lit 0) :: (75, .var 69) :: (82, .var 70) :: σH0
    have hg : ∀ q, q ≠ 74 → q ≠ 75 → q ≠ 78 → q ≠ 82 → gOf σ (hd0.envAt r.k g st.data) q = g q :=
      fun q a b c e => gOf_none (by simp [σ, List.lookup_cons, beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr e])
    have h75 : gOf σ (hd0.envAt r.k g st.data) 75 = t.addr := by rw [gOf_some rfl]; exact h69
    have h82 : gOf σ (hd0.envAt r.k g st.data) 82 = g 70 := by rw [gOf_some rfl]; rfl
    have hmem := root_mem hSh
    simp only [show ¬hh = 0 by omega, ↓reduceIte] at hmem
    have hreg := one_reg (B := rx 0) rfl rfl (g' := gOf σ (hd0.envAt r.k g st.data))
      (cs_nb hcs (hrootL _ hmem)) (by decide) (by simp only; omega) h75
    refine .done _ (.inr (.inl ⟨_, next_c (B := rx 0) (σ := σ) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_h0_rx (keys_none (by decide)) (l1 := hd0.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm cov_h0_rx rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨t, hh, D, live, cs_frame hr hS hA rfl hcs hm ww_h0_2 fun j hj => hg j (by revert j; decide)
        (by revert j; decide) (by revert j; decide) (by revert j; decide),
        hd1 _ (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; rfl),
        by rw [h82]; exact Nat.dvd_of_mod_eq_zero h7, by rw [h82]; omega,
        by rw [h82, h75, Nat.sub_zero, h70]; exact root_nodeD hSh⟩⟩))
  · -- the descent a step at a time
    simp only [CondsOk, AllOf, c_zero, c_and7, envAt_vars, Sym.eval] at hc
    have h7 : ¬(g 70).toNat % 8 = 0 := of_decide_eq_false hc.1
    let σ : List (Nat × Sym) :=
      (74, .lit 0) :: (75, .var 69) :: (83, .lit 0) :: (82, .bin .and .W64 (.var 70) (.lit 7)) :: σH0
    have hg : ∀ q, q ≠ 74 → q ≠ 75 → q ≠ 78 → q ≠ 82 → q ≠ 83 →
        gOf σ (hd0.envAt r.k g st.data) q = g q := fun q a b c e f =>
      gOf_none (by simp [σ, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr f])
    have h75 : gOf σ (hd0.envAt r.k g st.data) 75 = t.addr := by rw [gOf_some rfl]; exact h69
    have h82 : (gOf σ (hd0.envAt r.k g st.data) 82).toNat = (g 70).toNat % 8 := by
      rw [gOf_some rfl]; exact and7_toNat (g 70)
    have h83 : gOf σ (hd0.envAt r.k g st.data) 83 = 0 := by rw [gOf_some rfl]; rfl
    have hmem := root_mem hSh
    simp only [show ¬hh = 0 by omega, ↓reduceIte] at hmem
    have hreg := one_reg (B := rd) rfl rfl (g' := gOf σ (hd0.envAt r.k g st.data))
      (cs_nb hcs (hrootL _ hmem)) (by decide) (by simp only; omega) h75
    refine .done _ (.inr (.inr ⟨_, next_c (B := rd) (σ := σ) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_h0_rd (keys_none (by decide)) (l1 := hd0.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm cov_h0_rd rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨t, hh, D, live, cs_frame hr hS hA rfl hcs hm ww_h0_3 fun j hj => hg j (by revert j; decide)
        (by revert j; decide) (by revert j; decide) (by revert j; decide) (by revert j; decide),
        hd1 _ (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; rfl),
        by rw [hg 70 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h70,
        by rw [h83, h82]; show 0 < _; omega, by rw [h82, h70],
        by rw [h83, h75]; exact root_nodeD hSh⟩⟩))

/-- **From the loop's head with nothing moved, the first leaf.** -/
theorem hd0_run (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S hd0 (PHd0 rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S Coll.rt (PRt rt r cj) g' st') st := by
  refine Eventually.bind (hd0_step hr hS hA) fun st2 h2 => ?_
  rcases h2 with h | ⟨g2, hA2⟩ | ⟨g2, hA2⟩
  · exact .done _ h
  · exact rx_run hr hS _ g2 st2 rfl hA2
  · exact rd_run hr hS _ g2 st2 rfl hA2

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
