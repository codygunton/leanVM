module

public import ProverAsm.Bus.X64.VFold.G3Walks
public import ProverAsm.Bus.X64.VFold.G3Step

/-!
# `vertical::fold`'s task: the second input group's search

The search for `16 (2 g + 1)` in the input's runs: the probe `p3` (`p3_step`), the last probe `f3`
(`f3_step`) and the run's end `e3` (`e3_step`). Covered, group `2 g + 1` is the identity (to `fo`);
not covered, rows go to `rw3`, groups past the end are the identity, the others are copied to 7168
(`memcpy`, to `fo`). Every edge keeps the first input group staged (`Q3.keep`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- `Q3` after an edge keeping `g` (ghost 31), `2 g + 1` (47) and the first input group staged. -/
theorem Q3.keep {σ : List (Nat × Sym)} (hσ : keeps400 σ = true) (h31 : σ.lookup 31 = none)
    (h47 : σ.lookup 47 = none) {c : Cut2} {g : Nat → BitVec 64} {d d' : MachineData}
    (hQ : Q3 S inputs dst i m0 g d) (hPh : Ph S inputs dst i m0 (gOf σ (c.envAt k g d)) d') :
    Q3 S inputs dst i m0 (gOf σ (c.envAt k g d)) d' := by
  have e31 : gOf σ (c.envAt k g d) 31 = g 31 := gOf_keep c σ h31
  exact { toPh := hPh,
          g47 := by rw [e31, gOf_keep c σ h47]; exact hQ.g47,
          st1 := by rw [st1_keep fun q hq => keeps400_lookup hσ hq, e31]; exact hQ.st1 }

/-- The first input group staged at `G`, whose ghosts from 400 and `g` are `g`'s. -/
theorem Q3.st1_of {g G : Nat → BitVec 64} {d : MachineData} (hQ : Q3 S inputs dst i m0 g d)
    (hG : ∀ q < 192, G (400 + q) = g (400 + q)) (h31 : G 31 = g 31) :
    groupOf (stG G 400) = (vIn inputs (task inputs i).1).get (2 * (G 31).toNat) := by
  rw [h31, ← hQ.st1]
  congr 1
  funext v kk jj
  exact hG _ (by omega)

/-- `Pfo` with group `2 g + 1` the identity, after an edge from a cut with `Q3` staging it. -/
theorem pfo_ones {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} (hQ : Q3 S inputs dst i m0 g d)
    (hPh : Ph S inputs dst i m0 (gOf (onesσ 600) (A.envAt k g d)) d')
    (hget : (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1) = Vertical.onesGroup) :
    Pfo S inputs dst i m0 (gOf (onesσ 600) (A.envAt k g d)) d' := by
  have k31 : gOf (onesσ 600) (A.envAt k g d) 31 = g 31 := gOf_keep A _ (onesσ600_low (by decide))
  exact { toPh := hPh,
          st1 := hQ.st1_of (fun q hq => gOf_keep A _ (onesσ600_low (by omega))) k31,
          st2 := by rw [stG_ones (fun q hq => onesσ_res 600 hq) hQ.one, k31, hget] }

/-- `Pfo` after the copy of group `2 g + 1` to 7168 from a cut with `Q3`. -/
theorem pfo_copy {g G : Nat → BitVec 64} {d d' : MachineData} (hQ : Q3 S inputs dst i m0 g d)
    (hPh : Ph S inputs dst i m0 G d') (hG : ∀ j < 600, G j = g j)
    (hst : groupOf (stG G 600) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1)) :
    Pfo S inputs dst i m0 G d' :=
  { toPh := hPh, st1 := hQ.st1_of (fun q hq => hG _ (by omega)) (hG 31 (by decide)),
    st2 := by rw [hG 31 (by decide)]; exact hst }

/-! ## The probe -/

/-- **The second input group's probe**: the search halves its range, to the probe again or, one
run left, to the last probe. -/
theorem p3_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)

    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) p3
      (fun g d => Pp3 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCXlt k S inputs dst i m0 X p3 Pp3 (g 41).toNat st ∨
      AtCX k S inputs dst i m0 X f3 Pf3 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨-, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, hs, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hmid := hP.mid_lt
  have hb15 : (p3.envAt k g st.data).base 15 =
      off (ibuf m0 (task inputs i).1) (16 * ((g 40).toNat + (g 41).toNat / 2)) := by
    rw [Env.base_eq (show (p3.envAt k g st.data).regions[15]? = some (g 44, 16) from rfl), hP.run]
  obtain ⟨hagain, hlast⟩ := probe_step (A := p3) (k := k) (d := st.data) hP.toProbe hs hlen
    (by omega) (rng_obj hrs hw hmid).2.1.1 ((rng_load hpre (by omega) hP.mem rfl hrs hw hmid).1 hb15)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wP3 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hQ := hagain hc.1
    have hobj := (rng_obj hrs hw hQ.mid_lt).1
    rw [← hQ.run] at hobj
    obtain ⟨G, hG⟩ := to_run hpre hS rfl rfl rfl hA hP.toPh (σ := σP1) (by decide) rfl (keepsM_none (by decide))
      (n := 16) (by decide) rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl hobj p3_again_ok.1
      p3_again_ok.2 hm hpc hX hx (P' := fun G d => Pp3 S inputs dst i m0 G d ∧ (G 41).toNat < (g 41).toNat)
      fun hPh => ⟨{ toQ3 := hP.toQ3.keep (by decide) rfl rfl hPh, toProbe := hQ }, probe_drop hP.toProbe⟩
    exact .done _ (.inl ⟨G, { hG with p := ⟨hG.p.1.1, hG.p.2⟩ }, hG.p.1.2⟩)
  · have hQ := hlast hc.1
    have hobj := (rng_obj hrs hw hQ.lt).1
    rw [← hQ.run] at hobj
    exact .done _ (.inr (to_run hpre hS rfl rfl rfl hA hP.toPh (σ := σP2) (by decide) rfl (keepsM_none (by decide)) (n := 16)
      (by decide) rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl hobj p3_last_ok.1 p3_last_ok.2
      hm hpc hX hx fun hPh => { toQ3 := hP.toQ3.keep (by decide) rfl rfl hPh, toLast := hQ }))

/-! ## The last probe -/

/-- The search's last test at `f3`. -/
theorem f3_search (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f3 (Pf3 S inputs dst i m0) g st) :
    (CmpOp.apply .eq .W64 (idxS.eval (f3.envAt k g st.data)) (BitVec.ofNat 64 0) = true →
      Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat + 1)) (16 * (2 * (g 31).toNat + 1) + 16) = false) ∧
    (CmpOp.apply .eq .W64 (idxS.eval (f3.envAt k g st.data)) (BitVec.ofNat 64 0) = false →
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat + 1))
        (gOf σE (f3.envAt k g st.data))) := by
  have hP := hA.p
  obtain ⟨-, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, hs, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hbl := hP.toLast.lt
  have hb15 : (f3.envAt k g st.data).base 15 = off (ibuf m0 (task inputs i).1) (16 * (g 39).toNat) := by
    rw [Env.base_eq (show (f3.envAt k g st.data).regions[15]? = some (g 44, 16) from rfl), hP.run]
  exact last_step (A := f3) (k := k) (d := st.data) hP.toLast hs hlen (by omega) (rng_obj hrs hw hbl).2.1.1
    ((rng_load hpre (by omega) hP.mem rfl hrs hw hbl).1 hb15) (t38 := .bin .add .W64 (.lit 16) (.var 38)) (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 38) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hP.ps, ← BitVec.ofNat_add, Nat.add_comm])

/-- **The second input group's last probe**: the index 0 (not covered: rows, groups past the end,
or copied), else to the run's end. -/
theorem f3_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f3
      (fun g d => Pf3 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw3 Prw3 st ∨ AtCX k S inputs dst i m0 X fo Pfo st ∨
      AtCX k S inputs dst i m0 X e3 Pe3 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨-, h31, -, -, -, -, -, -, l0, -, l16, -, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  obtain ⟨hnone, hend⟩ := f3_search hpre hS (at2_fst hA)
  let env := f3.envAt k g st.data
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wF3 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- not covered, rows
    have c1 := hc.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    rw [l0] at c1
    obtain ⟨v, hv⟩ := tag_rows _ c1
    obtain ⟨r48, r49⟩ := rows_of hpre hS rfl rfl rfl hA hP.toPh (σ := σRw) rfl rfl hv
    exact .done _ (.inl (to_loop hpre hS rfl rfl rfl hA hP.toPh σRw_ok.1 σRw_ok.2 (keepsM_none (by decide)) rfl rfl rfl f3_rw.1 f3_rw.2
      hm hpc hX hx fun hPh =>
        { toQ3 := hP.toQ3.keep (by decide) rfl rfl hPh,
          nc := by rw [gOf_keep f3 σRw rfl]; exact hnone hc.2.1,
          rows := ⟨v, hv, r48, r49⟩ }))
  · -- not covered, groups past the end
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 47) (env.load 14 16 8)) = true at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hP.g47, ultN (by omega) hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ (.inr (.inl (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := onesσ 600)
      (fun j hj => onesσ600_low (by omega)) (onesσ600_low (by decide))
      (fun j hj => onesσ600_low (by omega)) rfl rfl rfl f3_past.1 f3_past.2 hm hpc hX hx
      fun hPh => pfo_ones hP.toQ3 hPh (get_past hd (hnone hc.2.2.1) (by omega)))))
  · -- not covered, groups: the copy
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 47) (env.load 14 16 8)) = false at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hP.g47, ultN (by omega) hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    obtain ⟨rdi, rdx, rsp, rsi, -⟩ := f3e3_regs
    exact Eventually.monoR (copy_grp (B := fo) (P' := Pfo S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA
      hP.toPh hm hpc (o := 7168) (b := 600) (by decide) (by decide) rdi rdx rsp rsi hP.g47 (σ := [])
      (fun _ _ => rfl) rfl (fun _ _ => rfl) rfl rfl rfl f3_cpy.1 f3_cpy.2 hd (hnone hc.2.2.1) c1 hX hx
      fun G d hPh hG hst => pfo_copy hP.toQ3 hPh hG hst) fun _ h => .inr (.inl h)
  · -- the run's end
    have hQ := hend hc.1
    have hobj := obj_sub (rng_obj hrs hw hQ.lt).1 (o := 8) (n' := 8) (by omega) (by decide)
    rw [off_off, ← hQ.run] at hobj
    have he : Sym.eval (e3.envAt k (gOf σE env) st'.data)
        (.bin .add .W64 (.bin .add .W64 (.var 37) (.var 43)) (.lit 18446744073709551608)) = gOf σE env 44 := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (gOf σE env 37) (gOf σE env 43))
        (BitVec.ofNat 64 18446744073709551608) = (sv σE 44).eval env
      rfl
    exact .done _ (.inr (.inr (to_run (B := e3) hpre hS rfl rfl rfl hA hP.toPh (σ := σE) (by decide) rfl (keepsM_none (by decide)) (n := 8)
      (by decide) rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl he hobj f3_end.1 f3_end.2
      hm hpc hX hx fun hPh => { toQ3 := hP.toQ3.keep (by decide) rfl rfl hPh, toEnd := hQ })))

/-! ## The run's end -/

/-- **The second input group's run's end**: covered, the identity (to `fo`); not covered, rows,
groups past the end, or copied. -/
theorem e3_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) e3
      (fun g d => Pe3 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw3 Prw3 st ∨ AtCX k S inputs dst i m0 X fo Pfo st)
      st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨-, h31, -, -, -, -, -, -, l0, -, l16, -, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  let env := e3.envAt k g st.data
  have hj := hP.toEnd.lt
  have hb15 : env.base 15 = off (ibuf m0 (task inputs i).1)
      (16 * (pp (tOnes inputs i) (16 * (2 * (g 31).toNat + 1)) - 1) + 8) := by
    rw [Env.base_eq (show env.regions[15]? = some (g 44, 8) from rfl), hP.run]
  have hcov := end_test (A := e3) (k := k) (d := st.data) hP.toEnd (by omega) (rng_obj hrs hw hj).2.2.1
    ((rng_load hpre (by omega) hP.mem rfl hrs hw hj).2 hb15)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wE3 ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- covered: the identity
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) = true at c
    rw [hcov, Bool.not_not] at c
    exact .done _ (.inr (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := onesσ 600)
      (fun j hj => onesσ600_low (by omega)) (onesσ600_low (by decide))
      (fun j hj => onesσ600_low (by omega)) rfl rfl rfl e3_ones.1 e3_ones.2 hm hpc hX hx
      fun hPh => pfo_ones hP.toQ3 hPh (get_cov c)))
  · -- not covered, rows
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    change (!CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) = false at c2
    rw [hcov, Bool.not_not] at c2
    rw [l0] at c1
    obtain ⟨v, hv⟩ := tag_rows _ c1
    obtain ⟨r48, r49⟩ := rows_of hpre hS rfl rfl rfl hA hP.toPh (σ := σRw) rfl rfl hv
    exact .done _ (.inl (to_loop hpre hS rfl rfl rfl hA hP.toPh σRw_ok.1 σRw_ok.2 (keepsM_none (by decide)) rfl rfl rfl e3_rw.1 e3_rw.2
      hm hpc hX hx fun hPh =>
        { toQ3 := hP.toQ3.keep (by decide) rfl rfl hPh,
          nc := by rw [gOf_keep e3 σRw rfl]; exact c2,
          rows := ⟨v, hv, r48, r49⟩ }))
  · -- not covered, groups past the end
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (g 47) (env.load 14 16 8)) = true at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change (!CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) = false at c3
    rw [hcov, Bool.not_not] at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hP.g47, ultN (by omega) hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ (.inr (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := onesσ 600)
      (fun j hj => onesσ600_low (by omega)) (onesσ600_low (by decide))
      (fun j hj => onesσ600_low (by omega)) rfl rfl rfl e3_past.1 e3_past.2 hm hpc hX hx
      fun hPh => pfo_ones hP.toQ3 hPh (get_past hd c3 (by omega))))
  · -- not covered, groups: the copy
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (g 47) (env.load 14 16 8)) = false at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change (!CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) = false at c3
    rw [hcov, Bool.not_not] at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hP.g47, ultN (by omega) hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    obtain ⟨-, -, -, -, rdi, rdx, rsp, rsi⟩ := f3e3_regs
    exact Eventually.monoR (copy_grp (B := fo) (P' := Pfo S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA
      hP.toPh hm hpc (o := 7168) (b := 600) (by decide) (by decide) rdi rdx rsp rsi hP.g47 (σ := [])
      (fun _ _ => rfl) rfl (fun _ _ => rfl) rfl rfl rfl e3_cpy.1 e3_cpy.2 hd c3 c1 hX hx
      fun G d hPh hG hst => pfo_copy hP.toQ3 hPh hG hst) fun _ h => .inr h

end

end

end ProverAsm.Bus.X64.VFold
