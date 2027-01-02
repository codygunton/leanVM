module

public import ProverAsm.Bus.X64.VFold.N9
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.VFold.Local
public meta import ProverAsm.Bus.X64.VFold.N9
public meta import ProverAsm.Bus.X64.VFold.Search

/-!
# `vertical::fold`'s task: the end of the first input group's search

The last probe `f2` (`f2_step`) and the run's end `e2` (`e2_step`): input group `2 g` covered by
the input's runs is the identity (to `g2`); not covered, rows go to `rw2`, groups past the end are
the identity (to `g2`), the others are copied (`memcpy`, to `g2`). The edges are `N9`'s.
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

sym_walk wF2 := run code jumpTargets cuts f2.i f2.S
sym_walk wE2 := run code jumpTargets cuts e2.i e2.S

/-- At the run's end `e2`. -/
structure Pe2 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d,
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat)) g where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat)
  rc : g 46 = BitVec.ofNat 64 (tOnes inputs i).length

/-- The edge from `f2` to `e2`: `32 g + 16` as `s | 16`. -/
def σE2 : List (Nat × Sym) := σEof (.bin .or .W64 (.var 38) (.lit 16))

/-- The edges to the rows' path from the search: the rows and their count. -/
def σRw : List (Nat × Sym) := [(48, .load 14 8 8), (49, .load 14 16 8)]

/-- The edges to `g2` with the identity staged from the search. -/
def σOnes : List (Nat × Sym) := onesE (.var 47) (.var 37) (.var 46)

theorem or16 {x : Nat} (h : 32 * x + 16 < 2 ^ 64) :
    BitVec.ofNat 64 (32 * x) ||| BitVec.ofNat 64 16 = BitVec.ofNat 64 (32 * x + 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h, show 32 * x = x <<< 5 by rw [Nat.shiftLeft_eq]; ring,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide)]

theorem ult2 {x n : Nat} (hx : 2 * x < 2 ^ 64) (hn : n < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 * x)) (BitVec.ofNat 64 n) = decide (2 * x < n) := by
  rw [ProverAsm.Bus.X64.ProductsInto.bult, toNat_of hx, toNat_of hn]

/-- An input's group covered: the identity. -/
theorem get_cov {x : Vertical.Input} {g : Nat} (h : Vertical.covered x.ones (16 * g) (16 * g + 16) = true) :
    x.get g = Vertical.onesGroup := by
  unfold Vertical.Input.get
  rw [h]; rfl

theorem σRw_ok : (∀ j < 37, σRw.lookup j = none) ∧ σRw.lookup 99 = none := by
  refine ⟨fun j hj => ?_, rfl⟩
  interval_cases j <;> rfl

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- The groups' facts at a cut of the search: the input's group count fits. -/
theorem groups_size (hpre : VFoldPre rt S inputs r eq dst i inp m0) {gs : Array (Option Vertical.Group)}
    (hd : (vIn inputs (task inputs i).1).data = .groups gs) :
    dlenOf (vIn inputs (task inputs i).1) = gs.size ∧ gs.size < 2 ^ 64 := by
  obtain ⟨⟨-, hdat, -⟩, -, -⟩ := input_at hpre (task_facts hpre).2.2.2.2.2.2.1
  rw [hd] at hdat
  obtain ⟨-, p, -, -, hnw, -⟩ := hdat
  unfold NoWrap at hnw
  exact ⟨by unfold dlenOf; rw [hd], by omega⟩


/-! ## The last probe -/

omit [Host] in
theorem f2_rw : edgeOk2 σRw f2 rw2 15 wF2.S0 dirtyB = true ∧
    (f2.dirty ++ dirtyB).all (covered σRw [] f2 rw2) = true := by
  heavy_decide

omit [Host] in
theorem f2_past : edgeOk2 σOnes f2 g2 15 wF2.S1 dirtyB = true ∧
    (f2.dirty ++ dirtyB).all (covered σOnes [] f2 g2) = true := by
  heavy_decide

omit [Host] in
theorem f2_cpy : callOk2 [] [] (resS 5632 400) f2 g2 15 wF2.S2 dirtyC [(8, 5632, 5632 + 1536)] [] = true ∧
    (f2.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all (covered [] (exOf [] (resS 5632 400)) f2 g2) = true := by
  heavy_decide

omit [Host] in
theorem f2_end : edgeOk2 σE2 f2 e2 15 wF2.S3 dirtyB = true ∧
    (f2.dirty ++ dirtyB).all (covered σE2 [] f2 e2) = true := by
  heavy_decide

/-- The search's last test at `f2`. -/
theorem f2_search (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f2 (Pf2 S inputs dst i m0) g st) :
    (CmpOp.apply .eq .W64 (idxS.eval (f2.envAt k g st.data)) (BitVec.ofNat 64 0) = true →
      Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false) ∧
    (CmpOp.apply .eq .W64 (idxS.eval (f2.envAt k g st.data)) (BitVec.ofNat 64 0) = false →
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat))
        (gOf σE2 (f2.envAt k g st.data))) := by
  have hP := hA.p
  obtain ⟨-, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, hs, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hbl := hP.toLast.lt
  have hb15 : (f2.envAt k g st.data).base 15 = off (ibuf m0 (task inputs i).1) (16 * (g 39).toNat) := by
    rw [Env.base_eq (show (f2.envAt k g st.data).regions[15]? = some (g 44, 16) from rfl), hP.run]
  exact last_step (A := f2) (k := k) (d := st.data) hP.toLast hs hlen (by omega) (rng_obj hrs hw hbl).2.1.1
    ((rng_load hpre (by omega) hP.mem rfl hrs hw hbl).1 hb15) (t38 := .bin .or .W64 (.var 38) (.lit 16)) (by
      show BinOp.apply .or .W64 (g 38) (BitVec.ofNat 64 16) = _
      rw [hP.ps, show BinOp.apply .or .W64 = fun x y => x ||| y by funext x y; simp [BinOp.apply, low, ext],
        show 16 * (2 * (g 31).toNat) = 32 * (g 31).toNat by ring]
      exact or16 (by omega))

/-- `f2`'s leaf to the run's end. -/
theorem f2_toEnd (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f2 (fun g d => Pf2 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (f2.envAt k g st.data) wF2.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + e2.i))
    (hQ : End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat))
      (gOf σE2 (f2.envAt k g st.data))) :
    AtCX k S inputs dst i m0 X e2 Pe2 st' := by
  have hP := hA.p.1
  obtain ⟨-, -, h21, h17, h5, h30, hM', hk, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hobj := obj_sub (rng_obj hrs hw hQ.lt).1 (o := 8) (n' := 8) (by omega) (by decide)
  rw [off_off, ← hQ.run] at hobj
  exact ⟨_, hA.next (B := e2) (H' := Hv inputs dst i m0) (P' := fun G d => Pe2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σE2) (p := 15) (lim := dirtyB) f2_end.1
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := e2) (k := k) (G := gOf σE2 (f2.envAt k g st.data)) (d := st'.data) rfl rfl
      hP.loc h21
      (by rw [Env.base_eq (show (e2.envAt k (gOf σE2 (f2.envAt k g st.data)) st'.data).regions[11]? =
        some (g 26, 192) from rfl)]; exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) f2_end.2 h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (edgeOk2_within f2_end.1)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep f2 σE2 (by interval_cases j <;> rfl)) rfl,
      toEnd := hQ, g47 := hP.g47, rc := hP.rc },
      x_next hpre hS rfl hA hP.loc hm (edgeOk2_within f2_end.1) (by decide) hX hA.p.2⟩⟩

/-- **The first input group's last probe**: the index 0 (not covered: rows, groups past the end,
or copied), else to the run's end. -/
theorem f2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f2 (fun g d => Pf2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw2 Prw2 st ∨
      AtCX k S inputs dst i m0 X g2 Pg2 st ∨ AtCX k S inputs dst i m0 X e2 Pe2 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨-, h31, -, -, -, -, -, -, l0, -, l16, -, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hnone, hend⟩ := f2_search hpre hS (at2_fst hA)
  let env := f2.envAt k g st.data
  have h47 : (Sym.var 47).eval env = BitVec.ofNat 64 (2 * (g 31).toNat) := hP.g47
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wF2 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- not covered, rows
    have c1 := hc.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    rw [l0] at c1
    obtain ⟨v, hv⟩ := tag_rows _ c1
    exact .done _ (.inl (to_rw2 hpre hS rfl rfl rfl hA hP.toPh σRw_ok.1 σRw_ok.2 (keepsM_none (by decide)) h47 hP.pb hP.rc rfl rfl f2_rw.1 f2_rw.2 hm hpc hX hx
      (hnone hc.2.1) hv))
  · -- not covered, groups past the end
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 47) (env.load 14 16 8)) = true at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hP.g47, ult2 (by omega) hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ (.inr (.inl (to_g2_ones hpre hS rfl rfl rfl hA hP.toPh (s47 := .var 47) (s37 := .var 37) (s46 := .var 46) h47 hP.pb hP.rc f2_past.1 f2_past.2
      hm hpc hX hx (get_past hd (hnone hc.2.2.1) (by omega)))))
  · -- not covered, groups: the copy
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 47) (env.load 14 16 8)) = false at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hP.g47, ult2 (by omega) hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    exact Eventually.monoR (copy_g2 hpre hS hcpy hSm rfl rfl rfl rfl hA hP.toPh hm hpc rfl rfl rfl (y := .var 47) rfl
      h47 (σ := []) (fun _ _ _ _ _ => rfl) h47 hP.pb hP.rc f2_cpy.1 f2_cpy.2 hd (hnone hc.2.2.1) c1 hX hx) fun _ h => .inr (.inl h)
  · -- the run's end
    exact .done _ (.inr (.inr (f2_toEnd hpre hS hX hA hm hpc (hend hc.1))))

/-! ## The run's end -/

omit [Host] in
theorem e2_ones : edgeOk2 σOnes e2 g2 15 wE2.S0 dirtyB = true ∧
    (e2.dirty ++ dirtyB).all (covered σOnes [] e2 g2) = true := by
  heavy_decide

omit [Host] in
theorem e2_rw : edgeOk2 σRw e2 rw2 15 wE2.S1 dirtyB = true ∧
    (e2.dirty ++ dirtyB).all (covered σRw [] e2 rw2) = true := by
  heavy_decide

omit [Host] in
theorem e2_past : edgeOk2 σOnes e2 g2 15 wE2.S2 dirtyB = true ∧
    (e2.dirty ++ dirtyB).all (covered σOnes [] e2 g2) = true := by
  heavy_decide

omit [Host] in
theorem e2_cpy : callOk2 [] [] (resS 5632 400) e2 g2 15 wE2.S3 dirtyC [(8, 5632, 5632 + 1536)] [] = true ∧
    (e2.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all (covered [] (exOf [] (resS 5632 400)) e2 g2) = true := by
  heavy_decide

/-- **The first input group's run's end**: covered, the identity (to `g2`); not covered, rows,
groups past the end, or copied. -/
theorem e2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) e2 (fun g d => Pe2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw2 Prw2 st ∨
      AtCX k S inputs dst i m0 X g2 Pg2 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨-, h31, -, -, -, -, -, -, l0, -, l16, -, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  let env := e2.envAt k g st.data
  have hj := hP.toEnd.lt
  have hb15 : env.base 15 = off (ibuf m0 (task inputs i).1)
      (16 * (pp (tOnes inputs i) (16 * (2 * (g 31).toNat)) - 1) + 8) := by
    rw [Env.base_eq (show env.regions[15]? = some (g 44, 8) from rfl), hP.run]
  have hcov := end_test (A := e2) (k := k) (d := st.data) hP.toEnd (by omega) (rng_obj hrs hw hj).2.2.1
    ((rng_load hpre (by omega) hP.mem rfl hrs hw hj).2 hb15)
  have h47 : (Sym.var 47).eval env = BitVec.ofNat 64 (2 * (g 31).toNat) := hP.g47
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wE2 ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- covered: the identity
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) = true at c
    rw [hcov, Bool.not_not] at c
    exact .done _ (.inr (to_g2_ones hpre hS rfl rfl rfl hA hP.toPh (s47 := .var 47) (s37 := .var 37) (s46 := .var 46) h47 hP.pb hP.rc e2_ones.1 e2_ones.2 hm hpc hX hx
      (get_cov c)))
  · -- not covered, rows
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    change (!CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) = false at c2
    rw [hcov, Bool.not_not] at c2
    rw [l0] at c1
    obtain ⟨v, hv⟩ := tag_rows _ c1
    exact .done _ (.inl (to_rw2 hpre hS rfl rfl rfl hA hP.toPh σRw_ok.1 σRw_ok.2 (keepsM_none (by decide)) h47 hP.pb hP.rc rfl rfl e2_rw.1 e2_rw.2 hm hpc hX hx
      c2 hv))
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
    rw [l16, e, hP.g47, ult2 (by omega) hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ (.inr (to_g2_ones hpre hS rfl rfl rfl hA hP.toPh (s47 := .var 47) (s37 := .var 37) (s46 := .var 46) h47 hP.pb hP.rc e2_past.1 e2_past.2
      hm hpc hX hx (get_past hd c3 (by omega))))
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
    rw [l16, e, hP.g47, ult2 (by omega) hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    exact Eventually.monoR (copy_g2 hpre hS hcpy hSm rfl rfl rfl rfl hA hP.toPh hm hpc rfl rfl rfl (y := .var 47) rfl
      h47 (σ := []) (fun _ _ _ _ _ => rfl) h47 hP.pb hP.rc e2_cpy.1 e2_cpy.2 hd c3 c1 hX hx) fun _ h => .inr h

end

end

end ProverAsm.Bus.X64.VFold
