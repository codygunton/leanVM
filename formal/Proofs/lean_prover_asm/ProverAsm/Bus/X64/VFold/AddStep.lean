module

public import ProverAsm.Bus.X64.VFold.MqState
public import ProverAsm.Bus.X64.VFold.MsStep
public import ProverAsm.Bus.X64.VFold.Add.Run
public import ProverAsm.Bus.X64.VFold.Ms

/-!
# `vertical::fold`'s task: the group added to the message

`add_step`: from the block's entry `k0` (`Qk` at group `n`, the task's other facts `VY`) the block
(`Add.block_run`) and its exit (`c32_ms`) to `ms`, the message `vmsgAt (n + 1)` (`vmsgAt_add`: the
sums `addTwo` of the folded group under the `eq` factors of `n`). `qk_keep`, `qk_loads`: the
block's frame's conditions on `Qk`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.VMessage (At arith lane8 msgN addTwo addTwo_eq formulaA formulaB)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **`Qk` survives a step of the block.** -/
theorem qk_keep (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {n : Nat} :
    QKeepG (Add.blkCtx (k := k)) (Qk S inputs r eq dst i m0 n (VY inputs r dst i)) := by
  rintro g g' d d' hl hso hdf ⟨hP, hf, h31, h48, h33, htot, hgrp, hy, hlt, h50⟩
  have hl' : ∀ j < 400, g' j = g j := hl
  have hW : ∀ a, InLim (Add.k0.envAt k g d) dirtyB a → W S inputs dst i m0 a :=
    fun a h => W_dirty hpre hS (c := Add.k0) rfl hf hP.loc h
  have hM' : Mem S inputs dst i m0 d' := (hP.mem.trans hso).mono fun a h => h.elim id (hW a)
  refine ⟨hP.keep hM' (hdf.trans hP.df) (fun j hj => hl' j (by omega)) (hl' 99 (by omega)),
    hf.of_low fun j hj => hl' j (by omega), by rw [hl' 31 (by omega)]; exact h31,
    by rw [hl' 48 (by omega)]; exact h48, by rw [hl' 33 (by omega)]; exact h33,
    fun j hj => by rw [hl' (148 + j) (by omega)]; exact htot j hj,
    by rw [show stG g' 200 = stG g 200 from funext fun v => funext fun kk => funext fun jj =>
      hl' _ (by omega)]; exact hgrp,
    vy_keep hpre g g' d d' hy (hl' 31 (by omega)) fun a ha =>
      hso a fun h => ha (stk_dirty hpre hS (c := Add.k0) rfl hf hP.loc h),
    hlt, by rw [hl' 50 (by omega)]; exact h50⟩

/-- **The block's loads**: region 15's words, the `eq` factors of `n`. -/
theorem qk_loads (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {n : Nat}
    {G : Vertical.Group} :
    LoadsOkG (Add.blkCtx (k := k)) (Qk S inputs r eq dst i m0 n (VY inputs r dst i))
      (arith 15 G (eq.lo8 (n % 2 ^ shOf eq))) := by
  rintro g d ⟨hP, -, -, -, -, -, -, -, hlt, h50⟩ rg o q hq
  obtain ⟨-, -, -, hnw, -, hw, hx⟩ := lo8_facts hpre
  simp only [arith] at hq
  split at hq
  · rename_i hc
    obtain ⟨rfl, ho, h8⟩ := hc
    cases hq
    obtain ⟨h0, h1⟩ := hx (n % 2 ^ shOf eq) hlt
    have hb : (Add.k0.envAt k g d).base 15 = g 50 :=
      Env.base_eq (show (Add.k0.envAt k g d).regions[15]? = some (g 50, 192) from rfl)
    have hm : o % 96 / 32 < 3 := by omega
    have hi : o % 32 / 8 < 4 := by omega
    have hv : (arith 15 G (eq.lo8 (n % 2 ^ shOf eq))).val (.eq (o / 96)) (o % 32 / 8) =
        eq.lo.getD (8 * (n % 2 ^ shOf eq) + (4 * (o / 96) + o % 32 / 8)) 0 := by
      show lane8 (eq.lo8 (n % 2 ^ shOf eq)) (o / 96) (o % 32 / 8) = _
      simp only [lane8, show 4 * (o / 96) + o % 32 / 8 < 8 by omega, dite_true, SplitEq.lo8]
    rw [hv]
    apply ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf
    intro t ht
    have hin : inp (g 50 + BitVec.ofNat 64 (o + t)) := by
      have := hw (192 * (n % 2 ^ shOf eq) + (o + t)) (by omega)
      rwa [h50, addr_add]
    rw [show (Add.blkCtx.c0.envAt k g d).mem0 = d.dmem from rfl,
      show (Add.blkCtx.c0.envAt k g d).base 15 = g 50 from hb, byte_now hpre (by omega) hP.mem hin, h50, addr_add]
    rcases (show o / 96 = 0 ∨ o / 96 = 1 by omega) with e | e
    · have := x4At_byte h0 hm hi ht
      simp only [off] at this
      rw [addr_add, show 192 * (n % 2 ^ shOf eq) + (32 * (o % 96 / 32) + 8 * (o % 32 / 8) + t) =
        192 * (n % 2 ^ shOf eq) + (o + t) by omega] at this
      rw [this, e, Nat.mul_zero, Nat.zero_add]
    · have := x4At_byte h1 hm hi ht
      simp only [off] at this
      rw [addr_add, addr_add, show 192 * (n % 2 ^ shOf eq) + (96 + (32 * (o % 96 / 32) + 8 * (o % 32 / 8) + t)) =
        192 * (n % 2 ^ shOf eq) + (o + t) by omega] at this
      rw [this, e, Nat.mul_one]
  · cases hq

/-- **The group added**: from the block's entry to `ms`, the message `vmsgAt (n + 1)`. -/
theorem add_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) Add.k0
      (PBk (Qk S inputs r eq dst i m0 n (VY inputs r dst i)) Add.BlkG
        (arith 15 (vFold inputs r (task inputs i).1 n) (eq.lo8 (n % 2 ^ shOf eq)))
        Add.F0 (msgN (vpreM inputs r eq i n).sums)) g st) :
    Eventually C.tr (fun st' => ∃ g', At2 k m0 48 (Out S m0) (Hv inputs dst i m0) ms
      (fun g d => Pms S inputs dst i m0 g d ∧ Ams inputs r eq dst i g d) g' st' ∧ (g' 31).toNat = n) st := by
  have ht := (task_facts hpre).2.2.2.2.2.2.1
  let Gf := vFold inputs r (task inputs i).1 n
  let e := eq.lo8 (n % 2 ^ shOf eq)
  let Q' : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
    groupOf (stG g 200) = Gf ∧ (g 31).toNat = n ∧ (g 33).toNat = (vpreM inputs r eq i n).block ∧
      (∀ j (h : j < 12), g (148 + j) = lwk (j % 3) ((vpreM inputs r eq i n).total ⟨j / 3, by omega⟩)) ∧
      VY inputs r dst i g d
  have hW : BlkW C Add.k0.toCut m0 48 (Qk S inputs r eq dst i m0 n (VY inputs r dst i)) := ⟨fun _ _ hf hq => wr_at hpre.1.2.1 hS hf hq.1.toBase⟩
  refine Eventually.bindR (Add.block_run hp (qk_keep hpre hS) (qk_loads hpre hS) g st hA)
    fun st1 ⟨g1, _, h1⟩ => Eventually.monoR (c32_ms hp hpre hS (Q' := Q')
      (fun _ _ h => ⟨h.1, h.2.2.2.2.2.2.2.1.2⟩) ?_ (qk_loads hpre hS) h1) ?_
  · rintro g g' d d' hl ht' hgr hso hdf ⟨hP, hf, h31, -, h33, htot, hgrp, hy, -, -⟩
    have hl' : ∀ j < 100, j ≠ 50 → g' j = g j := hl
    refine ⟨by rw [show stG g' 200 = stG g 200 from funext fun v => funext fun kk => funext fun jj =>
        hgr _ (by omega)]; exact hgrp,
      by rw [hl' 31 (by omega) (by omega)]; exact h31, by rw [hl' 33 (by omega) (by omega)]; exact h33,
      fun j hj => by rw [ht' j hj]; exact htot j hj,
      vy_keep hpre g g' d d' hy (hl' 31 (by omega) (by omega)) fun a ha =>
        hso a fun h => ha (stk_dirty hpre hS (c := Add.k0) rfl hf hP.loc h)⟩
  · rintro st2 ⟨g2, -, h2⟩
    obtain ⟨hPm, ⟨hgrp, h31, h33, htot, hd, hnc⟩, hI⟩ := h2.p
    have hn : (task inputs i).2 ≤ n := h31 ▸ hPm.first
    have hc : Vertical.covered (coarsen (inputs ⟨_, ht⟩).ones 1) (16 * n) (16 * n + 16) = false := by
      have := hnc
      simp only [vRuns, ht, ↓reduceDIte, h31] at this
      exact this
    have hG : Gf = Vertical.foldGroup inputs (Vertical.splat r) ⟨_, ht⟩ n := vFold_eq ht n
    refine ⟨g2, { h2 with p := ⟨hPm, fun ht2 => by rw [hgrp, h31, hG], ?_, hd⟩ }, h31⟩
    rw [h31, vmsgAt_add ht hn hc]
    refine ⟨h33, accInv_congr (fun j hj => ?_) hI, htot⟩
    show msgN (vpreM inputs r eq i n).sums j + mulSumVal (arith 15 Gf e) formulaA j +
      mulSumVal (arith 15 Gf e) formulaB j = msgN (addTwo _ _ (vpreM inputs r eq i n).sums) j
    rw [← hG]
    simp only [msgN, hj, dite_true]
    rw [addTwo_eq]
    rfl

end

end

end ProverAsm.Bus.X64.VFold
