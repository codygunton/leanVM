module

public import ProverAsm.Bus.X64.VFold.Rw2State
public meta import ProverAsm.Bus.X64.VFold.Rw2State
public import ProverAsm.Bus.X64.VFold.Rows
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Rows
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: the first input group's rows

Input group `2 g` of rows, not covered: its sixty-four rows within the table (`rf2`, region 15 the
group's 1536 bytes) or padded with the identity at 4096 (`pd2`); both transposed to 1664 and copied
to 5632 (`rows_copy`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wRf2 := run code jumpTargets cuts rf2.i rf2.S
sym_walk wPd2 := run code jumpTargets cuts pd2.i pd2.S

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

omit [Host] in
theorem rf2_ok : callOk2 [] [] (resS 5632 400) rf2 g2 15 wRf2.S0 dirtyC [(8, 5632, 5632 + 1536)] [] = true := by
  heavy_decide

omit [Host] in
theorem rf2_rows : rowsW 15 0 wRf2.S0 = true := by heavy_decide

/-- **The full rows** (`rf2`): transposed from region 15 and copied, at `g2`. -/
theorem rf2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) rf2 (fun g d => Prf2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X g2 Pg2 st) st := by
  have hP := hA.p.1
  obtain ⟨ht3, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨v, hd, hsz, h44⟩ := hP.rows
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wRf2 ⟨rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine rows_copy (B := g2) (P' := Pg2 S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA hP.toPh hm hpc (od := 5632) (b := 400) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl (σ := []) (fun _ _ => rfl) rfl (fun _ _ => rfl) rfl rfl rfl rf2_ok rf2_cv rf2_rows
    (src := fun e => v.getD (128 * (g 31).toNat + e) 1) (fun e he c hc => ?_) hX hA.p.2
    fun G d hPh hG hst => pg2_mk hPh hG rfl hP.g47 hP.rb hP.rc (hst.trans (get_rows hd (by ring) hP.nc).symm)
  refine ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf fun u hu => ?_
  rw [Env.base_eq (show (rf2.envAt k g st.data).regions[15]? = some (g 44, 1536) from rfl), h44, addr_add,
    show 3072 * (g 31).toNat + (0 + (24 * e + 8 * c) + u) = 24 * (128 * (g 31).toNat + e) + (8 * c + u) by ring]
  exact row_byte hpre (by omega) hP.mem ht3 hd (by omega) hc hu

omit [Host] in
theorem pd2_ok : callOk2 [] [] (resS 5632 400) pd2 g2 15 wPd2.S0 dirtyC [(8, 5632, 5632 + 1536)] [] = true := by
  heavy_decide

omit [Host] in
theorem pd2_rows : rowsW 8 4096 wPd2.S0 = true := by heavy_decide

/-- **The padded rows** (`pd2`): transposed from 4096 and copied, at `g2`. -/
theorem pd2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) pd2 (fun g d => Ppd2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X g2 Pg2 st) st := by
  have hP := hA.p.1
  obtain ⟨v, hd, -, hpad⟩ := hP.rows
  obtain ⟨-, -, h8, -⟩ := regions_base (k := k) (c := pd2) rfl g st.data
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wPd2 ⟨rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine rows_copy (B := g2) (P' := Pg2 S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA hP.toPh hm hpc (od := 5632) (b := 400) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl (σ := []) (fun _ _ => rfl) rfl (fun _ _ => rfl) rfl rfl rfl pd2_ok pd2_cv pd2_rows
    (src := fun e => v.getD (128 * (g 31).toNat + e) 1) (fun e he c hc => ?_) hX hA.p.2
    fun G d hPh hG hst => pg2_mk hPh hG rfl hP.g47 hP.rb hP.rc (hst.trans (get_rows hd (by ring) hP.nc).symm)
  refine ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf fun u hu => ?_
  rw [Env.base_eq h8, show 4096 + (24 * e + 8 * c) + u = 4096 + (24 * e + 8 * c + u) by ring]
  exact hpad e he c hc u hu

end

end

end ProverAsm.Bus.X64.VFold
