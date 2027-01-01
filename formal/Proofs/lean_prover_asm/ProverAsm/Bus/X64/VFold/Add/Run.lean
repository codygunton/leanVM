module

public import ProverAsm.Bus.X64.VFold.Add.W01
public import ProverAsm.Bus.X64.VFold.Add.W02
public import ProverAsm.Bus.X64.VFold.Add.W03
public import ProverAsm.Bus.X64.VFold.Add.W04
public import ProverAsm.Bus.X64.VFold.Add.W05
public import ProverAsm.Bus.X64.VFold.Add.W06
public import ProverAsm.Bus.X64.VFold.Add.W07
public import ProverAsm.Bus.X64.VFold.Add.W08
public import ProverAsm.Bus.X64.VFold.Add.W09
public import ProverAsm.Bus.X64.VFold.Add.W10
public import ProverAsm.Bus.X64.VFold.Add.W11
public import ProverAsm.Bus.X64.VFold.Add.W12
public import ProverAsm.Bus.X64.VFold.Add.W13
public import ProverAsm.Bus.X64.VFold.Add.W14
public import ProverAsm.Bus.X64.VFold.Add.W15
public import ProverAsm.Bus.X64.VFold.Add.W16
public import ProverAsm.Bus.X64.VFold.Add.W17
public import ProverAsm.Bus.X64.VFold.Add.W18
public import ProverAsm.Bus.X64.VFold.Add.W19
public import ProverAsm.Bus.X64.VFold.Add.W20
public import ProverAsm.Bus.X64.VFold.Add.W21
public import ProverAsm.Bus.X64.VFold.Add.W22
public import ProverAsm.Bus.X64.VFold.Add.W23
public import ProverAsm.Bus.X64.VFold.Add.W24
public import ProverAsm.Bus.X64.VFold.Add.W25
public import ProverAsm.Bus.X64.VFold.Add.W26
public import ProverAsm.Bus.X64.VFold.Add.W27
public import ProverAsm.Bus.X64.VFold.Add.W28
public import ProverAsm.Bus.X64.VFold.Add.W29
public import ProverAsm.Bus.X64.VFold.Add.W30
public import ProverAsm.Bus.X64.VFold.Add.W31
public import ProverAsm.Bus.X64.VFold.Add.W32

/-!
# `vertical::fold`'s task: the `add_message` block from `k0` to `c32`

The 32 walks of the block (`bs1` … `bs32`) chained: from the entry `k0` (directive 1065) to `c32`
(directive 2541), the accumulators increased by the first half's products (`formulaA`) at `c17`.
-/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code)

public section

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **The block from `k0` to `c32`.** -/
theorem block_run (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e k0 c32 F0 F32 S (fun j => S j + mulSumVal (arith 15 G e) formulaA j) :=
  BStepG.trans (bs1 hp hQ hload) <|
    BStepG.trans (bs2 hp hQ hload) <|
    BStepG.trans (bs3 hp hQ hload) <|
    BStepG.trans (bs4 hp hQ hload) <|
    BStepG.trans (bs5 hp hQ hload) <|
    BStepG.trans (bs6 hp hQ hload) <|
    BStepG.trans (bs7 hp hQ hload) <|
    BStepG.trans (bs8 hp hQ hload) <|
    BStepG.trans (bs9 hp hQ hload) <|
    BStepG.trans (bs10 hp hQ hload) <|
    BStepG.trans (bs11 hp hQ hload) <|
    BStepG.trans (bs12 hp hQ hload) <|
    BStepG.trans (bs13 hp hQ hload) <|
    BStepG.trans (bs14 hp hQ hload) <|
    BStepG.trans (bs15 hp hQ hload) <|
    BStepG.trans (bs16 hp hQ hload) <|
    BStepG.trans (bs17 hp hQ hload) <|
    BStepG.trans (bs18 hp hQ hload) <|
    BStepG.trans (bs19 hp hQ hload) <|
    BStepG.trans (bs20 hp hQ hload) <|
    BStepG.trans (bs21 hp hQ hload) <|
    BStepG.trans (bs22 hp hQ hload) <|
    BStepG.trans (bs23 hp hQ hload) <|
    BStepG.trans (bs24 hp hQ hload) <|
    BStepG.trans (bs25 hp hQ hload) <|
    BStepG.trans (bs26 hp hQ hload) <|
    BStepG.trans (bs27 hp hQ hload) <|
    BStepG.trans (bs28 hp hQ hload) <|
    BStepG.trans (bs29 hp hQ hload) <|
    BStepG.trans (bs30 hp hQ hload) <|
    BStepG.trans (bs31 hp hQ hload) <|
    (bs32 hp hQ hload)

end

end ProverAsm.Bus.X64.VFold.Add
