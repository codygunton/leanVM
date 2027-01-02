module

public import ProverAsm.Bus.X64.Products.VMessage.Block.W01
public import ProverAsm.Bus.X64.Products.VMessage.Block.W02
public import ProverAsm.Bus.X64.Products.VMessage.Block.W03
public import ProverAsm.Bus.X64.Products.VMessage.Block.W04
public import ProverAsm.Bus.X64.Products.VMessage.Block.W05
public import ProverAsm.Bus.X64.Products.VMessage.Block.W06
public import ProverAsm.Bus.X64.Products.VMessage.Block.W07
public import ProverAsm.Bus.X64.Products.VMessage.Block.W08
public import ProverAsm.Bus.X64.Products.VMessage.Block.W09
public import ProverAsm.Bus.X64.Products.VMessage.Block.W10
public import ProverAsm.Bus.X64.Products.VMessage.Block.W11
public import ProverAsm.Bus.X64.Products.VMessage.Block.W12
public import ProverAsm.Bus.X64.Products.VMessage.Block.W13
public import ProverAsm.Bus.X64.Products.VMessage.Block.W14
public import ProverAsm.Bus.X64.Products.VMessage.Block.W15
public import ProverAsm.Bus.X64.Products.VMessage.Block.W16
public import ProverAsm.Bus.X64.Products.VMessage.Block.W17
public import ProverAsm.Bus.X64.Products.VMessage.Block.W18
public import ProverAsm.Bus.X64.Products.VMessage.Block.W19
public import ProverAsm.Bus.X64.Products.VMessage.Block.W20
public import ProverAsm.Bus.X64.Products.VMessage.Block.W21
public import ProverAsm.Bus.X64.Products.VMessage.Block.W22
public import ProverAsm.Bus.X64.Products.VMessage.Block.W23
public import ProverAsm.Bus.X64.Products.VMessage.Block.W24
public import ProverAsm.Bus.X64.Products.VMessage.Block.W25
public import ProverAsm.Bus.X64.Products.VMessage.Block.W26
public import ProverAsm.Bus.X64.Products.VMessage.Block.W27
public import ProverAsm.Bus.X64.Products.VMessage.Block.W28
public import ProverAsm.Bus.X64.Products.VMessage.Block.W29
public import ProverAsm.Bus.X64.Products.VMessage.Block.W30
public import ProverAsm.Bus.X64.Products.VMessage.Block.W31
public import ProverAsm.Bus.X64.Products.VMessage.Block.W32

/-!
# `vertical::message`'s task: the `add_message` block from `k0` to `c32`

The 32 walks of the block (`bs1` … `bs32`) chained: from the entry `k0` (directive 463) to `c32`
(directive 1897), the accumulators increased by the first half's products (`formulaA`) at `c17`.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

public section

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **The block from `k0` to `c32`.** -/
theorem block_run (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e k0 c32 F0 F32 S (fun j => S j + mulSumVal (arith 8 G e) formulaA j) :=
  (bs1 hp hQ hload).trans <|
    (bs2 hp hQ hload).trans <|
    (bs3 hp hQ hload).trans <|
    (bs4 hp hQ hload).trans <|
    (bs5 hp hQ hload).trans <|
    (bs6 hp hQ hload).trans <|
    (bs7 hp hQ hload).trans <|
    (bs8 hp hQ hload).trans <|
    (bs9 hp hQ hload).trans <|
    (bs10 hp hQ hload).trans <|
    (bs11 hp hQ hload).trans <|
    (bs12 hp hQ hload).trans <|
    (bs13 hp hQ hload).trans <|
    (bs14 hp hQ hload).trans <|
    (bs15 hp hQ hload).trans <|
    (bs16 hp hQ hload).trans <|
    (bs17 hp hQ hload).trans <|
    (bs18 hp hQ hload).trans <|
    (bs19 hp hQ hload).trans <|
    (bs20 hp hQ hload).trans <|
    (bs21 hp hQ hload).trans <|
    (bs22 hp hQ hload).trans <|
    (bs23 hp hQ hload).trans <|
    (bs24 hp hQ hload).trans <|
    (bs25 hp hQ hload).trans <|
    (bs26 hp hQ hload).trans <|
    (bs27 hp hQ hload).trans <|
    (bs28 hp hQ hload).trans <|
    (bs29 hp hQ hload).trans <|
    (bs30 hp hQ hload).trans <|
    (bs31 hp hQ hload).trans <|
    (bs32 hp hQ hload)

end

end ProverAsm.Bus.X64.Products.VMessage
