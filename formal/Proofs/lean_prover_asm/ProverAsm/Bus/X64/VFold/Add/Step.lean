module

public import ProverAsm.Bus.X64.VFold.Add.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `vertical::fold`'s task: a step of the `add_message` block

`BStepV`: the kit's block step (`Closure.BStepG`) in the task's frame (`blkCtx`), the outer memory
`Out` and the written regions `W` (which name no ghost), over `add_message`'s arithmetic of the
group `G` and the `eq` factors `e` (`arith 15 G e`). `bsK` and `bsN`: a walk of the fold's code with
one leaf at the next block cut, its edge (`edgeOkF`) and facts checked.
-/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith arith_ok)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

@[expose] public section

/-- A step of the block from `A` to `B`, the accumulators' sums `S` to `S'`. -/
abbrev BStepV [Host] (C : ProverAsm.Runtime.X64.WConf) (k : Nat) (m0 : MachineData) (Out W : BitVec 64 → Prop)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → E)
    (A B : Cut2) (F F' : List (Nat × Fact At)) (S S' : Nat → E) : Prop :=
  BStepG C (blkCtx (k := k)) m0 48 Out (fun _ => W) Q (arith 15 G e) A B F F' S S'

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group} {e : Fin 8 → E}
variable {C : ProverAsm.Runtime.X64.WConf} [hW : BlkW C k0.toCut m0 48 Q]

/-- **A step of the block keeping the accumulators.** -/
theorem bsK (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e))
    {A B : Cut2} (hAr : A.rs = blkRs) (hBr : B.rs = blkRs) (hAd : A.dirty = dirtyB) (hBd : B.dirty = dirtyB)
    (hBa : B.aliases = blkAl) (hBb : B.bounds = blkBd)
    {F F' : List (Nat × Fact At)} {S : Nat → E} {lf : Leaf} {fresh : Nat} (hfresh : 400 ≤ fresh)
    (hw : run code jumpTargets [B.i] A.i A.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOkF fresh (σAt lf.S B fresh) A B 16 lf.S dirtyB = true)
    (hf : factsOk Rz (σAt lf.S B fresh) F F' (fun _ _ _ => []) = true)
    (hk : accKeep (σAt lf.S B fresh) F F' = true) (hAo : A.ro = k0.ro := by rfl) :
    BStepV C k m0 Out W Q G e A B F F' S S :=
  bstepKG (C := blkCtx) (Rc := Rz) hp (fun _ _ _ _ h => h) (arith_ok 15 G e) (fun _ _ _ _ => rfl) hAr hBr hAd hBd hBa hBb
    hQ hload hfresh hw hstop (edgeOk2_of_edgeOkF hok) hf hk hW hAo

/-- **A step of the block adding `formula`'s products to the accumulators.** -/
theorem bsN (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e))
    {A B : Cut2} (hAr : A.rs = blkRs) (hBr : B.rs = blkRs) (hAd : A.dirty = dirtyB) (hBd : B.dirty = dirtyB)
    (hBa : B.aliases = blkAl) (hBb : B.bounds = blkBd)
    {F F' : List (Nat × Fact At)} {S : Nat → E} {formula : Nat → List (List At × List At)} {lf : Leaf}
    {fresh : Nat} (hfresh : 400 ≤ fresh)
    (hw : run code jumpTargets [B.i] A.i A.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOkF fresh (σAt lf.S B fresh) A B 16 lf.S dirtyB = true)
    (hf : factsOk Rz (σAt lf.S B fresh) F F' (mulSumSpec Rz formula) = true)
    (hn : accNew (σAt lf.S B fresh) F' = true) (hh : accHas F' = true) (hAo : A.ro = k0.ro := by rfl) :
    BStepV C k m0 Out W Q G e A B F F' S
      (fun j => S j + mulSumVal (arith 15 G e) formula j) :=
  bstepNG (C := blkCtx) (Rc := Rz) hp (fun _ _ _ _ h => h) (arith_ok 15 G e) (fun _ _ _ _ => rfl) rfl hAr hBr hAd hBd hBa hBb
    hQ hload hfresh hw hstop (edgeOk2_of_edgeOkF hok) hf hn hh hW hAo

end

end ProverAsm.Bus.X64.VFold.Add
