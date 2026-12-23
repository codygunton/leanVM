module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.T2

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/T2`

Generated. Each walk's lemma (`qw…`) from its cut's `QAt` (`PQ`, the cut's own facts `X` that writes
to the stack keep): a leaf at a cut whose edge's side conditions hold (`edgeQK`) by `q_leafEdge` and
the walk's own `ok` check; a leaf at a panic by `q_leafPanic`; every other leaf (a call, a write to
the heap, a new region, a dispatch site) given (`QLeaves`).
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

public section


variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
  {X : RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `(ta 2)` (`wkTa2_0`): 5 leaves, 2 given. -/
theorem qwTa2_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (ta 2) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tn 2), (tf 2), (tb 2)] stops (ta 2) [1, 3] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tn 2), (tf 2), (tb 2)]) st :=
  hA.walk hp wkTa2_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okTa2_0_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkTa2_0]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okTa2_0_2 (by decide +kernel), fun _ h => hman 3 (by decide) _ (by rw [wkTa2_0]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX hA hm hpc okTa2_0_4 (by decide +kernel), trivial⟩

/-- The walk from `(tb 2)` (`wkTa2_1`): 3 leaves, 2 given. -/
theorem qwTa2_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (tb 2) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(th 2), (tp 2)] stops (tb 2) [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(th 2), (tp 2)]) st :=
  hA.walk hp wkTa2_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspTa2_1_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkTa2_1]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkTa2_1]; rfl) _ h, trivial⟩

/-- The walk from `(tf 2)` (`wkTa2_2`): 1 leaves, 0 given. -/
theorem qwTa2_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (tf 2) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tn 2)]) st :=
  hA.walk hp wkTa2_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okTa2_2_0 (by decide +kernel), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
