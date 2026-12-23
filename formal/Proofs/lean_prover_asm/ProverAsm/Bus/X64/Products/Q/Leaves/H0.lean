module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.H0

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/H0`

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

theorem lfH0_0_0 : leafAt rkH0_0 0 = wkH0_0.S0 := by
  rw [rkH0_0, wkH0_0]; rfl
theorem lfH0_1_0 : leafAt rkH0_1 0 = wkH0_1.S0 := by
  rw [rkH0_1, wkH0_1]; rfl
theorem lfH0_2_0 : leafAt rkH0_2 0 = wkH0_2.S0 := by
  rw [rkH0_2, wkH0_2]; rfl
theorem lfH0_3_0 : leafAt rkH0_3 0 = wkH0_3.S0 := by
  rw [rkH0_3, wkH0_3]; rfl
theorem lfH0_4_0 : leafAt rkH0_4 0 = wkH0_4.S0 := by
  rw [rkH0_4, wkH0_4]; rfl
theorem lfH0_5_0 : leafAt rkH0_5 0 = wkH0_5.S0 := by
  rw [rkH0_5, wkH0_5]; rfl
theorem lfH0_5_1 : leafAt rkH0_5 1 = wkH0_5.S1 := by
  rw [rkH0_5, wkH0_5]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
  {X : RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `(th 0)` (`wkH0_0`): 1 leaves, 0 given. -/
theorem qwH0_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (th 0) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcH0_0]) st :=
  hA.walk hp wkH0_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfH0_0_0 ▸ hm) hpc okH0_0_0 (by decide +kernel), trivial⟩

/-- The walk from `gcH0_0` (`wkH0_1`): 1 leaves, 0 given. -/
theorem qwH0_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcH0_0 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcH0_1]) st :=
  hA.walk hp wkH0_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfH0_1_0 ▸ hm) hpc okH0_1_0 (by decide +kernel), trivial⟩

/-- The walk from `gcH0_1` (`wkH0_2`): 1 leaves, 0 given. -/
theorem qwH0_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcH0_1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcH0_2]) st :=
  hA.walk hp wkH0_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfH0_2_0 ▸ hm) hpc okH0_2_0 (by decide +kernel), trivial⟩

/-- The walk from `gcH0_2` (`wkH0_3`): 1 leaves, 0 given. -/
theorem qwH0_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcH0_2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcH0_3]) st :=
  hA.walk hp wkH0_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfH0_3_0 ▸ hm) hpc okH0_3_0 (by decide +kernel), trivial⟩

/-- The walk from `gcH0_3` (`wkH0_4`): 1 leaves, 0 given. -/
theorem qwH0_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcH0_3 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcH0_4]) st :=
  hA.walk hp wkH0_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfH0_4_0 ▸ hm) hpc okH0_4_0 (by decide +kernel), trivial⟩

/-- The walk from `gcH0_4` (`wkH0_5`): 3 leaves, 1 given. -/
theorem qwH0_5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcH0_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tb 0), (tn 0), (tf 0)] stops gcH0_4 [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tb 0), (tn 0), (tf 0)]) st :=
  hA.walk hp wkH0_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfH0_5_0 ▸ hm) hpc okH0_5_0 (by decide +kernel), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX hA (lfH0_5_1 ▸ hm) hpc okH0_5_1 (by decide +kernel), fun _ h => hman 2 (by decide) _ (by rw [wkH0_5]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
