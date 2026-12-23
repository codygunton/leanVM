module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.P1b

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/P1b`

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

theorem lfP1_6_0 : leafAt rkP1_6 0 = wkP1_6.S0 := by
  rw [rkP1_6, wkP1_6]; rfl
theorem lfP1_7_0 : leafAt rkP1_7 0 = wkP1_7.S0 := by
  rw [rkP1_7, wkP1_7]; rfl
theorem lfP1_8_0 : leafAt rkP1_8 0 = wkP1_8.S0 := by
  rw [rkP1_8, wkP1_8]; rfl
theorem lfP1_9_0 : leafAt rkP1_9 0 = wkP1_9.S0 := by
  rw [rkP1_9, wkP1_9]; rfl
theorem lfP1_10_0 : leafAt rkP1_10 0 = wkP1_10.S0 := by
  rw [rkP1_10, wkP1_10]; rfl
theorem lfP1_11_0 : leafAt rkP1_11 0 = wkP1_11.S0 := by
  rw [rkP1_11, wkP1_11]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
  {X : RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `gcP1_5` (`wkP1_6`): 1 leaves, 0 given. -/
theorem qwP1_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_5 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcP1_6]) st :=
  hA.walk hp wkP1_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfP1_6_0 ▸ hm) hpc okP1_6_0 (by decide +kernel), trivial⟩

/-- The walk from `gcP1_6` (`wkP1_7`): 1 leaves, 0 given. -/
theorem qwP1_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_6 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcP1_7]) st :=
  hA.walk hp wkP1_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfP1_7_0 ▸ hm) hpc okP1_7_0 (by decide +kernel), trivial⟩

/-- The walk from `gcP1_7` (`wkP1_8`): 1 leaves, 0 given. -/
theorem qwP1_8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_7 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcP1_8]) st :=
  hA.walk hp wkP1_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfP1_8_0 ▸ hm) hpc okP1_8_0 (by decide +kernel), trivial⟩

/-- The walk from `gcP1_8` (`wkP1_9`): 1 leaves, 0 given. -/
theorem qwP1_9 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_8 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcP1_9]) st :=
  hA.walk hp wkP1_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfP1_9_0 ▸ hm) hpc okP1_9_0 (by decide +kernel), trivial⟩

/-- The walk from `gcP1_9` (`wkP1_10`): 1 leaves, 0 given. -/
theorem qwP1_10 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_9 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcP1_10]) st :=
  hA.walk hp wkP1_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfP1_10_0 ▸ hm) hpc okP1_10_0 (by decide +kernel), trivial⟩

/-- The walk from `gcP1_10` (`wkP1_11`): 1 leaves, 0 given. -/
theorem qwP1_11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_10 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [gcP1_11]) st :=
  hA.walk hp wkP1_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA (lfP1_11_0 ▸ hm) hpc okP1_11_0 (by decide +kernel), trivial⟩

/-- The walk from `gcP1_11` (`wkP1_12`): 3 leaves, 2 given. -/
theorem qwP1_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X gcP1_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tp 1), (th 1)] stops gcP1_11 [0, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tp 1), (th 1)]) st :=
  hA.walk hp wkP1_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkP1_12]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_12_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkP1_12]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
