module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.C

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/C`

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

/-- The walk from `c0.a1C` (`wkC0`): 2 leaves, 1 given. -/
theorem qwC0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.a1C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.jnC, c0.b1C] stops c0.a1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.jnC, c0.b1C]) st :=
  hA.walk hp wkC0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC0_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC0]; rfl) _ h, trivial⟩

/-- The walk from `c0.b1C` (`wkC1`): 2 leaves, 1 given. -/
theorem qwC1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.b1C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a1C, c0.pmC] stops c0.b1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a1C, c0.pmC]) st :=
  hA.walk hp wkC1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC1_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC1]; rfl) _ h, trivial⟩

/-- The walk from `c0.pmC` (`wkC2`): 2 leaves, 1 given. -/
theorem qwC2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.pmC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.bkC] stops c0.pmC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.bkC]) st :=
  hA.walk hp wkC2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC2_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC2]; rfl) _ h, trivial⟩

/-- The walk from `c0.bkC` (`wkC3`): 1 leaves, 1 given. -/
theorem qwC3 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.bkC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a2C] stops c0.bkC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a2C]) st :=
  hA.walk hp wkC3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC3]; rfl) _ h, trivial⟩

/-- The walk from `c0.a2C` (`wkC4`): 2 leaves, 1 given. -/
theorem qwC4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.a2C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.jnC, c0.b2C] stops c0.a2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.jnC, c0.b2C]) st :=
  hA.walk hp wkC4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC4_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC4]; rfl) _ h, trivial⟩

/-- The walk from `c0.b2C` (`wkC5`): 5 leaves, 2 given. -/
theorem qwC5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.b2C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a2C, c0.stC, snC5_3, snC5_4] (stops ++ calls) c0.b2C [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a2C, c0.stC, snC5_3, snC5_4]) st :=
  hA.walk hp wkC5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC5_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC5]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkC5]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX hA hm hpc okC5_3 (by decide +kernel), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX hA hm hpc okC5_4 (by decide +kernel), trivial⟩

/-- The walk from `snC5_3` (`wkC5_3`): 1 leaves, 1 given. -/
theorem qwC5_3 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snC5_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c0.grow c0.rb)] stops snC5_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c0.grow c0.rb)]) st :=
  hA.walk hp wkC5_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC5_3]; rfl) _ h, trivial⟩

/-- The walk from `snC5_4` (`wkC5_4`): 1 leaves, 1 given. -/
theorem qwC5_4 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snC5_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c0.grow c0.ra)] stops snC5_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c0.grow c0.ra)]) st :=
  hA.walk hp wkC5_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC5_4]; rfl) _ h, trivial⟩

/-- The walk from `(c0.grow c0.ra)` (`wkC6`): 1 leaves, 0 given. -/
theorem qwC6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (c0.grow c0.ra) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c0.grow c0.rb)]) st :=
  hA.walk hp wkC6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC6_0 (by decide +kernel), trivial⟩

/-- The walk from `(c0.grow c0.rb)` (`wkC7`): 2 leaves, 1 given. -/
theorem qwC7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (c0.grow c0.rb) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.stC] stops (c0.grow c0.rb) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.stC]) st :=
  hA.walk hp wkC7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC7_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC7]; rfl) _ h, trivial⟩

/-- The walk from `c0.stC` (`wkC8`): 1 leaves, 1 given. -/
theorem qwC8 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.stC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a2C] stops c0.stC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c0.a2C]) st :=
  hA.walk hp wkC8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC8]; rfl) _ h, trivial⟩

/-- The walk from `c0.jnC` (`wkC9`): 1 leaves, 1 given. -/
theorem qwC9 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c0.jnC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a1C] stops c0.jnC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a1C]) st :=
  hA.walk hp wkC9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC9]; rfl) _ h, trivial⟩

/-- The walk from `c1.a1C` (`wkC10`): 2 leaves, 1 given. -/
theorem qwC10 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.a1C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.jnC, c1.b1C] stops c1.a1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.jnC, c1.b1C]) st :=
  hA.walk hp wkC10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC10_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC10]; rfl) _ h, trivial⟩

/-- The walk from `c1.b1C` (`wkC11`): 2 leaves, 1 given. -/
theorem qwC11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.b1C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a1C, c1.pmC] stops c1.b1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a1C, c1.pmC]) st :=
  hA.walk hp wkC11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC11_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC11]; rfl) _ h, trivial⟩

/-- The walk from `c1.pmC` (`wkC12`): 2 leaves, 1 given. -/
theorem qwC12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.pmC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.bkC] stops c1.pmC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.bkC]) st :=
  hA.walk hp wkC12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC12_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC12]; rfl) _ h, trivial⟩

/-- The walk from `c1.bkC` (`wkC13`): 1 leaves, 1 given. -/
theorem qwC13 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.bkC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a2C] stops c1.bkC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a2C]) st :=
  hA.walk hp wkC13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC13]; rfl) _ h, trivial⟩

/-- The walk from `c1.a2C` (`wkC14`): 2 leaves, 1 given. -/
theorem qwC14 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.a2C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.jnC, c1.b2C] stops c1.a2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.jnC, c1.b2C]) st :=
  hA.walk hp wkC14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC14_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC14]; rfl) _ h, trivial⟩

/-- The walk from `c1.b2C` (`wkC15`): 5 leaves, 2 given. -/
theorem qwC15 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.b2C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a2C, c1.stC, snC15_3, snC15_4] (stops ++ calls) c1.b2C [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a2C, c1.stC, snC15_3, snC15_4]) st :=
  hA.walk hp wkC15 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC15_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC15]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkC15]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX hA hm hpc okC15_3 (by decide +kernel), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX hA hm hpc okC15_4 (by decide +kernel), trivial⟩

/-- The walk from `snC15_3` (`wkC15_3`): 1 leaves, 1 given. -/
theorem qwC15_3 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snC15_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c1.grow c1.rb)] stops snC15_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c1.grow c1.rb)]) st :=
  hA.walk hp wkC15_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC15_3]; rfl) _ h, trivial⟩

/-- The walk from `snC15_4` (`wkC15_4`): 1 leaves, 1 given. -/
theorem qwC15_4 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snC15_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c1.grow c1.ra)] stops snC15_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c1.grow c1.ra)]) st :=
  hA.walk hp wkC15_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC15_4]; rfl) _ h, trivial⟩

/-- The walk from `(c1.grow c1.ra)` (`wkC16`): 1 leaves, 0 given. -/
theorem qwC16 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (c1.grow c1.ra) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c1.grow c1.rb)]) st :=
  hA.walk hp wkC16 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC16_0 (by decide +kernel), trivial⟩

/-- The walk from `(c1.grow c1.rb)` (`wkC17`): 2 leaves, 1 given. -/
theorem qwC17 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (c1.grow c1.rb) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.stC] stops (c1.grow c1.rb) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.stC]) st :=
  hA.walk hp wkC17 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC17_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC17]; rfl) _ h, trivial⟩

/-- The walk from `c1.stC` (`wkC18`): 1 leaves, 1 given. -/
theorem qwC18 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.stC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a2C] stops c1.stC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c1.a2C]) st :=
  hA.walk hp wkC18 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC18]; rfl) _ h, trivial⟩

/-- The walk from `c1.jnC` (`wkC19`): 1 leaves, 1 given. -/
theorem qwC19 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c1.jnC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a1C] stops c1.jnC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a1C]) st :=
  hA.walk hp wkC19 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC19]; rfl) _ h, trivial⟩

/-- The walk from `c2.a1C` (`wkC20`): 2 leaves, 1 given. -/
theorem qwC20 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.a1C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.jnC, c2.b1C] stops c2.a1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.jnC, c2.b1C]) st :=
  hA.walk hp wkC20 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC20_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC20]; rfl) _ h, trivial⟩

/-- The walk from `c2.b1C` (`wkC21`): 2 leaves, 1 given. -/
theorem qwC21 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.b1C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a1C, c2.pmC] stops c2.b1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a1C, c2.pmC]) st :=
  hA.walk hp wkC21 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC21_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC21]; rfl) _ h, trivial⟩

/-- The walk from `c2.pmC` (`wkC22`): 2 leaves, 1 given. -/
theorem qwC22 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.pmC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.bkC] stops c2.pmC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.bkC]) st :=
  hA.walk hp wkC22 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC22_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC22]; rfl) _ h, trivial⟩

/-- The walk from `c2.bkC` (`wkC23`): 1 leaves, 1 given. -/
theorem qwC23 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.bkC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a2C] stops c2.bkC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a2C]) st :=
  hA.walk hp wkC23 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC23]; rfl) _ h, trivial⟩

/-- The walk from `c2.a2C` (`wkC24`): 2 leaves, 1 given. -/
theorem qwC24 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.a2C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.jnC, c2.b2C] stops c2.a2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.jnC, c2.b2C]) st :=
  hA.walk hp wkC24 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC24_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC24]; rfl) _ h, trivial⟩

/-- The walk from `c2.b2C` (`wkC25`): 5 leaves, 2 given. -/
theorem qwC25 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.b2C g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a2C, c2.stC, snC25_3, snC25_4] (stops ++ calls) c2.b2C [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a2C, c2.stC, snC25_3, snC25_4]) st :=
  hA.walk hp wkC25 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC25_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkC25]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkC25]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX hA hm hpc okC25_3 (by decide +kernel), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX hA hm hpc okC25_4 (by decide +kernel), trivial⟩

/-- The walk from `snC25_3` (`wkC25_3`): 1 leaves, 1 given. -/
theorem qwC25_3 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snC25_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c2.grow c2.rb)] stops snC25_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c2.grow c2.rb)]) st :=
  hA.walk hp wkC25_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC25_3]; rfl) _ h, trivial⟩

/-- The walk from `snC25_4` (`wkC25_4`): 1 leaves, 1 given. -/
theorem qwC25_4 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snC25_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c2.grow c2.ra)] stops snC25_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c2.grow c2.ra)]) st :=
  hA.walk hp wkC25_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC25_4]; rfl) _ h, trivial⟩

/-- The walk from `(c2.grow c2.ra)` (`wkC26`): 1 leaves, 0 given. -/
theorem qwC26 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (c2.grow c2.ra) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(c2.grow c2.rb)]) st :=
  hA.walk hp wkC26 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okC26_0 (by decide +kernel), trivial⟩

/-- The walk from `(c2.grow c2.rb)` (`wkC27`): 2 leaves, 1 given. -/
theorem qwC27 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (c2.grow c2.rb) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.stC] stops (c2.grow c2.rb) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.stC]) st :=
  hA.walk hp wkC27 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC27_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC27]; rfl) _ h, trivial⟩

/-- The walk from `c2.stC` (`wkC28`): 1 leaves, 1 given. -/
theorem qwC28 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.stC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a2C] stops c2.stC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [c2.a2C]) st :=
  hA.walk hp wkC28 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC28]; rfl) _ h, trivial⟩

/-- The walk from `c2.jnC` (`wkC29`): 4 leaves, 2 given. -/
theorem qwC29 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X c2.jnC g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [se, ch, rp] stops c2.jnC [1, 3] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [se, ch, rp]) st :=
  hA.walk hp wkC29 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC29_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC29]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX hA hm hpc okC29_2 (by decide +kernel), fun _ h => hman 3 (by decide) _ (by rw [wkC29]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
