module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.S

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/S`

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

/-- The walk from `rp` (`wkS0`): 3 leaves, 0 given. -/
theorem qwS0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X rp g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [se, ch]) st :=
  hA.walk hp wkS0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS0_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okS0_1 (by decide +kernel), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX hA hm hpc okS0_2 (by decide +kernel), trivial⟩

/-- The walk from `se` (`wkS1`): 2 leaves, 1 given. -/
theorem qwS1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X se g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [et1] stops se [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [et1]) st :=
  hA.walk hp wkS1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS1_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkS1]; rfl) _ h, trivial⟩

/-- The walk from `et1` (`wkS2`): 2 leaves, 0 given. -/
theorem qwS2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X et1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [snS2_0, snS2_1]) st :=
  hA.walk hp wkS2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okS2_0 (by decide +kernel), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX hA hm hpc okS2_1 (by decide +kernel), trivial⟩

/-- The walk from `snS2_0` (`wkS2_0`): 1 leaves, 1 given. -/
theorem qwS2_0 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snS2_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [et2] stops snS2_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [et2]) st :=
  hA.walk hp wkS2_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkS2_0]; rfl) _ h, trivial⟩

/-- The walk from `snS2_1` (`wkS2_1`): 1 leaves, 1 given. -/
theorem qwS2_1 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X snS2_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [pa] stops snS2_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [pa]) st :=
  hA.walk hp wkS2_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkS2_1]; rfl) _ h, trivial⟩

/-- The walk from `pa` (`wkS3`): 3 leaves, 1 given. -/
theorem qwS3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X pa g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [l8] stops pa [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [l8]) st :=
  hA.walk hp wkS3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS3_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS3_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkS3]; rfl) _ h, trivial⟩

/-- The walk from `l8` (`wkS4`): 2 leaves, 2 given. -/
theorem qwS4 (hp : Placed code k)
     {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X l8 g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [l8, et2] stops l8 [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [l8, et2]) st :=
  hA.walk hp wkS4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkS4]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkS4]; rfl) _ h, trivial⟩

/-- The walk from `et2` (`wkS5`): 1 leaves, 0 given. -/
theorem qwS5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X et2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(tl 0)]) st :=
  hA.walk hp wkS5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okS5_0 (by decide +kernel), trivial⟩

/-- The walk from `(fin 5145)` (`wkS6`): 2 leaves, 1 given. -/
theorem qwS6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (fin 5145) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(fin 5151)] stops (fin 5145) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(fin 5151)]) st :=
  hA.walk hp wkS6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okS6_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkS6]; rfl) _ h, trivial⟩

/-- The walk from `(fin 5151)` (`wkS7`): 2 leaves, 1 given. -/
theorem qwS7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (fin 5151) g st)
    (hman : QLeaves k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(fin 5157)] stops (fin 5151) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [(fin 5157)]) st :=
  hA.walk hp wkS7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okS7_0 (by decide +kernel), fun _ h => hman 1 (by decide) _ (by rw [wkS7]; rfl) _ h, trivial⟩

/-- The walk from `(fin 5157)` (`wkS8`): 1 leaves, 0 given. -/
theorem qwS8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
     (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X (fin 5157) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff scr a kr sp bytes held X [rl]) st :=
  hA.walk hp wkS8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX hA hm hpc okS8_0 (by decide +kernel), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
