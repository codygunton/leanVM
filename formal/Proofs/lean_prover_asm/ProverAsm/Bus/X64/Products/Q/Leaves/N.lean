module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.N

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/N`

Generated. Each walk's lemma (`qw…`) from its cut's `QAt` (`PQP` at the cut's pool phase, the cut's own
facts `Xc A` that writes to the stack keep): a leaf at a cut whose edge's side conditions hold (`edgeQK`) by `q_leafEdge` and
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
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `qs` (`wkN0`): 2 leaves, 1 given. -/
theorem qwN0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc qs) qs g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.hC] stops qs [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.hC]) st :=
  hA.walk hp wkN0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspN0_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkN0]; rfl) _ h, trivial⟩

/-- The walk from `n0.hC` (`wkN1`): 3 leaves, 3 given. -/
theorem qwN1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.hC) n0.hC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.jC, n0.rvC, n0.fC] stops n0.hC [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.jC, n0.rvC, n0.fC]) st :=
  hA.walk hp wkN1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN1]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN1]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN1]; rfl) _ h, trivial⟩

/-- The walk from `n0.rvC` (`wkN2`): 1 leaves, 0 given. -/
theorem qwN2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc n0.rvC.i) (Xc n0.rvC))
    (hsub : ∀ B ∈ [n0.fC], ∀ σr g d, Xc n0.rvC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.rvC) n0.rvC g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.fC]) st :=
  hA.walk hp wkN2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okN2_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `n0.fC` (`wkN3`): 3 leaves, 3 given. -/
theorem qwN3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.fC) n0.fC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.l0C, n0.l1C, n0.l4C] stops n0.fC [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.l0C, n0.l1C, n0.l4C]) st :=
  hA.walk hp wkN3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN3]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN3]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN3]; rfl) _ h, trivial⟩

/-- The walk from `n0.l4C` (`wkN4`): 3 leaves, 3 given. -/
theorem qwN4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.l4C) n0.l4C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.l4C, n0.l0C, n0.l1C] stops n0.l4C [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.l4C, n0.l0C, n0.l1C]) st :=
  hA.walk hp wkN4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN4]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN4]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN4]; rfl) _ h, trivial⟩

/-- The walk from `n0.l1C` (`wkN5`): 2 leaves, 2 given. -/
theorem qwN5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.l1C) n0.l1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.l1C, n0.l0C] stops n0.l1C [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.l1C, n0.l0C]) st :=
  hA.walk hp wkN5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN5]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN5]; rfl) _ h, trivial⟩

/-- The walk from `n0.l0C` (`wkN6`): 1 leaves, 1 given. -/
theorem qwN6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.l0C) n0.l0C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.jC] stops n0.l0C [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n0.jC]) st :=
  hA.walk hp wkN6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN6]; rfl) _ h, trivial⟩

/-- The walk from `n0.jC` (`wkN7`): 2 leaves, 1 given. -/
theorem qwN7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n0.jC) n0.jC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.hC] stops n0.jC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.hC]) st :=
  hA.walk hp wkN7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspN7_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkN7]; rfl) _ h, trivial⟩

/-- The walk from `n1.hC` (`wkN8`): 3 leaves, 3 given. -/
theorem qwN8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.hC) n1.hC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.jC, n1.rvC, n1.fC] stops n1.hC [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.jC, n1.rvC, n1.fC]) st :=
  hA.walk hp wkN8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN8]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN8]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN8]; rfl) _ h, trivial⟩

/-- The walk from `n1.rvC` (`wkN9`): 1 leaves, 0 given. -/
theorem qwN9 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc n1.rvC.i) (Xc n1.rvC))
    (hsub : ∀ B ∈ [n1.fC], ∀ σr g d, Xc n1.rvC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.rvC) n1.rvC g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.fC]) st :=
  hA.walk hp wkN9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okN9_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `n1.fC` (`wkN10`): 3 leaves, 3 given. -/
theorem qwN10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.fC) n1.fC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.l0C, n1.l1C, n1.l4C] stops n1.fC [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.l0C, n1.l1C, n1.l4C]) st :=
  hA.walk hp wkN10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN10]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN10]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN10]; rfl) _ h, trivial⟩

/-- The walk from `n1.l4C` (`wkN11`): 3 leaves, 3 given. -/
theorem qwN11 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.l4C) n1.l4C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.l4C, n1.l0C, n1.l1C] stops n1.l4C [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.l4C, n1.l0C, n1.l1C]) st :=
  hA.walk hp wkN11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN11]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN11]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN11]; rfl) _ h, trivial⟩

/-- The walk from `n1.l1C` (`wkN12`): 2 leaves, 2 given. -/
theorem qwN12 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.l1C) n1.l1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.l1C, n1.l0C] stops n1.l1C [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.l1C, n1.l0C]) st :=
  hA.walk hp wkN12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN12]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN12]; rfl) _ h, trivial⟩

/-- The walk from `n1.l0C` (`wkN13`): 1 leaves, 1 given. -/
theorem qwN13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.l0C) n1.l0C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.jC] stops n1.l0C [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n1.jC]) st :=
  hA.walk hp wkN13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN13]; rfl) _ h, trivial⟩

/-- The walk from `n1.jC` (`wkN14`): 2 leaves, 1 given. -/
theorem qwN14 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n1.jC) n1.jC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.hC] stops n1.jC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.hC]) st :=
  hA.walk hp wkN14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspN14_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkN14]; rfl) _ h, trivial⟩

/-- The walk from `n2.hC` (`wkN15`): 3 leaves, 3 given. -/
theorem qwN15 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.hC) n2.hC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.jC, n2.rvC, n2.fC] stops n2.hC [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.jC, n2.rvC, n2.fC]) st :=
  hA.walk hp wkN15 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN15]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN15]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN15]; rfl) _ h, trivial⟩

/-- The walk from `n2.rvC` (`wkN16`): 1 leaves, 0 given. -/
theorem qwN16 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc n2.rvC.i) (Xc n2.rvC))
    (hsub : ∀ B ∈ [n2.fC], ∀ σr g d, Xc n2.rvC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.rvC) n2.rvC g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.fC]) st :=
  hA.walk hp wkN16 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okN16_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `n2.fC` (`wkN17`): 3 leaves, 3 given. -/
theorem qwN17 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.fC) n2.fC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.l0C, n2.l1C, n2.l4C] stops n2.fC [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.l0C, n2.l1C, n2.l4C]) st :=
  hA.walk hp wkN17 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN17]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN17]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN17]; rfl) _ h, trivial⟩

/-- The walk from `n2.l4C` (`wkN18`): 3 leaves, 3 given. -/
theorem qwN18 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.l4C) n2.l4C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.l4C, n2.l0C, n2.l1C] stops n2.l4C [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.l4C, n2.l0C, n2.l1C]) st :=
  hA.walk hp wkN18 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN18]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN18]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkN18]; rfl) _ h, trivial⟩

/-- The walk from `n2.l1C` (`wkN19`): 2 leaves, 2 given. -/
theorem qwN19 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.l1C) n2.l1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.l1C, n2.l0C] stops n2.l1C [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.l1C, n2.l0C]) st :=
  hA.walk hp wkN19 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN19]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkN19]; rfl) _ h, trivial⟩

/-- The walk from `n2.l0C` (`wkN20`): 1 leaves, 1 given. -/
theorem qwN20 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.l0C) n2.l0C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.jC] stops n2.l0C [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [n2.jC]) st :=
  hA.walk hp wkN20 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN20]; rfl) _ h, trivial⟩

/-- The walk from `n2.jC` (`wkN21`): 1 leaves, 1 given. -/
theorem qwN21 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc n2.jC) n2.jC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [mc0] stops n2.jC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [mc0]) st :=
  hA.walk hp wkN21 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkN21]; rfl) _ h, trivial⟩

/-- The walk from `mc` (`wkN22`): 1 leaves, 0 given. -/
theorem qwN22 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc mc.i) (Xc mc))
    (hsub : ∀ B ∈ [c0.a1C], ∀ σr g d, Xc mc σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc mc) mc g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a1C]) st :=
  hA.walk hp wkN22 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okN22_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
