module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.P0b

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/P0b`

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

theorem lfP0_6_0 : leafAt rkP0_6 0 = wkP0_6.S0 := by
  rw [rkP0_6, wkP0_6]; rfl
theorem lfP0_7_0 : leafAt rkP0_7 0 = wkP0_7.S0 := by
  rw [rkP0_7, wkP0_7]; rfl
theorem lfP0_8_0 : leafAt rkP0_8 0 = wkP0_8.S0 := by
  rw [rkP0_8, wkP0_8]; rfl
theorem lfP0_9_0 : leafAt rkP0_9 0 = wkP0_9.S0 := by
  rw [rkP0_9, wkP0_9]; rfl
theorem lfP0_10_0 : leafAt rkP0_10 0 = wkP0_10.S0 := by
  rw [rkP0_10, wkP0_10]; rfl
theorem lfP0_11_0 : leafAt rkP0_11 0 = wkP0_11.S0 := by
  rw [rkP0_11, wkP0_11]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `gcP0_5` (`wkP0_6`): 1 leaves, 0 given. -/
theorem qwP0_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_5.i) (Xc gcP0_5))
    (hsub : ∀ B ∈ [gcP0_6], ∀ σr g d, Xc gcP0_5 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_5) gcP0_5 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_6]) st :=
  hA.walk hp wkP0_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_6_0 ▸ hm) hpc okP0_6_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_6` (`wkP0_7`): 1 leaves, 0 given. -/
theorem qwP0_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_6.i) (Xc gcP0_6))
    (hsub : ∀ B ∈ [gcP0_7], ∀ σr g d, Xc gcP0_6 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_6) gcP0_6 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_7]) st :=
  hA.walk hp wkP0_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_7_0 ▸ hm) hpc okP0_7_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_7` (`wkP0_8`): 1 leaves, 0 given. -/
theorem qwP0_8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_7.i) (Xc gcP0_7))
    (hsub : ∀ B ∈ [gcP0_8], ∀ σr g d, Xc gcP0_7 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_7) gcP0_7 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_8]) st :=
  hA.walk hp wkP0_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_8_0 ▸ hm) hpc okP0_8_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_8` (`wkP0_9`): 1 leaves, 0 given. -/
theorem qwP0_9 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_8.i) (Xc gcP0_8))
    (hsub : ∀ B ∈ [gcP0_9], ∀ σr g d, Xc gcP0_8 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_8) gcP0_8 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_9]) st :=
  hA.walk hp wkP0_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_9_0 ▸ hm) hpc okP0_9_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_9` (`wkP0_10`): 1 leaves, 0 given. -/
theorem qwP0_10 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_9.i) (Xc gcP0_9))
    (hsub : ∀ B ∈ [gcP0_10], ∀ σr g d, Xc gcP0_9 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_9) gcP0_9 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_10]) st :=
  hA.walk hp wkP0_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_10_0 ▸ hm) hpc okP0_10_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_10` (`wkP0_11`): 1 leaves, 0 given. -/
theorem qwP0_11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_10.i) (Xc gcP0_10))
    (hsub : ∀ B ∈ [gcP0_11], ∀ σr g d, Xc gcP0_10 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_10) gcP0_10 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_11]) st :=
  hA.walk hp wkP0_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_11_0 ▸ hm) hpc okP0_11_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_11` (`wkP0_12`): 3 leaves, 2 given. -/
theorem qwP0_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_11) gcP0_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tp 0), (th 0)] stops gcP0_11 [0, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tp 0), (th 0)]) st :=
  hA.walk hp wkP0_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkP0_12]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP0_12_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkP0_12]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
