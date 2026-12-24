module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.P1b

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/P1b`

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
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `gcP1_5` (`wkP1_6`): 1 leaves, 0 given. -/
theorem qwP1_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_5.i) (Xc gcP1_5))
    (hsub : ∀ B ∈ [gcP1_6], ∀ σr g d, Xc gcP1_5 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_5) gcP1_5 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_6]) st :=
  hA.walk hp wkP1_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_6_0 ▸ hm) hpc okP1_6_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_6` (`wkP1_7`): 1 leaves, 0 given. -/
theorem qwP1_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_6.i) (Xc gcP1_6))
    (hsub : ∀ B ∈ [gcP1_7], ∀ σr g d, Xc gcP1_6 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_6) gcP1_6 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_7]) st :=
  hA.walk hp wkP1_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_7_0 ▸ hm) hpc okP1_7_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_7` (`wkP1_8`): 1 leaves, 0 given. -/
theorem qwP1_8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_7.i) (Xc gcP1_7))
    (hsub : ∀ B ∈ [gcP1_8], ∀ σr g d, Xc gcP1_7 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_7) gcP1_7 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_8]) st :=
  hA.walk hp wkP1_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_8_0 ▸ hm) hpc okP1_8_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_8` (`wkP1_9`): 1 leaves, 0 given. -/
theorem qwP1_9 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_8.i) (Xc gcP1_8))
    (hsub : ∀ B ∈ [gcP1_9], ∀ σr g d, Xc gcP1_8 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_8) gcP1_8 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_9]) st :=
  hA.walk hp wkP1_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_9_0 ▸ hm) hpc okP1_9_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_9` (`wkP1_10`): 1 leaves, 0 given. -/
theorem qwP1_10 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_9.i) (Xc gcP1_9))
    (hsub : ∀ B ∈ [gcP1_10], ∀ σr g d, Xc gcP1_9 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_9) gcP1_9 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_10]) st :=
  hA.walk hp wkP1_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_10_0 ▸ hm) hpc okP1_10_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_10` (`wkP1_11`): 1 leaves, 0 given. -/
theorem qwP1_11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_10.i) (Xc gcP1_10))
    (hsub : ∀ B ∈ [gcP1_11], ∀ σr g d, Xc gcP1_10 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_10) gcP1_10 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_11]) st :=
  hA.walk hp wkP1_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_11_0 ▸ hm) hpc okP1_11_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_11` (`wkP1_12`): 3 leaves, 2 given. -/
theorem qwP1_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_11) gcP1_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tp 1), (th 1)] stops gcP1_11 [0, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tp 1), (th 1)]) st :=
  hA.walk hp wkP1_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkP1_12]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_12_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkP1_12]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
