module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.P0a

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/P0a`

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

theorem lfP0_0_5 : leafAt rkP0_0 5 = wkP0_0.S5 := by
  rw [rkP0_0, wkP0_0]; rfl
theorem lfP0_1_0 : leafAt rkP0_1 0 = wkP0_1.S0 := by
  rw [rkP0_1, wkP0_1]; rfl
theorem lfP0_2_0 : leafAt rkP0_2 0 = wkP0_2.S0 := by
  rw [rkP0_2, wkP0_2]; rfl
theorem lfP0_3_0 : leafAt rkP0_3 0 = wkP0_3.S0 := by
  rw [rkP0_3, wkP0_3]; rfl
theorem lfP0_4_0 : leafAt rkP0_4 0 = wkP0_4.S0 := by
  rw [rkP0_4, wkP0_4]; rfl
theorem lfP0_5_0 : leafAt rkP0_5 0 = wkP0_5.S0 := by
  rw [rkP0_5, wkP0_5]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `(tp 0)` (`wkP0_0`): 6 leaves, 0 given. -/
theorem qwP0_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tp 0).i) (Xc (tp 0)))
    (hsub : ∀ B ∈ [gcP0_0], ∀ σr g d, Xc (tp 0) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tp 0)) (tp 0) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_0]) st :=
  hA.walk hp wkP0_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP0_0_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP0_0_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP0_0_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP0_0_S3 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP0_0_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_0_5 ▸ hm) hpc okP0_0_5 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_0` (`wkP0_1`): 1 leaves, 0 given. -/
theorem qwP0_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_0.i) (Xc gcP0_0))
    (hsub : ∀ B ∈ [gcP0_1], ∀ σr g d, Xc gcP0_0 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_0) gcP0_0 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_1]) st :=
  hA.walk hp wkP0_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_1_0 ▸ hm) hpc okP0_1_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_1` (`wkP0_2`): 1 leaves, 0 given. -/
theorem qwP0_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_1.i) (Xc gcP0_1))
    (hsub : ∀ B ∈ [gcP0_2], ∀ σr g d, Xc gcP0_1 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_1) gcP0_1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_2]) st :=
  hA.walk hp wkP0_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_2_0 ▸ hm) hpc okP0_2_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_2` (`wkP0_3`): 1 leaves, 0 given. -/
theorem qwP0_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_2.i) (Xc gcP0_2))
    (hsub : ∀ B ∈ [gcP0_3], ∀ σr g d, Xc gcP0_2 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_2) gcP0_2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_3]) st :=
  hA.walk hp wkP0_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_3_0 ▸ hm) hpc okP0_3_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_3` (`wkP0_4`): 1 leaves, 0 given. -/
theorem qwP0_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_3.i) (Xc gcP0_3))
    (hsub : ∀ B ∈ [gcP0_4], ∀ σr g d, Xc gcP0_3 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_3) gcP0_3 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_4]) st :=
  hA.walk hp wkP0_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_4_0 ▸ hm) hpc okP0_4_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP0_4` (`wkP0_5`): 1 leaves, 0 given. -/
theorem qwP0_5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP0_4.i) (Xc gcP0_4))
    (hsub : ∀ B ∈ [gcP0_5], ∀ σr g d, Xc gcP0_4 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP0_4) gcP0_4 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP0_5]) st :=
  hA.walk hp wkP0_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP0_5_0 ▸ hm) hpc okP0_5_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
