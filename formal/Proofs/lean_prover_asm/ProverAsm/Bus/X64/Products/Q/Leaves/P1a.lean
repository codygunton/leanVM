module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.P1a

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/P1a`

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

theorem lfP1_0_5 : leafAt rkP1_0 5 = wkP1_0.S5 := by
  rw [rkP1_0, wkP1_0]; rfl
theorem lfP1_1_0 : leafAt rkP1_1 0 = wkP1_1.S0 := by
  rw [rkP1_1, wkP1_1]; rfl
theorem lfP1_2_0 : leafAt rkP1_2 0 = wkP1_2.S0 := by
  rw [rkP1_2, wkP1_2]; rfl
theorem lfP1_3_0 : leafAt rkP1_3 0 = wkP1_3.S0 := by
  rw [rkP1_3, wkP1_3]; rfl
theorem lfP1_4_0 : leafAt rkP1_4 0 = wkP1_4.S0 := by
  rw [rkP1_4, wkP1_4]; rfl
theorem lfP1_5_0 : leafAt rkP1_5 0 = wkP1_5.S0 := by
  rw [rkP1_5, wkP1_5]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `(tp 1)` (`wkP1_0`): 6 leaves, 0 given. -/
theorem qwP1_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tp 1).i) (Xc (tp 1)))
    (hsub : ∀ B ∈ [gcP1_0], ∀ σr g d, Xc (tp 1) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tp 1)) (tp 1) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_0]) st :=
  hA.walk hp wkP1_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_0_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_0_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_0_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_0_S3 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP1_0_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_0_5 ▸ hm) hpc okP1_0_5 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_0` (`wkP1_1`): 1 leaves, 0 given. -/
theorem qwP1_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_0.i) (Xc gcP1_0))
    (hsub : ∀ B ∈ [gcP1_1], ∀ σr g d, Xc gcP1_0 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_0) gcP1_0 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_1]) st :=
  hA.walk hp wkP1_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_1_0 ▸ hm) hpc okP1_1_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_1` (`wkP1_2`): 1 leaves, 0 given. -/
theorem qwP1_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_1.i) (Xc gcP1_1))
    (hsub : ∀ B ∈ [gcP1_2], ∀ σr g d, Xc gcP1_1 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_1) gcP1_1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_2]) st :=
  hA.walk hp wkP1_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_2_0 ▸ hm) hpc okP1_2_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_2` (`wkP1_3`): 1 leaves, 0 given. -/
theorem qwP1_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_2.i) (Xc gcP1_2))
    (hsub : ∀ B ∈ [gcP1_3], ∀ σr g d, Xc gcP1_2 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_2) gcP1_2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_3]) st :=
  hA.walk hp wkP1_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_3_0 ▸ hm) hpc okP1_3_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_3` (`wkP1_4`): 1 leaves, 0 given. -/
theorem qwP1_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_3.i) (Xc gcP1_3))
    (hsub : ∀ B ∈ [gcP1_4], ∀ σr g d, Xc gcP1_3 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_3) gcP1_3 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_4]) st :=
  hA.walk hp wkP1_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_4_0 ▸ hm) hpc okP1_4_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP1_4` (`wkP1_5`): 1 leaves, 0 given. -/
theorem qwP1_5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP1_4.i) (Xc gcP1_4))
    (hsub : ∀ B ∈ [gcP1_5], ∀ σr g d, Xc gcP1_4 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP1_4) gcP1_4 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP1_5]) st :=
  hA.walk hp wkP1_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP1_5_0 ▸ hm) hpc okP1_5_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
