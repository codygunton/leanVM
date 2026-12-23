module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.T0

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/T0`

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

/-- The walk from `(ta 0)` (`wkTa0_0`): 5 leaves, 2 given. -/
theorem qwTa0_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (ta 0).i) (Xc (ta 0)))
    (hsub : ∀ B ∈ [(tn 0), (tb 0)], ∀ σr g d, Xc (ta 0) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (ta 0)) (ta 0) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tn 0), (tf 0), (tb 0)] stops (ta 0) [1, 3] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tn 0), (tf 0), (tb 0)]) st :=
  hA.walk hp wkTa0_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okTa0_0_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkTa0_0]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okTa0_0_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 3 (by decide) _ (by rw [wkTa0_0]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okTa0_0_4 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(tb 0)` (`wkTa0_1`): 3 leaves, 2 given. -/
theorem qwTa0_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tb 0)) (tb 0) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(th 0), (tp 0)] stops (tb 0) [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(th 0), (tp 0)]) st :=
  hA.walk hp wkTa0_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspTa0_1_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkTa0_1]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkTa0_1]; rfl) _ h, trivial⟩

/-- The walk from `(tf 0)` (`wkTa0_2`): 1 leaves, 0 given. -/
theorem qwTa0_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tf 0).i) (Xc (tf 0)))
    (hsub : ∀ B ∈ [(tn 0)], ∀ σr g d, Xc (tf 0) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tf 0)) (tf 0) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tn 0)]) st :=
  hA.walk hp wkTa0_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okTa0_2_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
