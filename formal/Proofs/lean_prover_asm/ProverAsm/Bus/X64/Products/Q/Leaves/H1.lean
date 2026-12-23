module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.H1

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/H1`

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

theorem lfH1_0_0 : leafAt rkH1_0 0 = wkH1_0.S0 := by
  rw [rkH1_0, wkH1_0]; rfl
theorem lfH1_1_0 : leafAt rkH1_1 0 = wkH1_1.S0 := by
  rw [rkH1_1, wkH1_1]; rfl
theorem lfH1_2_0 : leafAt rkH1_2 0 = wkH1_2.S0 := by
  rw [rkH1_2, wkH1_2]; rfl
theorem lfH1_3_0 : leafAt rkH1_3 0 = wkH1_3.S0 := by
  rw [rkH1_3, wkH1_3]; rfl
theorem lfH1_4_0 : leafAt rkH1_4 0 = wkH1_4.S0 := by
  rw [rkH1_4, wkH1_4]; rfl
theorem lfH1_5_0 : leafAt rkH1_5 0 = wkH1_5.S0 := by
  rw [rkH1_5, wkH1_5]; rfl
theorem lfH1_5_1 : leafAt rkH1_5 1 = wkH1_5.S1 := by
  rw [rkH1_5, wkH1_5]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `(th 1)` (`wkH1_0`): 1 leaves, 0 given. -/
theorem qwH1_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (th 1).i) (Xc (th 1)))
    (hsub : ∀ B ∈ [gcH1_0], ∀ σr g d, Xc (th 1) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (th 1)) (th 1) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH1_0]) st :=
  hA.walk hp wkH1_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH1_0_0 ▸ hm) hpc okH1_0_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH1_0` (`wkH1_1`): 1 leaves, 0 given. -/
theorem qwH1_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH1_0.i) (Xc gcH1_0))
    (hsub : ∀ B ∈ [gcH1_1], ∀ σr g d, Xc gcH1_0 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH1_0) gcH1_0 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH1_1]) st :=
  hA.walk hp wkH1_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH1_1_0 ▸ hm) hpc okH1_1_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH1_1` (`wkH1_2`): 1 leaves, 0 given. -/
theorem qwH1_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH1_1.i) (Xc gcH1_1))
    (hsub : ∀ B ∈ [gcH1_2], ∀ σr g d, Xc gcH1_1 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH1_1) gcH1_1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH1_2]) st :=
  hA.walk hp wkH1_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH1_2_0 ▸ hm) hpc okH1_2_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH1_2` (`wkH1_3`): 1 leaves, 0 given. -/
theorem qwH1_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH1_2.i) (Xc gcH1_2))
    (hsub : ∀ B ∈ [gcH1_3], ∀ σr g d, Xc gcH1_2 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH1_2) gcH1_2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH1_3]) st :=
  hA.walk hp wkH1_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH1_3_0 ▸ hm) hpc okH1_3_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH1_3` (`wkH1_4`): 1 leaves, 0 given. -/
theorem qwH1_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH1_3.i) (Xc gcH1_3))
    (hsub : ∀ B ∈ [gcH1_4], ∀ σr g d, Xc gcH1_3 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH1_3) gcH1_3 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH1_4]) st :=
  hA.walk hp wkH1_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH1_4_0 ▸ hm) hpc okH1_4_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH1_4` (`wkH1_5`): 3 leaves, 1 given. -/
theorem qwH1_5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH1_4.i) (Xc gcH1_4))
    (hsub : ∀ B ∈ [(tb 1), (tn 1)], ∀ σr g d, Xc gcH1_4 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH1_4) gcH1_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tb 1), (tn 1), (tf 1)] stops gcH1_4 [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tb 1), (tn 1), (tf 1)]) st :=
  hA.walk hp wkH1_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH1_5_0 ▸ hm) hpc okH1_5_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA (lfH1_5_1 ▸ hm) hpc okH1_5_1 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 2 (by decide) _ (by rw [wkH1_5]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
