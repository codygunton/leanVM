module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.H2

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/H2`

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

theorem lfH2_0_0 : leafAt rkH2_0 0 = wkH2_0.S0 := by
  rw [rkH2_0, wkH2_0]; rfl
theorem lfH2_1_0 : leafAt rkH2_1 0 = wkH2_1.S0 := by
  rw [rkH2_1, wkH2_1]; rfl
theorem lfH2_2_0 : leafAt rkH2_2 0 = wkH2_2.S0 := by
  rw [rkH2_2, wkH2_2]; rfl
theorem lfH2_3_0 : leafAt rkH2_3 0 = wkH2_3.S0 := by
  rw [rkH2_3, wkH2_3]; rfl
theorem lfH2_4_0 : leafAt rkH2_4 0 = wkH2_4.S0 := by
  rw [rkH2_4, wkH2_4]; rfl
theorem lfH2_5_0 : leafAt rkH2_5 0 = wkH2_5.S0 := by
  rw [rkH2_5, wkH2_5]; rfl
theorem lfH2_5_1 : leafAt rkH2_5 1 = wkH2_5.S1 := by
  rw [rkH2_5, wkH2_5]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `(th 2)` (`wkH2_0`): 1 leaves, 0 given. -/
theorem qwH2_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (th 2).i) (Xc (th 2)))
    (hsub : ∀ B ∈ [gcH2_0], ∀ σr g d, Xc (th 2) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (th 2)) (th 2) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH2_0]) st :=
  hA.walk hp wkH2_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH2_0_0 ▸ hm) hpc okH2_0_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH2_0` (`wkH2_1`): 1 leaves, 0 given. -/
theorem qwH2_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH2_0.i) (Xc gcH2_0))
    (hsub : ∀ B ∈ [gcH2_1], ∀ σr g d, Xc gcH2_0 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH2_0) gcH2_0 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH2_1]) st :=
  hA.walk hp wkH2_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH2_1_0 ▸ hm) hpc okH2_1_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH2_1` (`wkH2_2`): 1 leaves, 0 given. -/
theorem qwH2_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH2_1.i) (Xc gcH2_1))
    (hsub : ∀ B ∈ [gcH2_2], ∀ σr g d, Xc gcH2_1 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH2_1) gcH2_1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH2_2]) st :=
  hA.walk hp wkH2_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH2_2_0 ▸ hm) hpc okH2_2_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH2_2` (`wkH2_3`): 1 leaves, 0 given. -/
theorem qwH2_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH2_2.i) (Xc gcH2_2))
    (hsub : ∀ B ∈ [gcH2_3], ∀ σr g d, Xc gcH2_2 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH2_2) gcH2_2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH2_3]) st :=
  hA.walk hp wkH2_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH2_3_0 ▸ hm) hpc okH2_3_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH2_3` (`wkH2_4`): 1 leaves, 0 given. -/
theorem qwH2_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH2_3.i) (Xc gcH2_3))
    (hsub : ∀ B ∈ [gcH2_4], ∀ σr g d, Xc gcH2_3 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH2_3) gcH2_3 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcH2_4]) st :=
  hA.walk hp wkH2_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH2_4_0 ▸ hm) hpc okH2_4_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcH2_4` (`wkH2_5`): 3 leaves, 1 given. -/
theorem qwH2_5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcH2_4.i) (Xc gcH2_4))
    (hsub : ∀ B ∈ [(tb 2), (tn 2)], ∀ σr g d, Xc gcH2_4 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcH2_4) gcH2_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tb 2), (tn 2), (tf 2)] stops gcH2_4 [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tb 2), (tn 2), (tf 2)]) st :=
  hA.walk hp wkH2_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfH2_5_0 ▸ hm) hpc okH2_5_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA (lfH2_5_1 ▸ hm) hpc okH2_5_1 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 2 (by decide) _ (by rw [wkH2_5]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
