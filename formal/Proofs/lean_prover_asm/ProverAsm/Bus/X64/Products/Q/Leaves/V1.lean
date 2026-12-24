module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.V1a
public import ProverAsm.Bus.X64.Products.Q.Walks.V1b
public import ProverAsm.Bus.X64.Products.Q.Walks.V1c

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/V1a` to `Q/Walks/V1c`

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

/-- The walk from `(tl 1)` (`wkV1_0`): 5 leaves, 0 given. -/
theorem qwV1_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tl 1).i) (Xc (tl 1)))
    (hsub : ∀ B ∈ [snV1_0_0, (tn 1), (vs 1 3321), snV1_0_3, (vt 1)], ∀ σr g d, Xc (tl 1) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tl 1)) (tl 1) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_0_0, (tn 1), (vs 1 3321), snV1_0_3, (vt 1)]) st :=
  hA.walk hp wkV1_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_0_0 qkV1_0_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV1_0_1 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okV1_0_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hA hm hpc okV1_0_3 qkV1_0_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hA hm hpc okV1_0_4 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `snV1_0_0` (`wkV1_0_0`): 1 leaves, 1 given. -/
theorem qwV1_0_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_0_0) snV1_0_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sc 1 3283)] stops snV1_0_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sc 1 3283)]) st :=
  hA.walk hp wkV1_0_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_0_0]; rfl) _ h, trivial⟩

/-- The walk from `snV1_0_3` (`wkV1_0_3`): 1 leaves, 1 given. -/
theorem qwV1_0_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_0_3) snV1_0_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vti 1)] stops snV1_0_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vti 1)]) st :=
  hA.walk hp wkV1_0_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_0_3]; rfl) _ h, trivial⟩

/-- The walk from `(tn 1)` (`wkV1_1`): 1 leaves, 0 given. -/
theorem qwV1_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tn 1).i) (Xc (tn 1)))
    (hsub : ∀ B ∈ [(tl 2)], ∀ σr g d, Xc (tn 1) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tn 1)) (tn 1) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tl 2)]) st :=
  hA.walk hp wkV1_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_1_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(vt 1)` (`wkV1_2`): 3 leaves, 2 given. -/
theorem qwV1_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vt 1)) (vt 1) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).zC, (vpm 1)] stops (vt 1) [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).zC, (vpm 1)]) st :=
  hA.walk hp wkV1_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_2_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkV1_2]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV1_2]; rfl) _ h, trivial⟩

/-- The walk from `(vti 1)` (`wkV1_3`): 1 leaves, 0 given. -/
theorem qwV1_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (vti 1).i) (Xc (vti 1)))
    (hsub : ∀ B ∈ [(vt 1)], ∀ σr g d, Xc (vti 1) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vti 1)) (vti 1) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vt 1)]) st :=
  hA.walk hp wkV1_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_3_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(vpm 1)` (`wkV1_4`): 3 leaves, 1 given. -/
theorem qwV1_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vpm 1)) (vpm 1) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).zC] stops (vpm 1) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).zC]) st :=
  hA.walk hp wkV1_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_4_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_4_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkV1_4]; rfl) _ h, trivial⟩

/-- The walk from `(vs 1 3321)` (`wkV1_5`): 1 leaves, 1 given. -/
theorem qwV1_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vs 1 3321)) (vs 1 3321) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vs 1 3327)] stops (vs 1 3321) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vs 1 3327)]) st :=
  hA.walk hp wkV1_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_5]; rfl) _ h, trivial⟩

/-- The walk from `(vs 1 3327)` (`wkV1_6`): 2 leaves, 0 given. -/
theorem qwV1_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (vs 1 3327).i) (Xc (vs 1 3327)))
    (hsub : ∀ B ∈ [(vs 1 3321), (tn 1)], ∀ σr g d, Xc (vs 1 3327) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vs 1 3327)) (vs 1 3327) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vs 1 3321), (tn 1)]) st :=
  hA.walk hp wkV1_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_6_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV1_6_1 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(vd 1).zC` (`wkV1_7`): 3 leaves, 2 given. -/
theorem qwV1_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (vd 1).zC.i) (Xc (vd 1).zC))
    (hsub : ∀ B ∈ [(vd 1).zjC], ∀ σr g d, Xc (vd 1).zC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 1).zC) (vd 1).zC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).zjC, (vd 1).z4C, (vd 1).z1C] stops (vd 1).zC [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).zjC, (vd 1).z4C, (vd 1).z1C]) st :=
  hA.walk hp wkV1_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_7_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV1_7]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV1_7]; rfl) _ h, trivial⟩

/-- The walk from `(vd 1).z4C` (`wkV1_8`): 3 leaves, 3 given. -/
theorem qwV1_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 1).z4C) (vd 1).z4C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).z4C, (vd 1).zjC, (vd 1).z1C] stops (vd 1).z4C [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).z4C, (vd 1).zjC, (vd 1).z1C]) st :=
  hA.walk hp wkV1_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_8]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkV1_8]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV1_8]; rfl) _ h, trivial⟩

/-- The walk from `(vd 1).z1C` (`wkV1_9`): 2 leaves, 2 given. -/
theorem qwV1_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 1).z1C) (vd 1).z1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).z1C, (vd 1).zjC] stops (vd 1).z1C [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 1).z1C, (vd 1).zjC]) st :=
  hA.walk hp wkV1_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_9]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkV1_9]; rfl) _ h, trivial⟩

/-- The walk from `(vd 1).zjC` (`wkV1_10`): 2 leaves, 1 given. -/
theorem qwV1_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 1).zjC) (vd 1).zjC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 1 qs), (((vd 1).cs id).getD 0 qs)] stops (vd 1).zjC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 1 qs), (((vd 1).cs id).getD 0 qs)]) st :=
  hA.walk hp wkV1_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ h => hman 1 (by decide) _ (by rw [wkV1_10]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 0 qs)` (`wkV1_11`): 6 leaves, 1 given. -/
theorem qwV1_11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 0 qs).i) (Xc (((vd 1).cs id).getD 0 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 17 qs), snV1_11_1, snV1_11_3, snV1_11_4], ∀ σr g d, Xc (((vd 1).cs id).getD 0 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 0 qs)) (((vd 1).cs id).getD 0 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs), snV1_11_1, snV1_11_3, snV1_11_4, (((vd 1).cs id).getD 20 qs)] (stops ++ calls) (((vd 1).cs id).getD 0 qs) [5] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs), snV1_11_1, snV1_11_3, snV1_11_4, (((vd 1).cs id).getD 20 qs)]) st :=
  hA.walk hp wkV1_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_11_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV1_11_1 qkV1_11_1 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_11_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okV1_11_3 qkV1_11_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hA hm hpc okV1_11_4 qkV1_11_4 (snapσ_qKc _ _ _) (by decide), fun _ h => hman 5 (by decide) _ (by rw [wkV1_11]; rfl) _ h, trivial⟩

/-- The walk from `snV1_11_1` (`wkV1_11_1`): 1 leaves, 1 given. -/
theorem qwV1_11_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_11_1) snV1_11_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs)] stops snV1_11_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV1_11_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_11_1]; rfl) _ h, trivial⟩

/-- The walk from `snV1_11_3` (`wkV1_11_3`): 1 leaves, 1 given. -/
theorem qwV1_11_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_11_3) snV1_11_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs)] stops snV1_11_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV1_11_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_11_3]; rfl) _ h, trivial⟩

/-- The walk from `snV1_11_4` (`wkV1_11_4`): 1 leaves, 1 given. -/
theorem qwV1_11_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_11_4) snV1_11_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 2 qs)] stops snV1_11_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 2 qs)]) st :=
  hA.walk hp wkV1_11_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_11_4]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 1 qs)` (`wkV1_12`): 1 leaves, 0 given. -/
theorem qwV1_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 1 qs).i) (Xc (((vd 1).cs id).getD 1 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 0 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 1 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 1 qs)) (((vd 1).cs id).getD 1 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 0 qs)]) st :=
  hA.walk hp wkV1_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_12_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(((vd 1).cs id).getD 2 qs)` (`wkV1_13`): 1 leaves, 1 given. -/
theorem qwV1_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 2 qs)) (((vd 1).cs id).getD 2 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 20 qs)] stops (((vd 1).cs id).getD 2 qs) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 20 qs)]) st :=
  hA.walk hp wkV1_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_13]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 3 qs)` (`wkV1_14`): 5 leaves, 1 given. -/
theorem qwV1_14 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 3 qs).i) (Xc (((vd 1).cs id).getD 3 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 3 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 3 qs)) (((vd 1).cs id).getD 3 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 3 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 5 qs), (((vd 1).cs id).getD 4 qs)] stops (((vd 1).cs id).getD 3 qs) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 5 qs), (((vd 1).cs id).getD 4 qs)]) st :=
  hA.walk hp wkV1_14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_14_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_14_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkV1_14]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okV1_14_3 pwV1_14_3, fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 4 qs)` (`wkV1_15`): 4 leaves, 1 given. -/
theorem qwV1_15 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 4 qs).i) (Xc (((vd 1).cs id).getD 4 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 4 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 4 qs)) (((vd 1).cs id).getD 4 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 4 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 5 qs)] stops (((vd 1).cs id).getD 4 qs) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 5 qs)]) st :=
  hA.walk hp wkV1_15 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_15_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkV1_15]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okV1_15_2 pwV1_15_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_15_S3 (by decide) hpc, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 5 qs)` (`wkV1_16`): 1 leaves, 1 given. -/
theorem qwV1_16 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 5 qs)) (((vd 1).cs id).getD 5 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 8 qs)] stops (((vd 1).cs id).getD 5 qs) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 8 qs)]) st :=
  hA.walk hp wkV1_16 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_16]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 6 qs)` (`wkV1_17`): 7 leaves, 5 given. -/
theorem qwV1_17 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 6 qs).i) (Xc (((vd 1).cs id).getD 6 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 6 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 6 qs)) (((vd 1).cs id).getD 6 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 5 qs), (((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 7 qs)] stops (((vd 1).cs id).getD 6 qs) [1, 3, 4, 5, 6] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 5 qs), (((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 7 qs)]) st :=
  hA.walk hp wkV1_17 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_17_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV1_17]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_17_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 3 (by decide) _ (by rw [wkV1_17]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkV1_17]; rfl) _ h, fun _ h => hman 5 (by decide) _ (by rw [wkV1_17]; rfl) _ h, fun _ h => hman 6 (by decide) _ (by rw [wkV1_17]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 7 qs)` (`wkV1_18`): 2 leaves, 1 given. -/
theorem qwV1_18 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 7 qs).i) (Xc (((vd 1).cs id).getD 7 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 7 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 7 qs)) (((vd 1).cs id).getD 7 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 5 qs), (((vd 1).cs id).getD 6 qs)] stops (((vd 1).cs id).getD 7 qs) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 5 qs), (((vd 1).cs id).getD 6 qs)]) st :=
  hA.walk hp wkV1_18 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_18_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV1_18]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 8 qs)` (`wkV1_19`): 1 leaves, 0 given. -/
theorem qwV1_19 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 8 qs).i) (Xc (((vd 1).cs id).getD 8 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 9 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 8 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 8 qs)) (((vd 1).cs id).getD 8 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 9 qs)]) st :=
  hA.walk hp wkV1_19 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_19_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(((vd 1).cs id).getD 9 qs)` (`wkV1_20`): 13 leaves, 0 given. -/
theorem qwV1_20 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 9 qs).i) (Xc (((vd 1).cs id).getD 9 qs)))
    (hsub : ∀ B ∈ [snV1_20_0, snV1_20_2, snV1_20_3, (((vd 1).cs id).getD 17 qs), snV1_20_6, snV1_20_7, snV1_20_10, (((vd 1).cs id).getD 10 qs), (((vd 1).cs id).getD 9 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 9 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 9 qs)) (((vd 1).cs id).getD 9 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 9 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_20_0, snV1_20_2, snV1_20_3, (((vd 1).cs id).getD 17 qs), snV1_20_6, snV1_20_7, snV1_20_10, (((vd 1).cs id).getD 10 qs), (((vd 1).cs id).getD 9 qs)]) st :=
  hA.walk hp wkV1_20 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV1_20_0 pwV1_20_0, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_20_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV1_20_2 pwV1_20_2, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_20_3 pwV1_20_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_20_4 pwV1_20_4, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_20_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV1_20_6 pwV1_20_6, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV1_20_7 pwV1_20_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_20_8 pwV1_20_8, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_20_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okV1_20_10 pwV1_20_10, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpool hA hm hpc okV1_20_11 pwV1_20_11, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hA hm hpc okV1_20_12 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `snV1_20_0` (`wkV1_20_0`): 1 leaves, 1 given. -/
theorem qwV1_20_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_20_0) snV1_20_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 12 qs)] stops snV1_20_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 12 qs)]) st :=
  hA.walk hp wkV1_20_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_20_0]; rfl) _ h, trivial⟩

/-- The walk from `snV1_20_2` (`wkV1_20_2`): 1 leaves, 1 given. -/
theorem qwV1_20_2 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_20_2) snV1_20_2 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)] stops snV1_20_2 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV1_20_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_20_2]; rfl) _ h, trivial⟩

/-- The walk from `snV1_20_3` (`wkV1_20_3`): 1 leaves, 1 given. -/
theorem qwV1_20_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_20_3) snV1_20_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_20_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_20_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_20_3]; rfl) _ h, trivial⟩

/-- The walk from `snV1_20_6` (`wkV1_20_6`): 1 leaves, 1 given. -/
theorem qwV1_20_6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_20_6) snV1_20_6 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_20_6 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_20_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_20_6]; rfl) _ h, trivial⟩

/-- The walk from `snV1_20_7` (`wkV1_20_7`): 1 leaves, 1 given. -/
theorem qwV1_20_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_20_7) snV1_20_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_20_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_20_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_20_7]; rfl) _ h, trivial⟩

/-- The walk from `snV1_20_10` (`wkV1_20_10`): 1 leaves, 1 given. -/
theorem qwV1_20_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_20_10) snV1_20_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 11 qs)] stops snV1_20_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 11 qs)]) st :=
  hA.walk hp wkV1_20_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_20_10]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 10 qs)` (`wkV1_21`): 12 leaves, 0 given. -/
theorem qwV1_21 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 10 qs).i) (Xc (((vd 1).cs id).getD 10 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 10 qs), snV1_21_1, snV1_21_3, snV1_21_4, (((vd 1).cs id).getD 17 qs), snV1_21_7, snV1_21_8, snV1_21_11], ∀ σr g d, Xc (((vd 1).cs id).getD 10 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 10 qs)) (((vd 1).cs id).getD 10 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 10 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 10 qs), snV1_21_1, snV1_21_3, snV1_21_4, (((vd 1).cs id).getD 17 qs), snV1_21_7, snV1_21_8, snV1_21_11]) st :=
  hA.walk hp wkV1_21 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_21_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV1_21_1 pwV1_21_1, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_21_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_21_3 pwV1_21_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_21_4 pwV1_21_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV1_21_5 pwV1_21_5, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_21_S5 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV1_21_7 pwV1_21_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okV1_21_8 pwV1_21_8, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV1_21_9 pwV1_21_9, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_21_S5 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hA hm hpc okV1_21_11 qkV1_21_11 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snV1_21_1` (`wkV1_21_1`): 1 leaves, 1 given. -/
theorem qwV1_21_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_21_1) snV1_21_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 12 qs)] stops snV1_21_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 12 qs)]) st :=
  hA.walk hp wkV1_21_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_21_1]; rfl) _ h, trivial⟩

/-- The walk from `snV1_21_3` (`wkV1_21_3`): 1 leaves, 1 given. -/
theorem qwV1_21_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_21_3) snV1_21_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)] stops snV1_21_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV1_21_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_21_3]; rfl) _ h, trivial⟩

/-- The walk from `snV1_21_4` (`wkV1_21_4`): 1 leaves, 1 given. -/
theorem qwV1_21_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_21_4) snV1_21_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_21_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_21_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_21_4]; rfl) _ h, trivial⟩

/-- The walk from `snV1_21_7` (`wkV1_21_7`): 1 leaves, 1 given. -/
theorem qwV1_21_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_21_7) snV1_21_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_21_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_21_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_21_7]; rfl) _ h, trivial⟩

/-- The walk from `snV1_21_8` (`wkV1_21_8`): 1 leaves, 1 given. -/
theorem qwV1_21_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_21_8) snV1_21_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_21_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_21_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_21_8]; rfl) _ h, trivial⟩

/-- The walk from `snV1_21_11` (`wkV1_21_11`): 1 leaves, 1 given. -/
theorem qwV1_21_11 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_21_11) snV1_21_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 11 qs)] stops snV1_21_11 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 11 qs)]) st :=
  hA.walk hp wkV1_21_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_21_11]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 11 qs)` (`wkV1_22`): 11 leaves, 0 given. -/
theorem qwV1_22 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 11 qs).i) (Xc (((vd 1).cs id).getD 11 qs)))
    (hsub : ∀ B ∈ [snV1_22_1, snV1_22_2, snV1_22_3, (((vd 1).cs id).getD 17 qs), snV1_22_6, snV1_22_7, snV1_22_10], ∀ σr g d, Xc (((vd 1).cs id).getD 11 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 11 qs)) (((vd 1).cs id).getD 11 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 11 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_22_1, snV1_22_2, snV1_22_3, (((vd 1).cs id).getD 17 qs), snV1_22_6, snV1_22_7, snV1_22_10]) st :=
  hA.walk hp wkV1_22 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_22_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV1_22_1 pwV1_22_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV1_22_2 pwV1_22_2, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_22_3 pwV1_22_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_22_4 pwV1_22_4, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_22_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV1_22_6 pwV1_22_6, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV1_22_7 pwV1_22_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_22_8 pwV1_22_8, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_22_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hA hm hpc okV1_22_10 qkV1_22_10 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snV1_22_1` (`wkV1_22_1`): 1 leaves, 1 given. -/
theorem qwV1_22_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_22_1) snV1_22_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)] stops snV1_22_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV1_22_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_22_1]; rfl) _ h, trivial⟩

/-- The walk from `snV1_22_2` (`wkV1_22_2`): 1 leaves, 1 given. -/
theorem qwV1_22_2 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_22_2) snV1_22_2 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)] stops snV1_22_2 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV1_22_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_22_2]; rfl) _ h, trivial⟩

/-- The walk from `snV1_22_3` (`wkV1_22_3`): 1 leaves, 1 given. -/
theorem qwV1_22_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_22_3) snV1_22_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_22_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_22_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_22_3]; rfl) _ h, trivial⟩

/-- The walk from `snV1_22_6` (`wkV1_22_6`): 1 leaves, 1 given. -/
theorem qwV1_22_6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_22_6) snV1_22_6 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_22_6 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_22_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_22_6]; rfl) _ h, trivial⟩

/-- The walk from `snV1_22_7` (`wkV1_22_7`): 1 leaves, 1 given. -/
theorem qwV1_22_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_22_7) snV1_22_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_22_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_22_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_22_7]; rfl) _ h, trivial⟩

/-- The walk from `snV1_22_10` (`wkV1_22_10`): 1 leaves, 1 given. -/
theorem qwV1_22_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_22_10) snV1_22_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 12 qs)] stops snV1_22_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 12 qs)]) st :=
  hA.walk hp wkV1_22_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_22_10]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 12 qs)` (`wkV1_23`): 18 leaves, 0 given. -/
theorem qwV1_23 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 12 qs).i) (Xc (((vd 1).cs id).getD 12 qs)))
    (hsub : ∀ B ∈ [snV1_23_0, snV1_23_1, (((vd 1).cs id).getD 17 qs), snV1_23_4, snV1_23_5, snV1_23_8, snV1_23_9, snV1_23_10, snV1_23_13, snV1_23_14], ∀ σr g d, Xc (((vd 1).cs id).getD 12 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 12 qs)) (((vd 1).cs id).getD 12 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 12 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_23_0, snV1_23_1, (((vd 1).cs id).getD 17 qs), snV1_23_4, snV1_23_5, snV1_23_8, snV1_23_9, snV1_23_10, snV1_23_13, snV1_23_14]) st :=
  hA.walk hp wkV1_23 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV1_23_0 pwV1_23_0, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV1_23_1 pwV1_23_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_23_2 pwV1_23_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_23_4 pwV1_23_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV1_23_5 pwV1_23_5, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_23_6 pwV1_23_6, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV1_23_8 pwV1_23_8, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okV1_23_9 pwV1_23_9, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpool hA hm hpc okV1_23_10 pwV1_23_10, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_23_11 pwV1_23_11, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hpool hA hm hpc okV1_23_13 pwV1_23_13, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) hpool hA hm hpc okV1_23_14 pwV1_23_14, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_23_15 pwV1_23_15, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_23_S5 (by decide) hpc, trivial⟩

/-- The walk from `snV1_23_0` (`wkV1_23_0`): 1 leaves, 1 given. -/
theorem qwV1_23_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_0) snV1_23_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)] stops snV1_23_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV1_23_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_0]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_1` (`wkV1_23_1`): 1 leaves, 1 given. -/
theorem qwV1_23_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_1) snV1_23_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_23_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_23_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_1]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_4` (`wkV1_23_4`): 1 leaves, 1 given. -/
theorem qwV1_23_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_4) snV1_23_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_23_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_23_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_4]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_5` (`wkV1_23_5`): 1 leaves, 1 given. -/
theorem qwV1_23_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_5) snV1_23_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_23_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_23_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_5]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_8` (`wkV1_23_8`): 1 leaves, 1 given. -/
theorem qwV1_23_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_8) snV1_23_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)] stops snV1_23_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV1_23_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_8]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_9` (`wkV1_23_9`): 1 leaves, 1 given. -/
theorem qwV1_23_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_9) snV1_23_9 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)] stops snV1_23_9 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV1_23_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_9]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_10` (`wkV1_23_10`): 1 leaves, 1 given. -/
theorem qwV1_23_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_10) snV1_23_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_23_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_23_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_10]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_13` (`wkV1_23_13`): 1 leaves, 1 given. -/
theorem qwV1_23_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_13) snV1_23_13 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_23_13 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_23_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_13]; rfl) _ h, trivial⟩

/-- The walk from `snV1_23_14` (`wkV1_23_14`): 1 leaves, 1 given. -/
theorem qwV1_23_14 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_23_14) snV1_23_14 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_23_14 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_23_14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_23_14]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 13 qs)` (`wkV1_24`): 16 leaves, 5 given. -/
theorem qwV1_24 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 13 qs).i) (Xc (((vd 1).cs id).getD 13 qs)))
    (hsub : ∀ B ∈ [snV1_24_0, snV1_24_1, (((vd 1).cs id).getD 17 qs), snV1_24_4, snV1_24_5], ∀ σr g d, Xc (((vd 1).cs id).getD 13 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 13 qs)) (((vd 1).cs id).getD 13 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 13 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_24_0, snV1_24_1, (((vd 1).cs id).getD 17 qs), snV1_24_4, snV1_24_5, snV1_24_8, snV1_24_9, snV1_24_12, snV1_24_13] (stops ++ calls) (((vd 1).cs id).getD 13 qs) [8, 9, 10, 13, 14] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_24_0, snV1_24_1, (((vd 1).cs id).getD 17 qs), snV1_24_4, snV1_24_5, snV1_24_8, snV1_24_9, snV1_24_12, snV1_24_13]) st :=
  hA.walk hp wkV1_24 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV1_24_0 pwV1_24_0, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV1_24_1 pwV1_24_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_24_2 pwV1_24_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_24_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_24_4 pwV1_24_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV1_24_5 pwV1_24_5, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_24_6 pwV1_24_6, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_24_S2 (by decide) hpc, fun _ h => hman 8 (by decide) _ (by rw [wkV1_24]; rfl) _ h, fun _ h => hman 9 (by decide) _ (by rw [wkV1_24]; rfl) _ h, fun _ h => hman 10 (by decide) _ (by rw [wkV1_24]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_24_S6 (by decide) hpc, fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ h => hman 13 (by decide) _ (by rw [wkV1_24]; rfl) _ h, fun _ h => hman 14 (by decide) _ (by rw [wkV1_24]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_24_S6 (by decide) hpc, trivial⟩

/-- The walk from `snV1_24_0` (`wkV1_24_0`): 1 leaves, 1 given. -/
theorem qwV1_24_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_0) snV1_24_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)] stops snV1_24_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV1_24_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_0]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_1` (`wkV1_24_1`): 1 leaves, 1 given. -/
theorem qwV1_24_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_1) snV1_24_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_24_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_24_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_1]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_4` (`wkV1_24_4`): 1 leaves, 1 given. -/
theorem qwV1_24_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_4) snV1_24_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_24_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_24_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_4]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_5` (`wkV1_24_5`): 1 leaves, 1 given. -/
theorem qwV1_24_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_5) snV1_24_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_24_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_24_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_5]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_8` (`wkV1_24_8`): 1 leaves, 1 given. -/
theorem qwV1_24_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_8) snV1_24_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)] stops snV1_24_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV1_24_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_8]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_9` (`wkV1_24_9`): 1 leaves, 1 given. -/
theorem qwV1_24_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_9) snV1_24_9 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_24_9 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_24_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_9]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_12` (`wkV1_24_12`): 1 leaves, 1 given. -/
theorem qwV1_24_12 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_12) snV1_24_12 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_24_12 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_24_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_12]; rfl) _ h, trivial⟩

/-- The walk from `snV1_24_13` (`wkV1_24_13`): 1 leaves, 1 given. -/
theorem qwV1_24_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_24_13) snV1_24_13 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_24_13 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_24_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_24_13]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 14 qs)` (`wkV1_25`): 7 leaves, 0 given. -/
theorem qwV1_25 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 14 qs).i) (Xc (((vd 1).cs id).getD 14 qs)))
    (hsub : ∀ B ∈ [snV1_25_0, snV1_25_1, (((vd 1).cs id).getD 17 qs), snV1_25_4], ∀ σr g d, Xc (((vd 1).cs id).getD 14 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 14 qs)) (((vd 1).cs id).getD 14 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 14 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_25_0, snV1_25_1, (((vd 1).cs id).getD 17 qs), snV1_25_4]) st :=
  hA.walk hp wkV1_25 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_25_0 qkV1_25_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV1_25_1 pwV1_25_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_25_2 pwV1_25_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_25_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV1_25_4 pwV1_25_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV1_25_5 pwV1_25_5, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_25_S2 (by decide) hpc, trivial⟩

/-- The walk from `snV1_25_0` (`wkV1_25_0`): 1 leaves, 1 given. -/
theorem qwV1_25_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_25_0) snV1_25_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)] stops snV1_25_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV1_25_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_25_0]; rfl) _ h, trivial⟩

/-- The walk from `snV1_25_1` (`wkV1_25_1`): 1 leaves, 1 given. -/
theorem qwV1_25_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_25_1) snV1_25_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_25_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_25_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_25_1]; rfl) _ h, trivial⟩

/-- The walk from `snV1_25_4` (`wkV1_25_4`): 1 leaves, 1 given. -/
theorem qwV1_25_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_25_4) snV1_25_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)] stops snV1_25_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV1_25_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_25_4]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 15 qs)` (`wkV1_26`): 6 leaves, 3 given. -/
theorem qwV1_26 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 15 qs).i) (Xc (((vd 1).cs id).getD 15 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 17 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 15 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 15 qs)) (((vd 1).cs id).getD 15 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 15 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs), (((vd 1).cs id).getD 17 qs)] stops (((vd 1).cs id).getD 15 qs) [0, 3, 4] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 16 qs), (((vd 1).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV1_26 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_26]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okV1_26_1 pwV1_26_1, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_26_S1 (by decide) hpc, fun _ h => hman 3 (by decide) _ (by rw [wkV1_26]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkV1_26]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_26_S3 (by decide) hpc, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 16 qs)` (`wkV1_27`): 2 leaves, 0 given. -/
theorem qwV1_27 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 16 qs).i) (Xc (((vd 1).cs id).getD 16 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 17 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 16 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 16 qs)) (((vd 1).cs id).getD 16 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV1_27 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_27_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_27_S0 (by decide) hpc, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 17 qs)` (`wkV1_28`): 3 leaves, 3 given. -/
theorem qwV1_28 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 17 qs)) (((vd 1).cs id).getD 17 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 19 qs), (((vd 1).cs id).getD 18 qs)] stops (((vd 1).cs id).getD 17 qs) [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 19 qs), (((vd 1).cs id).getD 18 qs)]) st :=
  hA.walk hp wkV1_28 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_28]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkV1_28]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV1_28]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 18 qs)` (`wkV1_29`): 6 leaves, 4 given. -/
theorem qwV1_29 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 18 qs).i) (Xc (((vd 1).cs id).getD 18 qs)))
    (hsub : ∀ B ∈ [(((vd 1).cs id).getD 19 qs)], ∀ σr g d, Xc (((vd 1).cs id).getD 18 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 18 qs)) (((vd 1).cs id).getD 18 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 19 qs), (((vd 1).cs id).getD 18 qs)] stops (((vd 1).cs id).getD 18 qs) [1, 2, 4, 5] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 19 qs), (((vd 1).cs id).getD 18 qs)]) st :=
  hA.walk hp wkV1_29 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_29_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV1_29]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV1_29]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_29_3 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 4 (by decide) _ (by rw [wkV1_29]; rfl) _ h, fun _ h => hman 5 (by decide) _ (by rw [wkV1_29]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 1).cs id).getD 19 qs)` (`wkV1_30`): 1 leaves, 0 given. -/
theorem qwV1_30 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 19 qs).i) (Xc (((vd 1).cs id).getD 19 qs)))
    (hsub : ∀ B ∈ [(tn 1)], ∀ σr g d, Xc (((vd 1).cs id).getD 19 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 19 qs)) (((vd 1).cs id).getD 19 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tn 1)]) st :=
  hA.walk hp wkV1_30 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV1_30_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(((vd 1).cs id).getD 20 qs)` (`wkV1_31`): 6 leaves, 2 given. -/
theorem qwV1_31 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 1).cs id).getD 20 qs).i) (Xc (((vd 1).cs id).getD 20 qs)))
    (hsub : ∀ B ∈ [snV1_31_0, snV1_31_5], ∀ σr g d, Xc (((vd 1).cs id).getD 20 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 1).cs id).getD 20 qs)) (((vd 1).cs id).getD 20 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 1).cs id).getD 20 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_31_0, (((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 5 qs), snV1_31_5] (stops ++ calls) (((vd 1).cs id).getD 20 qs) [3, 4] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV1_31_0, (((vd 1).cs id).getD 6 qs), (((vd 1).cs id).getD 5 qs), snV1_31_5]) st :=
  hA.walk hp wkV1_31 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV1_31_0 pwV1_31_0, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_31_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV1_31_S2 (by decide) hpc, fun _ h => hman 3 (by decide) _ (by rw [wkV1_31]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkV1_31]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV1_31_5 qkV1_31_5 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snV1_31_0` (`wkV1_31_0`): 1 leaves, 1 given. -/
theorem qwV1_31_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_31_0) snV1_31_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 4 qs)] stops snV1_31_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 4 qs)]) st :=
  hA.walk hp wkV1_31_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_31_0]; rfl) _ h, trivial⟩

/-- The walk from `snV1_31_5` (`wkV1_31_5`): 1 leaves, 1 given. -/
theorem qwV1_31_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV1_31_5) snV1_31_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 3 qs)] stops snV1_31_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 1).cs id).getD 3 qs)]) st :=
  hA.walk hp wkV1_31_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV1_31_5]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
