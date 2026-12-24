module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.V2a
public import ProverAsm.Bus.X64.Products.Q.Walks.V2b
public import ProverAsm.Bus.X64.Products.Q.Walks.V2c

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/V2a` to `Q/Walks/V2c`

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

/-- The walk from `(tl 2)` (`wkV2_0`): 5 leaves, 0 given. -/
theorem qwV2_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tl 2).i) (Xc (tl 2)))
    (hsub : ∀ B ∈ [snV2_0_0, (tn 2), (vs 2 3321), snV2_0_3, (vt 2)], ∀ σr g d, Xc (tl 2) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tl 2)) (tl 2) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_0_0, (tn 2), (vs 2 3321), snV2_0_3, (vt 2)]) st :=
  hA.walk hp wkV2_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_0_0 qkV2_0_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV2_0_1 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okV2_0_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hA hm hpc okV2_0_3 qkV2_0_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hA hm hpc okV2_0_4 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `snV2_0_0` (`wkV2_0_0`): 1 leaves, 1 given. -/
theorem qwV2_0_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_0_0) snV2_0_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sc 2 3283)] stops snV2_0_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sc 2 3283)]) st :=
  hA.walk hp wkV2_0_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_0_0]; rfl) _ h, trivial⟩

/-- The walk from `snV2_0_3` (`wkV2_0_3`): 1 leaves, 1 given. -/
theorem qwV2_0_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_0_3) snV2_0_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vti 2)] stops snV2_0_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vti 2)]) st :=
  hA.walk hp wkV2_0_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_0_3]; rfl) _ h, trivial⟩

/-- The walk from `(tn 2)` (`wkV2_1`): 2 leaves, 1 given. -/
theorem qwV2_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (tn 2).i) (Xc (tn 2)))
    (hsub : ∀ B ∈ [(fin 5145)], ∀ σr g d, Xc (tn 2) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (tn 2)) (tn 2) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(fin 5145)] stops (tn 2) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(fin 5145)]) st :=
  hA.walk hp wkV2_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_1_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV2_1]; rfl) _ h, trivial⟩

/-- The walk from `(vt 2)` (`wkV2_2`): 3 leaves, 2 given. -/
theorem qwV2_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vt 2)) (vt 2) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).zC, (vpm 2)] stops (vt 2) [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).zC, (vpm 2)]) st :=
  hA.walk hp wkV2_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_2_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkV2_2]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV2_2]; rfl) _ h, trivial⟩

/-- The walk from `(vti 2)` (`wkV2_3`): 1 leaves, 0 given. -/
theorem qwV2_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (vti 2).i) (Xc (vti 2)))
    (hsub : ∀ B ∈ [(vt 2)], ∀ σr g d, Xc (vti 2) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vti 2)) (vti 2) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vt 2)]) st :=
  hA.walk hp wkV2_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_3_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(vpm 2)` (`wkV2_4`): 3 leaves, 1 given. -/
theorem qwV2_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vpm 2)) (vpm 2) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).zC] stops (vpm 2) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).zC]) st :=
  hA.walk hp wkV2_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_4_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_4_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkV2_4]; rfl) _ h, trivial⟩

/-- The walk from `(vs 2 3321)` (`wkV2_5`): 1 leaves, 1 given. -/
theorem qwV2_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vs 2 3321)) (vs 2 3321) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vs 2 3327)] stops (vs 2 3321) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vs 2 3327)]) st :=
  hA.walk hp wkV2_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_5]; rfl) _ h, trivial⟩

/-- The walk from `(vs 2 3327)` (`wkV2_6`): 2 leaves, 0 given. -/
theorem qwV2_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (vs 2 3327).i) (Xc (vs 2 3327)))
    (hsub : ∀ B ∈ [(vs 2 3321), (tn 2)], ∀ σr g d, Xc (vs 2 3327) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vs 2 3327)) (vs 2 3327) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vs 2 3321), (tn 2)]) st :=
  hA.walk hp wkV2_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_6_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV2_6_1 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(vd 2).zC` (`wkV2_7`): 3 leaves, 2 given. -/
theorem qwV2_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (vd 2).zC.i) (Xc (vd 2).zC))
    (hsub : ∀ B ∈ [(vd 2).zjC], ∀ σr g d, Xc (vd 2).zC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 2).zC) (vd 2).zC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).zjC, (vd 2).z4C, (vd 2).z1C] stops (vd 2).zC [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).zjC, (vd 2).z4C, (vd 2).z1C]) st :=
  hA.walk hp wkV2_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_7_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV2_7]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV2_7]; rfl) _ h, trivial⟩

/-- The walk from `(vd 2).z4C` (`wkV2_8`): 3 leaves, 3 given. -/
theorem qwV2_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 2).z4C) (vd 2).z4C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).z4C, (vd 2).zjC, (vd 2).z1C] stops (vd 2).z4C [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).z4C, (vd 2).zjC, (vd 2).z1C]) st :=
  hA.walk hp wkV2_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_8]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkV2_8]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV2_8]; rfl) _ h, trivial⟩

/-- The walk from `(vd 2).z1C` (`wkV2_9`): 2 leaves, 2 given. -/
theorem qwV2_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 2).z1C) (vd 2).z1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).z1C, (vd 2).zjC] stops (vd 2).z1C [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(vd 2).z1C, (vd 2).zjC]) st :=
  hA.walk hp wkV2_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_9]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkV2_9]; rfl) _ h, trivial⟩

/-- The walk from `(vd 2).zjC` (`wkV2_10`): 2 leaves, 1 given. -/
theorem qwV2_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (vd 2).zjC) (vd 2).zjC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 1 qs), (((vd 2).cs id).getD 0 qs)] stops (vd 2).zjC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 1 qs), (((vd 2).cs id).getD 0 qs)]) st :=
  hA.walk hp wkV2_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ h => hman 1 (by decide) _ (by rw [wkV2_10]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 0 qs)` (`wkV2_11`): 6 leaves, 1 given. -/
theorem qwV2_11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 0 qs).i) (Xc (((vd 2).cs id).getD 0 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 17 qs), snV2_11_1, snV2_11_3, snV2_11_4], ∀ σr g d, Xc (((vd 2).cs id).getD 0 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 0 qs)) (((vd 2).cs id).getD 0 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs), snV2_11_1, snV2_11_3, snV2_11_4, (((vd 2).cs id).getD 20 qs)] (stops ++ calls) (((vd 2).cs id).getD 0 qs) [5] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs), snV2_11_1, snV2_11_3, snV2_11_4, (((vd 2).cs id).getD 20 qs)]) st :=
  hA.walk hp wkV2_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_11_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV2_11_1 qkV2_11_1 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_11_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okV2_11_3 qkV2_11_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hA hm hpc okV2_11_4 qkV2_11_4 (snapσ_qKc _ _ _) (by decide), fun _ h => hman 5 (by decide) _ (by rw [wkV2_11]; rfl) _ h, trivial⟩

/-- The walk from `snV2_11_1` (`wkV2_11_1`): 1 leaves, 1 given. -/
theorem qwV2_11_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_11_1) snV2_11_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs)] stops snV2_11_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV2_11_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_11_1]; rfl) _ h, trivial⟩

/-- The walk from `snV2_11_3` (`wkV2_11_3`): 1 leaves, 1 given. -/
theorem qwV2_11_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_11_3) snV2_11_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs)] stops snV2_11_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV2_11_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_11_3]; rfl) _ h, trivial⟩

/-- The walk from `snV2_11_4` (`wkV2_11_4`): 1 leaves, 1 given. -/
theorem qwV2_11_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_11_4) snV2_11_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 2 qs)] stops snV2_11_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 2 qs)]) st :=
  hA.walk hp wkV2_11_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_11_4]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 1 qs)` (`wkV2_12`): 1 leaves, 0 given. -/
theorem qwV2_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 1 qs).i) (Xc (((vd 2).cs id).getD 1 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 0 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 1 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 1 qs)) (((vd 2).cs id).getD 1 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 0 qs)]) st :=
  hA.walk hp wkV2_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_12_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(((vd 2).cs id).getD 2 qs)` (`wkV2_13`): 1 leaves, 1 given. -/
theorem qwV2_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 2 qs)) (((vd 2).cs id).getD 2 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 20 qs)] stops (((vd 2).cs id).getD 2 qs) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 20 qs)]) st :=
  hA.walk hp wkV2_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_13]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 3 qs)` (`wkV2_14`): 5 leaves, 1 given. -/
theorem qwV2_14 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 3 qs).i) (Xc (((vd 2).cs id).getD 3 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 3 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 3 qs)) (((vd 2).cs id).getD 3 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 3 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 5 qs), (((vd 2).cs id).getD 4 qs)] stops (((vd 2).cs id).getD 3 qs) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 5 qs), (((vd 2).cs id).getD 4 qs)]) st :=
  hA.walk hp wkV2_14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_14_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_14_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkV2_14]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okV2_14_3 pwV2_14_3, fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 4 qs)` (`wkV2_15`): 4 leaves, 1 given. -/
theorem qwV2_15 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 4 qs).i) (Xc (((vd 2).cs id).getD 4 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 4 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 4 qs)) (((vd 2).cs id).getD 4 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 4 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 5 qs)] stops (((vd 2).cs id).getD 4 qs) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 5 qs)]) st :=
  hA.walk hp wkV2_15 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_15_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkV2_15]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okV2_15_2 pwV2_15_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_15_S3 (by decide) hpc, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 5 qs)` (`wkV2_16`): 1 leaves, 1 given. -/
theorem qwV2_16 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 5 qs)) (((vd 2).cs id).getD 5 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 8 qs)] stops (((vd 2).cs id).getD 5 qs) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 8 qs)]) st :=
  hA.walk hp wkV2_16 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_16]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 6 qs)` (`wkV2_17`): 7 leaves, 5 given. -/
theorem qwV2_17 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 6 qs).i) (Xc (((vd 2).cs id).getD 6 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 6 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 6 qs)) (((vd 2).cs id).getD 6 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 5 qs), (((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 7 qs)] stops (((vd 2).cs id).getD 6 qs) [1, 3, 4, 5, 6] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 5 qs), (((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 7 qs)]) st :=
  hA.walk hp wkV2_17 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_17_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV2_17]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_17_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 3 (by decide) _ (by rw [wkV2_17]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkV2_17]; rfl) _ h, fun _ h => hman 5 (by decide) _ (by rw [wkV2_17]; rfl) _ h, fun _ h => hman 6 (by decide) _ (by rw [wkV2_17]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 7 qs)` (`wkV2_18`): 2 leaves, 1 given. -/
theorem qwV2_18 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 7 qs).i) (Xc (((vd 2).cs id).getD 7 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 5 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 7 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 7 qs)) (((vd 2).cs id).getD 7 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 5 qs), (((vd 2).cs id).getD 6 qs)] stops (((vd 2).cs id).getD 7 qs) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 5 qs), (((vd 2).cs id).getD 6 qs)]) st :=
  hA.walk hp wkV2_18 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_18_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV2_18]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 8 qs)` (`wkV2_19`): 1 leaves, 0 given. -/
theorem qwV2_19 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 8 qs).i) (Xc (((vd 2).cs id).getD 8 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 9 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 8 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 8 qs)) (((vd 2).cs id).getD 8 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 9 qs)]) st :=
  hA.walk hp wkV2_19 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_19_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(((vd 2).cs id).getD 9 qs)` (`wkV2_20`): 13 leaves, 0 given. -/
theorem qwV2_20 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 9 qs).i) (Xc (((vd 2).cs id).getD 9 qs)))
    (hsub : ∀ B ∈ [snV2_20_0, snV2_20_2, snV2_20_3, (((vd 2).cs id).getD 17 qs), snV2_20_6, snV2_20_7, snV2_20_10, (((vd 2).cs id).getD 10 qs), (((vd 2).cs id).getD 9 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 9 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 9 qs)) (((vd 2).cs id).getD 9 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 9 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_20_0, snV2_20_2, snV2_20_3, (((vd 2).cs id).getD 17 qs), snV2_20_6, snV2_20_7, snV2_20_10, (((vd 2).cs id).getD 10 qs), (((vd 2).cs id).getD 9 qs)]) st :=
  hA.walk hp wkV2_20 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV2_20_0 pwV2_20_0, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_20_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV2_20_2 pwV2_20_2, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_20_3 pwV2_20_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_20_4 pwV2_20_4, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_20_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV2_20_6 pwV2_20_6, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV2_20_7 pwV2_20_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_20_8 pwV2_20_8, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_20_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okV2_20_10 pwV2_20_10, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpool hA hm hpc okV2_20_11 pwV2_20_11, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hA hm hpc okV2_20_12 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `snV2_20_0` (`wkV2_20_0`): 1 leaves, 1 given. -/
theorem qwV2_20_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_20_0) snV2_20_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 12 qs)] stops snV2_20_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 12 qs)]) st :=
  hA.walk hp wkV2_20_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_20_0]; rfl) _ h, trivial⟩

/-- The walk from `snV2_20_2` (`wkV2_20_2`): 1 leaves, 1 given. -/
theorem qwV2_20_2 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_20_2) snV2_20_2 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)] stops snV2_20_2 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV2_20_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_20_2]; rfl) _ h, trivial⟩

/-- The walk from `snV2_20_3` (`wkV2_20_3`): 1 leaves, 1 given. -/
theorem qwV2_20_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_20_3) snV2_20_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_20_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_20_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_20_3]; rfl) _ h, trivial⟩

/-- The walk from `snV2_20_6` (`wkV2_20_6`): 1 leaves, 1 given. -/
theorem qwV2_20_6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_20_6) snV2_20_6 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_20_6 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_20_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_20_6]; rfl) _ h, trivial⟩

/-- The walk from `snV2_20_7` (`wkV2_20_7`): 1 leaves, 1 given. -/
theorem qwV2_20_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_20_7) snV2_20_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_20_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_20_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_20_7]; rfl) _ h, trivial⟩

/-- The walk from `snV2_20_10` (`wkV2_20_10`): 1 leaves, 1 given. -/
theorem qwV2_20_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_20_10) snV2_20_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 11 qs)] stops snV2_20_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 11 qs)]) st :=
  hA.walk hp wkV2_20_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_20_10]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 10 qs)` (`wkV2_21`): 12 leaves, 0 given. -/
theorem qwV2_21 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 10 qs).i) (Xc (((vd 2).cs id).getD 10 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 10 qs), snV2_21_1, snV2_21_3, snV2_21_4, (((vd 2).cs id).getD 17 qs), snV2_21_7, snV2_21_8, snV2_21_11], ∀ σr g d, Xc (((vd 2).cs id).getD 10 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 10 qs)) (((vd 2).cs id).getD 10 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 10 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 10 qs), snV2_21_1, snV2_21_3, snV2_21_4, (((vd 2).cs id).getD 17 qs), snV2_21_7, snV2_21_8, snV2_21_11]) st :=
  hA.walk hp wkV2_21 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_21_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV2_21_1 pwV2_21_1, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_21_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_21_3 pwV2_21_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_21_4 pwV2_21_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV2_21_5 pwV2_21_5, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_21_S5 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV2_21_7 pwV2_21_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okV2_21_8 pwV2_21_8, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV2_21_9 pwV2_21_9, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_21_S5 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hA hm hpc okV2_21_11 qkV2_21_11 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snV2_21_1` (`wkV2_21_1`): 1 leaves, 1 given. -/
theorem qwV2_21_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_21_1) snV2_21_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 12 qs)] stops snV2_21_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 12 qs)]) st :=
  hA.walk hp wkV2_21_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_21_1]; rfl) _ h, trivial⟩

/-- The walk from `snV2_21_3` (`wkV2_21_3`): 1 leaves, 1 given. -/
theorem qwV2_21_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_21_3) snV2_21_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)] stops snV2_21_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV2_21_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_21_3]; rfl) _ h, trivial⟩

/-- The walk from `snV2_21_4` (`wkV2_21_4`): 1 leaves, 1 given. -/
theorem qwV2_21_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_21_4) snV2_21_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_21_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_21_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_21_4]; rfl) _ h, trivial⟩

/-- The walk from `snV2_21_7` (`wkV2_21_7`): 1 leaves, 1 given. -/
theorem qwV2_21_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_21_7) snV2_21_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_21_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_21_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_21_7]; rfl) _ h, trivial⟩

/-- The walk from `snV2_21_8` (`wkV2_21_8`): 1 leaves, 1 given. -/
theorem qwV2_21_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_21_8) snV2_21_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_21_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_21_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_21_8]; rfl) _ h, trivial⟩

/-- The walk from `snV2_21_11` (`wkV2_21_11`): 1 leaves, 1 given. -/
theorem qwV2_21_11 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_21_11) snV2_21_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 11 qs)] stops snV2_21_11 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 11 qs)]) st :=
  hA.walk hp wkV2_21_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_21_11]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 11 qs)` (`wkV2_22`): 11 leaves, 0 given. -/
theorem qwV2_22 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 11 qs).i) (Xc (((vd 2).cs id).getD 11 qs)))
    (hsub : ∀ B ∈ [snV2_22_1, snV2_22_2, snV2_22_3, (((vd 2).cs id).getD 17 qs), snV2_22_6, snV2_22_7, snV2_22_10], ∀ σr g d, Xc (((vd 2).cs id).getD 11 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 11 qs)) (((vd 2).cs id).getD 11 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 11 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_22_1, snV2_22_2, snV2_22_3, (((vd 2).cs id).getD 17 qs), snV2_22_6, snV2_22_7, snV2_22_10]) st :=
  hA.walk hp wkV2_22 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_22_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV2_22_1 pwV2_22_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV2_22_2 pwV2_22_2, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_22_3 pwV2_22_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_22_4 pwV2_22_4, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_22_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV2_22_6 pwV2_22_6, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV2_22_7 pwV2_22_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_22_8 pwV2_22_8, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_22_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hA hm hpc okV2_22_10 qkV2_22_10 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snV2_22_1` (`wkV2_22_1`): 1 leaves, 1 given. -/
theorem qwV2_22_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_22_1) snV2_22_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)] stops snV2_22_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV2_22_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_22_1]; rfl) _ h, trivial⟩

/-- The walk from `snV2_22_2` (`wkV2_22_2`): 1 leaves, 1 given. -/
theorem qwV2_22_2 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_22_2) snV2_22_2 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)] stops snV2_22_2 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV2_22_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_22_2]; rfl) _ h, trivial⟩

/-- The walk from `snV2_22_3` (`wkV2_22_3`): 1 leaves, 1 given. -/
theorem qwV2_22_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_22_3) snV2_22_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_22_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_22_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_22_3]; rfl) _ h, trivial⟩

/-- The walk from `snV2_22_6` (`wkV2_22_6`): 1 leaves, 1 given. -/
theorem qwV2_22_6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_22_6) snV2_22_6 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_22_6 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_22_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_22_6]; rfl) _ h, trivial⟩

/-- The walk from `snV2_22_7` (`wkV2_22_7`): 1 leaves, 1 given. -/
theorem qwV2_22_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_22_7) snV2_22_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_22_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_22_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_22_7]; rfl) _ h, trivial⟩

/-- The walk from `snV2_22_10` (`wkV2_22_10`): 1 leaves, 1 given. -/
theorem qwV2_22_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_22_10) snV2_22_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 12 qs)] stops snV2_22_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 12 qs)]) st :=
  hA.walk hp wkV2_22_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_22_10]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 12 qs)` (`wkV2_23`): 18 leaves, 0 given. -/
theorem qwV2_23 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 12 qs).i) (Xc (((vd 2).cs id).getD 12 qs)))
    (hsub : ∀ B ∈ [snV2_23_0, snV2_23_1, (((vd 2).cs id).getD 17 qs), snV2_23_4, snV2_23_5, snV2_23_8, snV2_23_9, snV2_23_10, snV2_23_13, snV2_23_14], ∀ σr g d, Xc (((vd 2).cs id).getD 12 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 12 qs)) (((vd 2).cs id).getD 12 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 12 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_23_0, snV2_23_1, (((vd 2).cs id).getD 17 qs), snV2_23_4, snV2_23_5, snV2_23_8, snV2_23_9, snV2_23_10, snV2_23_13, snV2_23_14]) st :=
  hA.walk hp wkV2_23 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV2_23_0 pwV2_23_0, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV2_23_1 pwV2_23_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_23_2 pwV2_23_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_23_4 pwV2_23_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV2_23_5 pwV2_23_5, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_23_6 pwV2_23_6, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okV2_23_8 pwV2_23_8, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okV2_23_9 pwV2_23_9, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpool hA hm hpc okV2_23_10 pwV2_23_10, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_23_11 pwV2_23_11, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hpool hA hm hpc okV2_23_13 pwV2_23_13, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) hpool hA hm hpc okV2_23_14 pwV2_23_14, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_23_15 pwV2_23_15, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_23_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_23_S5 (by decide) hpc, trivial⟩

/-- The walk from `snV2_23_0` (`wkV2_23_0`): 1 leaves, 1 given. -/
theorem qwV2_23_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_0) snV2_23_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)] stops snV2_23_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV2_23_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_0]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_1` (`wkV2_23_1`): 1 leaves, 1 given. -/
theorem qwV2_23_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_1) snV2_23_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_23_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_23_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_1]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_4` (`wkV2_23_4`): 1 leaves, 1 given. -/
theorem qwV2_23_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_4) snV2_23_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_23_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_23_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_4]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_5` (`wkV2_23_5`): 1 leaves, 1 given. -/
theorem qwV2_23_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_5) snV2_23_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_23_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_23_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_5]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_8` (`wkV2_23_8`): 1 leaves, 1 given. -/
theorem qwV2_23_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_8) snV2_23_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)] stops snV2_23_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 13 qs)]) st :=
  hA.walk hp wkV2_23_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_8]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_9` (`wkV2_23_9`): 1 leaves, 1 given. -/
theorem qwV2_23_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_9) snV2_23_9 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)] stops snV2_23_9 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV2_23_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_9]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_10` (`wkV2_23_10`): 1 leaves, 1 given. -/
theorem qwV2_23_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_10) snV2_23_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_23_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_23_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_10]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_13` (`wkV2_23_13`): 1 leaves, 1 given. -/
theorem qwV2_23_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_13) snV2_23_13 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_23_13 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_23_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_13]; rfl) _ h, trivial⟩

/-- The walk from `snV2_23_14` (`wkV2_23_14`): 1 leaves, 1 given. -/
theorem qwV2_23_14 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_23_14) snV2_23_14 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_23_14 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_23_14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_23_14]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 13 qs)` (`wkV2_24`): 16 leaves, 5 given. -/
theorem qwV2_24 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 13 qs).i) (Xc (((vd 2).cs id).getD 13 qs)))
    (hsub : ∀ B ∈ [snV2_24_0, snV2_24_1, (((vd 2).cs id).getD 17 qs), snV2_24_4, snV2_24_5], ∀ σr g d, Xc (((vd 2).cs id).getD 13 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 13 qs)) (((vd 2).cs id).getD 13 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 13 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_24_0, snV2_24_1, (((vd 2).cs id).getD 17 qs), snV2_24_4, snV2_24_5, snV2_24_8, snV2_24_9, snV2_24_12, snV2_24_13] (stops ++ calls) (((vd 2).cs id).getD 13 qs) [8, 9, 10, 13, 14] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_24_0, snV2_24_1, (((vd 2).cs id).getD 17 qs), snV2_24_4, snV2_24_5, snV2_24_8, snV2_24_9, snV2_24_12, snV2_24_13]) st :=
  hA.walk hp wkV2_24 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV2_24_0 pwV2_24_0, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV2_24_1 pwV2_24_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_24_2 pwV2_24_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_24_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_24_4 pwV2_24_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okV2_24_5 pwV2_24_5, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_24_6 pwV2_24_6, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_24_S2 (by decide) hpc, fun _ h => hman 8 (by decide) _ (by rw [wkV2_24]; rfl) _ h, fun _ h => hman 9 (by decide) _ (by rw [wkV2_24]; rfl) _ h, fun _ h => hman 10 (by decide) _ (by rw [wkV2_24]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_24_S6 (by decide) hpc, fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ h => hman 13 (by decide) _ (by rw [wkV2_24]; rfl) _ h, fun _ h => hman 14 (by decide) _ (by rw [wkV2_24]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_24_S6 (by decide) hpc, trivial⟩

/-- The walk from `snV2_24_0` (`wkV2_24_0`): 1 leaves, 1 given. -/
theorem qwV2_24_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_0) snV2_24_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)] stops snV2_24_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV2_24_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_0]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_1` (`wkV2_24_1`): 1 leaves, 1 given. -/
theorem qwV2_24_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_1) snV2_24_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_24_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_24_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_1]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_4` (`wkV2_24_4`): 1 leaves, 1 given. -/
theorem qwV2_24_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_4) snV2_24_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_24_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_24_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_4]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_5` (`wkV2_24_5`): 1 leaves, 1 given. -/
theorem qwV2_24_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_5) snV2_24_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_24_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_24_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_5]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_8` (`wkV2_24_8`): 1 leaves, 1 given. -/
theorem qwV2_24_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_8) snV2_24_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)] stops snV2_24_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 14 qs)]) st :=
  hA.walk hp wkV2_24_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_8]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_9` (`wkV2_24_9`): 1 leaves, 1 given. -/
theorem qwV2_24_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_9) snV2_24_9 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_24_9 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_24_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_9]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_12` (`wkV2_24_12`): 1 leaves, 1 given. -/
theorem qwV2_24_12 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_12) snV2_24_12 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_24_12 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_24_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_12]; rfl) _ h, trivial⟩

/-- The walk from `snV2_24_13` (`wkV2_24_13`): 1 leaves, 1 given. -/
theorem qwV2_24_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_24_13) snV2_24_13 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_24_13 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_24_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_24_13]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 14 qs)` (`wkV2_25`): 7 leaves, 0 given. -/
theorem qwV2_25 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 14 qs).i) (Xc (((vd 2).cs id).getD 14 qs)))
    (hsub : ∀ B ∈ [snV2_25_0, snV2_25_1, (((vd 2).cs id).getD 17 qs), snV2_25_4], ∀ σr g d, Xc (((vd 2).cs id).getD 14 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 14 qs)) (((vd 2).cs id).getD 14 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 14 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_25_0, snV2_25_1, (((vd 2).cs id).getD 17 qs), snV2_25_4]) st :=
  hA.walk hp wkV2_25 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_25_0 qkV2_25_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okV2_25_1 pwV2_25_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_25_2 pwV2_25_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_25_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okV2_25_4 pwV2_25_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okV2_25_5 pwV2_25_5, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_25_S2 (by decide) hpc, trivial⟩

/-- The walk from `snV2_25_0` (`wkV2_25_0`): 1 leaves, 1 given. -/
theorem qwV2_25_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_25_0) snV2_25_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)] stops snV2_25_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 15 qs)]) st :=
  hA.walk hp wkV2_25_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_25_0]; rfl) _ h, trivial⟩

/-- The walk from `snV2_25_1` (`wkV2_25_1`): 1 leaves, 1 given. -/
theorem qwV2_25_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_25_1) snV2_25_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_25_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_25_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_25_1]; rfl) _ h, trivial⟩

/-- The walk from `snV2_25_4` (`wkV2_25_4`): 1 leaves, 1 given. -/
theorem qwV2_25_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_25_4) snV2_25_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)] stops snV2_25_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs)]) st :=
  hA.walk hp wkV2_25_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_25_4]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 15 qs)` (`wkV2_26`): 6 leaves, 3 given. -/
theorem qwV2_26 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 15 qs).i) (Xc (((vd 2).cs id).getD 15 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 17 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 15 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 15 qs)) (((vd 2).cs id).getD 15 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 15 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs), (((vd 2).cs id).getD 17 qs)] stops (((vd 2).cs id).getD 15 qs) [0, 3, 4] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 16 qs), (((vd 2).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV2_26 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_26]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okV2_26_1 pwV2_26_1, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_26_S1 (by decide) hpc, fun _ h => hman 3 (by decide) _ (by rw [wkV2_26]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkV2_26]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_26_S3 (by decide) hpc, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 16 qs)` (`wkV2_27`): 2 leaves, 0 given. -/
theorem qwV2_27 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 16 qs).i) (Xc (((vd 2).cs id).getD 16 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 17 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 16 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 16 qs)) (((vd 2).cs id).getD 16 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 17 qs)]) st :=
  hA.walk hp wkV2_27 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_27_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_27_S0 (by decide) hpc, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 17 qs)` (`wkV2_28`): 3 leaves, 3 given. -/
theorem qwV2_28 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 17 qs)) (((vd 2).cs id).getD 17 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 19 qs), (((vd 2).cs id).getD 18 qs)] stops (((vd 2).cs id).getD 17 qs) [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 19 qs), (((vd 2).cs id).getD 18 qs)]) st :=
  hA.walk hp wkV2_28 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_28]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkV2_28]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV2_28]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 18 qs)` (`wkV2_29`): 6 leaves, 4 given. -/
theorem qwV2_29 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 18 qs).i) (Xc (((vd 2).cs id).getD 18 qs)))
    (hsub : ∀ B ∈ [(((vd 2).cs id).getD 19 qs)], ∀ σr g d, Xc (((vd 2).cs id).getD 18 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 18 qs)) (((vd 2).cs id).getD 18 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 19 qs), (((vd 2).cs id).getD 18 qs)] stops (((vd 2).cs id).getD 18 qs) [1, 2, 4, 5] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 19 qs), (((vd 2).cs id).getD 18 qs)]) st :=
  hA.walk hp wkV2_29 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_29_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkV2_29]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkV2_29]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_29_3 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 4 (by decide) _ (by rw [wkV2_29]; rfl) _ h, fun _ h => hman 5 (by decide) _ (by rw [wkV2_29]; rfl) _ h, trivial⟩

/-- The walk from `(((vd 2).cs id).getD 19 qs)` (`wkV2_30`): 1 leaves, 0 given. -/
theorem qwV2_30 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 19 qs).i) (Xc (((vd 2).cs id).getD 19 qs)))
    (hsub : ∀ B ∈ [(tn 2)], ∀ σr g d, Xc (((vd 2).cs id).getD 19 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 19 qs)) (((vd 2).cs id).getD 19 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tn 2)]) st :=
  hA.walk hp wkV2_30 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okV2_30_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(((vd 2).cs id).getD 20 qs)` (`wkV2_31`): 6 leaves, 2 given. -/
theorem qwV2_31 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (((vd 2).cs id).getD 20 qs).i) (Xc (((vd 2).cs id).getD 20 qs)))
    (hsub : ∀ B ∈ [snV2_31_0, snV2_31_5], ∀ σr g d, Xc (((vd 2).cs id).getD 20 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (((vd 2).cs id).getD 20 qs)) (((vd 2).cs id).getD 20 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc (((vd 2).cs id).getD 20 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_31_0, (((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 5 qs), snV2_31_5] (stops ++ calls) (((vd 2).cs id).getD 20 qs) [3, 4] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snV2_31_0, (((vd 2).cs id).getD 6 qs), (((vd 2).cs id).getD 5 qs), snV2_31_5]) st :=
  hA.walk hp wkV2_31 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okV2_31_0 pwV2_31_0, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_31_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspV2_31_S2 (by decide) hpc, fun _ h => hman 3 (by decide) _ (by rw [wkV2_31]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkV2_31]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okV2_31_5 qkV2_31_5 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snV2_31_0` (`wkV2_31_0`): 1 leaves, 1 given. -/
theorem qwV2_31_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_31_0) snV2_31_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 4 qs)] stops snV2_31_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 4 qs)]) st :=
  hA.walk hp wkV2_31_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_31_0]; rfl) _ h, trivial⟩

/-- The walk from `snV2_31_5` (`wkV2_31_5`): 1 leaves, 1 given. -/
theorem qwV2_31_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snV2_31_5) snV2_31_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 3 qs)] stops snV2_31_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(((vd 2).cs id).getD 3 qs)]) st :=
  hA.walk hp wkV2_31_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkV2_31_5]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
