module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.Sc0a
public import ProverAsm.Bus.X64.Products.Q.Walks.Sc0b
public import ProverAsm.Bus.X64.Products.Q.Walks.Sc0c

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/Sc0a` to `Q/Walks/Sc0c`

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

/-- The walk from `(sc 0 3283)` (`wkSc0_0`): 4 leaves, 2 given. -/
theorem qwSc0_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sc 0 3283)) (sc 0 3283) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sc 0 4890)] stops (sc 0 3283) [2, 3] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sc 0 4890)]) st :=
  hA.walk hp wkSc0_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_0_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_0]; rfl) _ h, fun _ h => hman 3 (by decide) _ (by rw [wkSc0_0]; rfl) _ h, trivial⟩

/-- The walk from `(sc 0 4890)` (`wkSc0_1`): 3 leaves, 2 given. -/
theorem qwSc0_1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sc 0 4890)) (sc 0 4890) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [] stops (sc 0 4890) [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc []) st :=
  hA.walk hp wkSc0_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_1_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_1]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_1]; rfl) _ h, trivial⟩

/-- The walk from `(sp 0)` (`wkSc0_2`): 4 leaves, 1 given. -/
theorem qwSc0_2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (sp 0).i) (Xc (sp 0)))
    (hsub : ∀ B ∈ [snSc0_2_0, snSc0_2_3], ∀ σr g d, Xc (sp 0) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sp 0)) (sp 0) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_2_0, (sd 0).zC, snSc0_2_3] (stops ++ calls) (sp 0) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_2_0, (sd 0).zC, snSc0_2_3]) st :=
  hA.walk hp wkSc0_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_2_0 qkSc0_2_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_2_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_2]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okSc0_2_3 qkSc0_2_3 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snSc0_2_0` (`wkSc0_2_0`): 1 leaves, 1 given. -/
theorem qwSc0_2_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_2_0) snSc0_2_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sp' 0)] stops snSc0_2_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sp' 0)]) st :=
  hA.walk hp wkSc0_2_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_2_0]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_2_3` (`wkSc0_2_3`): 1 leaves, 1 given. -/
theorem qwSc0_2_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_2_3) snSc0_2_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(spm 0)] stops snSc0_2_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(spm 0)]) st :=
  hA.walk hp wkSc0_2_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_2_3]; rfl) _ h, trivial⟩

/-- The walk from `(sp' 0)` (`wkSc0_3`): 3 leaves, 2 given. -/
theorem qwSc0_3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sp' 0)) (sp' 0) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).zC, (spm 0)] stops (sp' 0) [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).zC, (spm 0)]) st :=
  hA.walk hp wkSc0_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_3_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_3]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_3]; rfl) _ h, trivial⟩

/-- The walk from `(ss 0)` (`wkSc0_4`): 2 leaves, 0 given. -/
theorem qwSc0_4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (ss 0).i) (Xc (ss 0)))
    (hsub : ∀ B ∈ [(ta 0), (sl 0 3438)], ∀ σr g d, Xc (ss 0) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (ss 0)) (ss 0) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(ta 0), (sl 0 3438)]) st :=
  hA.walk hp wkSc0_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_4_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okSc0_4_1 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(sl 0 3438)` (`wkSc0_5`): 1 leaves, 1 given. -/
theorem qwSc0_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sl 0 3438)) (sl 0 3438) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sl 0 3444)] stops (sl 0 3438) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sl 0 3444)]) st :=
  hA.walk hp wkSc0_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_5]; rfl) _ h, trivial⟩

/-- The walk from `(sl 0 3444)` (`wkSc0_6`): 2 leaves, 0 given. -/
theorem qwSc0_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (sl 0 3444).i) (Xc (sl 0 3444)))
    (hsub : ∀ B ∈ [(sl 0 3438), (ta 0)], ∀ σr g d, Xc (sl 0 3444) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sl 0 3444)) (sl 0 3444) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sl 0 3438), (ta 0)]) st :=
  hA.walk hp wkSc0_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_6_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okSc0_6_1 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(spm 0)` (`wkSc0_7`): 3 leaves, 1 given. -/
theorem qwSc0_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (spm 0)) (spm 0) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).zC] stops (spm 0) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).zC]) st :=
  hA.walk hp wkSc0_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_7_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_7_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_7]; rfl) _ h, trivial⟩

/-- The walk from `(sd 0).zC` (`wkSc0_8`): 3 leaves, 2 given. -/
theorem qwSc0_8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (sd 0).zC.i) (Xc (sd 0).zC))
    (hsub : ∀ B ∈ [(sd 0).zjC], ∀ σr g d, Xc (sd 0).zC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sd 0).zC) (sd 0).zC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).zjC, (sd 0).z4C, (sd 0).z1C] stops (sd 0).zC [1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).zjC, (sd 0).z4C, (sd 0).z1C]) st :=
  hA.walk hp wkSc0_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_8_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkSc0_8]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_8]; rfl) _ h, trivial⟩

/-- The walk from `(sd 0).z4C` (`wkSc0_9`): 3 leaves, 3 given. -/
theorem qwSc0_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sd 0).z4C) (sd 0).z4C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).z4C, (sd 0).zjC, (sd 0).z1C] stops (sd 0).z4C [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).z4C, (sd 0).zjC, (sd 0).z1C]) st :=
  hA.walk hp wkSc0_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_9]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_9]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_9]; rfl) _ h, trivial⟩

/-- The walk from `(sd 0).z1C` (`wkSc0_10`): 2 leaves, 2 given. -/
theorem qwSc0_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sd 0).z1C) (sd 0).z1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).z1C, (sd 0).zjC] stops (sd 0).z1C [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(sd 0).z1C, (sd 0).zjC]) st :=
  hA.walk hp wkSc0_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_10]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_10]; rfl) _ h, trivial⟩

/-- The walk from `(sd 0).zjC` (`wkSc0_11`): 2 leaves, 1 given. -/
theorem qwSc0_11 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (sd 0).zjC) (sd 0).zjC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 1 qs), ((sdCs 0).getD 0 qs)] stops (sd 0).zjC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 1 qs), ((sdCs 0).getD 0 qs)]) st :=
  hA.walk hp wkSc0_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_11]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 0 qs)` (`wkSc0_12`): 6 leaves, 1 given. -/
theorem qwSc0_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 0 qs).i) (Xc ((sdCs 0).getD 0 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 17 qs), snSc0_12_1, snSc0_12_3, snSc0_12_4], ∀ σr g d, Xc ((sdCs 0).getD 0 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 0 qs)) ((sdCs 0).getD 0 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs), snSc0_12_1, snSc0_12_3, snSc0_12_4, ((sdCs 0).getD 20 qs)] (stops ++ calls) ((sdCs 0).getD 0 qs) [5] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs), snSc0_12_1, snSc0_12_3, snSc0_12_4, ((sdCs 0).getD 20 qs)]) st :=
  hA.walk hp wkSc0_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_12_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okSc0_12_1 qkSc0_12_1 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_12_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okSc0_12_3 qkSc0_12_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hA hm hpc okSc0_12_4 qkSc0_12_4 (snapσ_qKc _ _ _) (by decide), fun _ h => hman 5 (by decide) _ (by rw [wkSc0_12]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_12_1` (`wkSc0_12_1`): 1 leaves, 1 given. -/
theorem qwSc0_12_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_12_1) snSc0_12_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs)] stops snSc0_12_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs)]) st :=
  hA.walk hp wkSc0_12_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_12_1]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_12_3` (`wkSc0_12_3`): 1 leaves, 1 given. -/
theorem qwSc0_12_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_12_3) snSc0_12_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs)] stops snSc0_12_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs)]) st :=
  hA.walk hp wkSc0_12_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_12_3]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_12_4` (`wkSc0_12_4`): 1 leaves, 1 given. -/
theorem qwSc0_12_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_12_4) snSc0_12_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 2 qs)] stops snSc0_12_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 2 qs)]) st :=
  hA.walk hp wkSc0_12_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_12_4]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 1 qs)` (`wkSc0_13`): 1 leaves, 0 given. -/
theorem qwSc0_13 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 1 qs).i) (Xc ((sdCs 0).getD 1 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 0 qs)], ∀ σr g d, Xc ((sdCs 0).getD 1 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 1 qs)) ((sdCs 0).getD 1 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 0 qs)]) st :=
  hA.walk hp wkSc0_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_13_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `((sdCs 0).getD 2 qs)` (`wkSc0_14`): 1 leaves, 1 given. -/
theorem qwSc0_14 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 2 qs)) ((sdCs 0).getD 2 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 20 qs)] stops ((sdCs 0).getD 2 qs) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 20 qs)]) st :=
  hA.walk hp wkSc0_14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_14]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 3 qs)` (`wkSc0_15`): 5 leaves, 1 given. -/
theorem qwSc0_15 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 3 qs).i) (Xc ((sdCs 0).getD 3 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 5 qs)], ∀ σr g d, Xc ((sdCs 0).getD 3 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 3 qs)) ((sdCs 0).getD 3 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 3 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 6 qs), ((sdCs 0).getD 5 qs), ((sdCs 0).getD 4 qs)] stops ((sdCs 0).getD 3 qs) [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 6 qs), ((sdCs 0).getD 5 qs), ((sdCs 0).getD 4 qs)]) st :=
  hA.walk hp wkSc0_15 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_15_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_15_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_15]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_15_3 pwSc0_15_3, fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, trivial⟩

/-- The walk from `((sdCs 0).getD 4 qs)` (`wkSc0_16`): 4 leaves, 1 given. -/
theorem qwSc0_16 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 4 qs).i) (Xc ((sdCs 0).getD 4 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 5 qs)], ∀ σr g d, Xc ((sdCs 0).getD 4 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 4 qs)) ((sdCs 0).getD 4 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 4 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 6 qs), ((sdCs 0).getD 5 qs)] stops ((sdCs 0).getD 4 qs) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 6 qs), ((sdCs 0).getD 5 qs)]) st :=
  hA.walk hp wkSc0_16 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_16_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_16]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_16_2 pwSc0_16_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_16_S3 (by decide) hpc, trivial⟩

/-- The walk from `((sdCs 0).getD 5 qs)` (`wkSc0_17`): 1 leaves, 1 given. -/
theorem qwSc0_17 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 5 qs)) ((sdCs 0).getD 5 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 8 qs)] stops ((sdCs 0).getD 5 qs) [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 8 qs)]) st :=
  hA.walk hp wkSc0_17 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_17]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 6 qs)` (`wkSc0_18`): 7 leaves, 5 given. -/
theorem qwSc0_18 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 6 qs).i) (Xc ((sdCs 0).getD 6 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 5 qs)], ∀ σr g d, Xc ((sdCs 0).getD 6 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 6 qs)) ((sdCs 0).getD 6 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 5 qs), ((sdCs 0).getD 6 qs), ((sdCs 0).getD 7 qs)] stops ((sdCs 0).getD 6 qs) [1, 3, 4, 5, 6] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 5 qs), ((sdCs 0).getD 6 qs), ((sdCs 0).getD 7 qs)]) st :=
  hA.walk hp wkSc0_18 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_18_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkSc0_18]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_18_2 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 3 (by decide) _ (by rw [wkSc0_18]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkSc0_18]; rfl) _ h, fun _ h => hman 5 (by decide) _ (by rw [wkSc0_18]; rfl) _ h, fun _ h => hman 6 (by decide) _ (by rw [wkSc0_18]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 7 qs)` (`wkSc0_19`): 2 leaves, 1 given. -/
theorem qwSc0_19 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 7 qs).i) (Xc ((sdCs 0).getD 7 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 5 qs)], ∀ σr g d, Xc ((sdCs 0).getD 7 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 7 qs)) ((sdCs 0).getD 7 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 5 qs), ((sdCs 0).getD 6 qs)] stops ((sdCs 0).getD 7 qs) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 5 qs), ((sdCs 0).getD 6 qs)]) st :=
  hA.walk hp wkSc0_19 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_19_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkSc0_19]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 8 qs)` (`wkSc0_20`): 1 leaves, 0 given. -/
theorem qwSc0_20 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 8 qs).i) (Xc ((sdCs 0).getD 8 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 9 qs)], ∀ σr g d, Xc ((sdCs 0).getD 8 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 8 qs)) ((sdCs 0).getD 8 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 9 qs)]) st :=
  hA.walk hp wkSc0_20 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_20_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `((sdCs 0).getD 9 qs)` (`wkSc0_21`): 13 leaves, 0 given. -/
theorem qwSc0_21 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 9 qs).i) (Xc ((sdCs 0).getD 9 qs)))
    (hsub : ∀ B ∈ [snSc0_21_0, snSc0_21_2, snSc0_21_3, ((sdCs 0).getD 17 qs), snSc0_21_6, snSc0_21_7, snSc0_21_10, ((sdCs 0).getD 10 qs), ((sdCs 0).getD 9 qs)], ∀ σr g d, Xc ((sdCs 0).getD 9 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 9 qs)) ((sdCs 0).getD 9 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 9 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_21_0, snSc0_21_2, snSc0_21_3, ((sdCs 0).getD 17 qs), snSc0_21_6, snSc0_21_7, snSc0_21_10, ((sdCs 0).getD 10 qs), ((sdCs 0).getD 9 qs)]) st :=
  hA.walk hp wkSc0_21 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_21_0 pwSc0_21_0, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_21_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okSc0_21_2 pwSc0_21_2, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_21_3 pwSc0_21_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_21_4 pwSc0_21_4, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_21_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okSc0_21_6 pwSc0_21_6, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okSc0_21_7 pwSc0_21_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_21_8 pwSc0_21_8, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_21_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okSc0_21_10 pwSc0_21_10, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpool hA hm hpc okSc0_21_11 pwSc0_21_11, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hA hm hpc okSc0_21_12 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `snSc0_21_0` (`wkSc0_21_0`): 1 leaves, 1 given. -/
theorem qwSc0_21_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_21_0) snSc0_21_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 12 qs)] stops snSc0_21_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 12 qs)]) st :=
  hA.walk hp wkSc0_21_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_21_0]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_21_2` (`wkSc0_21_2`): 1 leaves, 1 given. -/
theorem qwSc0_21_2 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_21_2) snSc0_21_2 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)] stops snSc0_21_2 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)]) st :=
  hA.walk hp wkSc0_21_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_21_2]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_21_3` (`wkSc0_21_3`): 1 leaves, 1 given. -/
theorem qwSc0_21_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_21_3) snSc0_21_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_21_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_21_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_21_3]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_21_6` (`wkSc0_21_6`): 1 leaves, 1 given. -/
theorem qwSc0_21_6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_21_6) snSc0_21_6 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_21_6 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_21_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_21_6]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_21_7` (`wkSc0_21_7`): 1 leaves, 1 given. -/
theorem qwSc0_21_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_21_7) snSc0_21_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_21_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_21_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_21_7]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_21_10` (`wkSc0_21_10`): 1 leaves, 1 given. -/
theorem qwSc0_21_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_21_10) snSc0_21_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 11 qs)] stops snSc0_21_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 11 qs)]) st :=
  hA.walk hp wkSc0_21_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_21_10]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 10 qs)` (`wkSc0_22`): 12 leaves, 0 given. -/
theorem qwSc0_22 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 10 qs).i) (Xc ((sdCs 0).getD 10 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 10 qs), snSc0_22_1, snSc0_22_3, snSc0_22_4, ((sdCs 0).getD 17 qs), snSc0_22_7, snSc0_22_8, snSc0_22_11], ∀ σr g d, Xc ((sdCs 0).getD 10 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 10 qs)) ((sdCs 0).getD 10 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 10 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 10 qs), snSc0_22_1, snSc0_22_3, snSc0_22_4, ((sdCs 0).getD 17 qs), snSc0_22_7, snSc0_22_8, snSc0_22_11]) st :=
  hA.walk hp wkSc0_22 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_22_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okSc0_22_1 pwSc0_22_1, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_22_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_22_3 pwSc0_22_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_22_4 pwSc0_22_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okSc0_22_5 pwSc0_22_5, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_22_S5 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okSc0_22_7 pwSc0_22_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okSc0_22_8 pwSc0_22_8, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okSc0_22_9 pwSc0_22_9, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_22_S5 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hA hm hpc okSc0_22_11 qkSc0_22_11 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snSc0_22_1` (`wkSc0_22_1`): 1 leaves, 1 given. -/
theorem qwSc0_22_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_22_1) snSc0_22_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 12 qs)] stops snSc0_22_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 12 qs)]) st :=
  hA.walk hp wkSc0_22_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_22_1]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_22_3` (`wkSc0_22_3`): 1 leaves, 1 given. -/
theorem qwSc0_22_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_22_3) snSc0_22_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)] stops snSc0_22_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)]) st :=
  hA.walk hp wkSc0_22_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_22_3]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_22_4` (`wkSc0_22_4`): 1 leaves, 1 given. -/
theorem qwSc0_22_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_22_4) snSc0_22_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_22_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_22_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_22_4]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_22_7` (`wkSc0_22_7`): 1 leaves, 1 given. -/
theorem qwSc0_22_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_22_7) snSc0_22_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_22_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_22_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_22_7]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_22_8` (`wkSc0_22_8`): 1 leaves, 1 given. -/
theorem qwSc0_22_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_22_8) snSc0_22_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_22_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_22_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_22_8]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_22_11` (`wkSc0_22_11`): 1 leaves, 1 given. -/
theorem qwSc0_22_11 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_22_11) snSc0_22_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 11 qs)] stops snSc0_22_11 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 11 qs)]) st :=
  hA.walk hp wkSc0_22_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_22_11]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 11 qs)` (`wkSc0_23`): 11 leaves, 0 given. -/
theorem qwSc0_23 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 11 qs).i) (Xc ((sdCs 0).getD 11 qs)))
    (hsub : ∀ B ∈ [snSc0_23_1, snSc0_23_2, snSc0_23_3, ((sdCs 0).getD 17 qs), snSc0_23_6, snSc0_23_7, snSc0_23_10], ∀ σr g d, Xc ((sdCs 0).getD 11 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 11 qs)) ((sdCs 0).getD 11 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 11 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_23_1, snSc0_23_2, snSc0_23_3, ((sdCs 0).getD 17 qs), snSc0_23_6, snSc0_23_7, snSc0_23_10]) st :=
  hA.walk hp wkSc0_23 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_23_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_23_1 pwSc0_23_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okSc0_23_2 pwSc0_23_2, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_23_3 pwSc0_23_3, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_23_4 pwSc0_23_4, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_23_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okSc0_23_6 pwSc0_23_6, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okSc0_23_7 pwSc0_23_7, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_23_8 pwSc0_23_8, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_23_S4 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX.stableQ (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hA hm hpc okSc0_23_10 qkSc0_23_10 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snSc0_23_1` (`wkSc0_23_1`): 1 leaves, 1 given. -/
theorem qwSc0_23_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_23_1) snSc0_23_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)] stops snSc0_23_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)]) st :=
  hA.walk hp wkSc0_23_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_23_1]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_23_2` (`wkSc0_23_2`): 1 leaves, 1 given. -/
theorem qwSc0_23_2 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_23_2) snSc0_23_2 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)] stops snSc0_23_2 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)]) st :=
  hA.walk hp wkSc0_23_2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_23_2]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_23_3` (`wkSc0_23_3`): 1 leaves, 1 given. -/
theorem qwSc0_23_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_23_3) snSc0_23_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_23_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_23_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_23_3]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_23_6` (`wkSc0_23_6`): 1 leaves, 1 given. -/
theorem qwSc0_23_6 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_23_6) snSc0_23_6 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_23_6 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_23_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_23_6]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_23_7` (`wkSc0_23_7`): 1 leaves, 1 given. -/
theorem qwSc0_23_7 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_23_7) snSc0_23_7 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_23_7 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_23_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_23_7]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_23_10` (`wkSc0_23_10`): 1 leaves, 1 given. -/
theorem qwSc0_23_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_23_10) snSc0_23_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 12 qs)] stops snSc0_23_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 12 qs)]) st :=
  hA.walk hp wkSc0_23_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_23_10]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 12 qs)` (`wkSc0_24`): 18 leaves, 0 given. -/
theorem qwSc0_24 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 12 qs).i) (Xc ((sdCs 0).getD 12 qs)))
    (hsub : ∀ B ∈ [snSc0_24_0, snSc0_24_1, ((sdCs 0).getD 17 qs), snSc0_24_4, snSc0_24_5, snSc0_24_8, snSc0_24_9, snSc0_24_10, snSc0_24_13, snSc0_24_14], ∀ σr g d, Xc ((sdCs 0).getD 12 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 12 qs)) ((sdCs 0).getD 12 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 12 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_24_0, snSc0_24_1, ((sdCs 0).getD 17 qs), snSc0_24_4, snSc0_24_5, snSc0_24_8, snSc0_24_9, snSc0_24_10, snSc0_24_13, snSc0_24_14]) st :=
  hA.walk hp wkSc0_24 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_24_0 pwSc0_24_0, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okSc0_24_1 pwSc0_24_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_24_2 pwSc0_24_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_24_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_24_4 pwSc0_24_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okSc0_24_5 pwSc0_24_5, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_24_6 pwSc0_24_6, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_24_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hpool hA hm hpc okSc0_24_8 pwSc0_24_8, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpool hA hm hpc okSc0_24_9 pwSc0_24_9, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpool hA hm hpc okSc0_24_10 pwSc0_24_10, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_24_11 pwSc0_24_11, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_24_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hpool hA hm hpc okSc0_24_13 pwSc0_24_13, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) hpool hA hm hpc okSc0_24_14 pwSc0_24_14, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_24_15 pwSc0_24_15, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_24_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_24_S5 (by decide) hpc, trivial⟩

/-- The walk from `snSc0_24_0` (`wkSc0_24_0`): 1 leaves, 1 given. -/
theorem qwSc0_24_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_0) snSc0_24_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)] stops snSc0_24_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)]) st :=
  hA.walk hp wkSc0_24_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_0]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_1` (`wkSc0_24_1`): 1 leaves, 1 given. -/
theorem qwSc0_24_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_1) snSc0_24_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_24_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_24_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_1]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_4` (`wkSc0_24_4`): 1 leaves, 1 given. -/
theorem qwSc0_24_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_4) snSc0_24_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_24_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_24_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_4]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_5` (`wkSc0_24_5`): 1 leaves, 1 given. -/
theorem qwSc0_24_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_5) snSc0_24_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_24_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_24_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_5]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_8` (`wkSc0_24_8`): 1 leaves, 1 given. -/
theorem qwSc0_24_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_8) snSc0_24_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)] stops snSc0_24_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 13 qs)]) st :=
  hA.walk hp wkSc0_24_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_8]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_9` (`wkSc0_24_9`): 1 leaves, 1 given. -/
theorem qwSc0_24_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_9) snSc0_24_9 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)] stops snSc0_24_9 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)]) st :=
  hA.walk hp wkSc0_24_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_9]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_10` (`wkSc0_24_10`): 1 leaves, 1 given. -/
theorem qwSc0_24_10 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_10) snSc0_24_10 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_24_10 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_24_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_10]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_13` (`wkSc0_24_13`): 1 leaves, 1 given. -/
theorem qwSc0_24_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_13) snSc0_24_13 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_24_13 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_24_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_13]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_24_14` (`wkSc0_24_14`): 1 leaves, 1 given. -/
theorem qwSc0_24_14 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_24_14) snSc0_24_14 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_24_14 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_24_14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_24_14]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 13 qs)` (`wkSc0_25`): 16 leaves, 5 given. -/
theorem qwSc0_25 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 13 qs).i) (Xc ((sdCs 0).getD 13 qs)))
    (hsub : ∀ B ∈ [snSc0_25_0, snSc0_25_1, ((sdCs 0).getD 17 qs), snSc0_25_4, snSc0_25_5], ∀ σr g d, Xc ((sdCs 0).getD 13 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 13 qs)) ((sdCs 0).getD 13 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 13 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_25_0, snSc0_25_1, ((sdCs 0).getD 17 qs), snSc0_25_4, snSc0_25_5, snSc0_25_8, snSc0_25_9, snSc0_25_12, snSc0_25_13] (stops ++ calls) ((sdCs 0).getD 13 qs) [8, 9, 10, 13, 14] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_25_0, snSc0_25_1, ((sdCs 0).getD 17 qs), snSc0_25_4, snSc0_25_5, snSc0_25_8, snSc0_25_9, snSc0_25_12, snSc0_25_13]) st :=
  hA.walk hp wkSc0_25 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_25_0 pwSc0_25_0, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okSc0_25_1 pwSc0_25_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_25_2 pwSc0_25_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_25_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_25_4 pwSc0_25_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hpool hA hm hpc okSc0_25_5 pwSc0_25_5, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_25_6 pwSc0_25_6, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_25_S2 (by decide) hpc, fun _ h => hman 8 (by decide) _ (by rw [wkSc0_25]; rfl) _ h, fun _ h => hman 9 (by decide) _ (by rw [wkSc0_25]; rfl) _ h, fun _ h => hman 10 (by decide) _ (by rw [wkSc0_25]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_25_S6 (by decide) hpc, fun _ ⟨_, hc, _⟩ => (q_leafDead (by decide +kernel) hA hc (by decide +kernel)).elim, fun _ h => hman 13 (by decide) _ (by rw [wkSc0_25]; rfl) _ h, fun _ h => hman 14 (by decide) _ (by rw [wkSc0_25]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_25_S6 (by decide) hpc, trivial⟩

/-- The walk from `snSc0_25_0` (`wkSc0_25_0`): 1 leaves, 1 given. -/
theorem qwSc0_25_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_0) snSc0_25_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)] stops snSc0_25_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)]) st :=
  hA.walk hp wkSc0_25_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_0]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_1` (`wkSc0_25_1`): 1 leaves, 1 given. -/
theorem qwSc0_25_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_1) snSc0_25_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_25_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_25_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_1]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_4` (`wkSc0_25_4`): 1 leaves, 1 given. -/
theorem qwSc0_25_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_4) snSc0_25_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_25_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_25_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_4]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_5` (`wkSc0_25_5`): 1 leaves, 1 given. -/
theorem qwSc0_25_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_5) snSc0_25_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_25_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_25_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_5]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_8` (`wkSc0_25_8`): 1 leaves, 1 given. -/
theorem qwSc0_25_8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_8) snSc0_25_8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)] stops snSc0_25_8 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 14 qs)]) st :=
  hA.walk hp wkSc0_25_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_8]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_9` (`wkSc0_25_9`): 1 leaves, 1 given. -/
theorem qwSc0_25_9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_9) snSc0_25_9 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_25_9 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_25_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_9]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_12` (`wkSc0_25_12`): 1 leaves, 1 given. -/
theorem qwSc0_25_12 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_12) snSc0_25_12 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_25_12 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_25_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_12]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_25_13` (`wkSc0_25_13`): 1 leaves, 1 given. -/
theorem qwSc0_25_13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_25_13) snSc0_25_13 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_25_13 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_25_13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_25_13]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 14 qs)` (`wkSc0_26`): 7 leaves, 0 given. -/
theorem qwSc0_26 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 14 qs).i) (Xc ((sdCs 0).getD 14 qs)))
    (hsub : ∀ B ∈ [snSc0_26_0, snSc0_26_1, ((sdCs 0).getD 17 qs), snSc0_26_4], ∀ σr g d, Xc ((sdCs 0).getD 14 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 14 qs)) ((sdCs 0).getD 14 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 14 qs) σr g d → g 229 = pl) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_26_0, snSc0_26_1, ((sdCs 0).getD 17 qs), snSc0_26_4]) st :=
  hA.walk hp wkSc0_26 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_26_0 qkSc0_26_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.tail _ (.head _))) hpool hA hm hpc okSc0_26_1 pwSc0_26_1, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_26_2 pwSc0_26_2, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_26_S2 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.tail _ (.head _)))) hX (hsub _ (.tail _ (.tail _ (.tail _ (.head _))))) hpool hA hm hpc okSc0_26_4 pwSc0_26_4, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.tail _ (.head _))) hX (hsub _ (.tail _ (.tail _ (.head _)))) hpool hA hm hpc okSc0_26_5 pwSc0_26_5, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_26_S2 (by decide) hpc, trivial⟩

/-- The walk from `snSc0_26_0` (`wkSc0_26_0`): 1 leaves, 1 given. -/
theorem qwSc0_26_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_26_0) snSc0_26_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)] stops snSc0_26_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 15 qs)]) st :=
  hA.walk hp wkSc0_26_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_26_0]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_26_1` (`wkSc0_26_1`): 1 leaves, 1 given. -/
theorem qwSc0_26_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_26_1) snSc0_26_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_26_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_26_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_26_1]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_26_4` (`wkSc0_26_4`): 1 leaves, 1 given. -/
theorem qwSc0_26_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_26_4) snSc0_26_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)] stops snSc0_26_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs)]) st :=
  hA.walk hp wkSc0_26_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_26_4]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 15 qs)` (`wkSc0_27`): 6 leaves, 3 given. -/
theorem qwSc0_27 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 15 qs).i) (Xc ((sdCs 0).getD 15 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 17 qs)], ∀ σr g d, Xc ((sdCs 0).getD 15 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 15 qs)) ((sdCs 0).getD 15 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 15 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs), ((sdCs 0).getD 17 qs)] stops ((sdCs 0).getD 15 qs) [0, 3, 4] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 16 qs), ((sdCs 0).getD 17 qs)]) st :=
  hA.walk hp wkSc0_27 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_27]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.tail _ (.head _)) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_27_1 pwSc0_27_1, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_27_S1 (by decide) hpc, fun _ h => hman 3 (by decide) _ (by rw [wkSc0_27]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkSc0_27]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_27_S3 (by decide) hpc, trivial⟩

/-- The walk from `((sdCs 0).getD 16 qs)` (`wkSc0_28`): 2 leaves, 0 given. -/
theorem qwSc0_28 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 16 qs).i) (Xc ((sdCs 0).getD 16 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 17 qs)], ∀ σr g d, Xc ((sdCs 0).getD 16 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 16 qs)) ((sdCs 0).getD 16 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 17 qs)]) st :=
  hA.walk hp wkSc0_28 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_28_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_28_S0 (by decide) hpc, trivial⟩

/-- The walk from `((sdCs 0).getD 17 qs)` (`wkSc0_29`): 3 leaves, 3 given. -/
theorem qwSc0_29 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 17 qs)) ((sdCs 0).getD 17 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 19 qs), ((sdCs 0).getD 18 qs)] stops ((sdCs 0).getD 17 qs) [0, 1, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 19 qs), ((sdCs 0).getD 18 qs)]) st :=
  hA.walk hp wkSc0_29 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_29]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkSc0_29]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_29]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 18 qs)` (`wkSc0_30`): 6 leaves, 4 given. -/
theorem qwSc0_30 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 18 qs).i) (Xc ((sdCs 0).getD 18 qs)))
    (hsub : ∀ B ∈ [((sdCs 0).getD 19 qs)], ∀ σr g d, Xc ((sdCs 0).getD 18 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 18 qs)) ((sdCs 0).getD 18 qs) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 19 qs), ((sdCs 0).getD 18 qs)] stops ((sdCs 0).getD 18 qs) [1, 2, 4, 5] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 19 qs), ((sdCs 0).getD 18 qs)]) st :=
  hA.walk hp wkSc0_30 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_30_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkSc0_30]; rfl) _ h, fun _ h => hman 2 (by decide) _ (by rw [wkSc0_30]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_30_3 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 4 (by decide) _ (by rw [wkSc0_30]; rfl) _ h, fun _ h => hman 5 (by decide) _ (by rw [wkSc0_30]; rfl) _ h, trivial⟩

/-- The walk from `((sdCs 0).getD 19 qs)` (`wkSc0_31`): 1 leaves, 0 given. -/
theorem qwSc0_31 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 19 qs).i) (Xc ((sdCs 0).getD 19 qs)))
    (hsub : ∀ B ∈ [(ta 0)], ∀ σr g d, Xc ((sdCs 0).getD 19 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 19 qs)) ((sdCs 0).getD 19 qs) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(ta 0)]) st :=
  hA.walk hp wkSc0_31 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okSc0_31_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `((sdCs 0).getD 20 qs)` (`wkSc0_32`): 6 leaves, 2 given. -/
theorem qwSc0_32 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc ((sdCs 0).getD 20 qs).i) (Xc ((sdCs 0).getD 20 qs)))
    (hsub : ∀ B ∈ [snSc0_32_0, snSc0_32_5], ∀ σr g d, Xc ((sdCs 0).getD 20 qs) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc ((sdCs 0).getD 20 qs)) ((sdCs 0).getD 20 qs) g st)
    (hpw : Apart pl poolBytes wp (workerBytes * T)) (hpool : ∀ σr g d, Xc ((sdCs 0).getD 20 qs) σr g d → g 229 = pl)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_32_0, ((sdCs 0).getD 6 qs), ((sdCs 0).getD 5 qs), snSc0_32_5] (stops ++ calls) ((sdCs 0).getD 20 qs) [3, 4] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snSc0_32_0, ((sdCs 0).getD 6 qs), ((sdCs 0).getD 5 qs), snSc0_32_5]) st :=
  hA.walk hp wkSc0_32 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPool hpre hS hpw (.head _) hX (hsub _ (.head _)) hpool hA hm hpc okSc0_32_0 pwSc0_32_0, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_32_S1 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspSc0_32_S2 (by decide) hpc, fun _ h => hman 3 (by decide) _ (by rw [wkSc0_32]; rfl) _ h, fun _ h => hman 4 (by decide) _ (by rw [wkSc0_32]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okSc0_32_5 qkSc0_32_5 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snSc0_32_0` (`wkSc0_32_0`): 1 leaves, 1 given. -/
theorem qwSc0_32_0 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_32_0) snSc0_32_0 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 4 qs)] stops snSc0_32_0 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 4 qs)]) st :=
  hA.walk hp wkSc0_32_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_32_0]; rfl) _ h, trivial⟩

/-- The walk from `snSc0_32_5` (`wkSc0_32_5`): 1 leaves, 1 given. -/
theorem qwSc0_32_5 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snSc0_32_5) snSc0_32_5 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 3 qs)] stops snSc0_32_5 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [((sdCs 0).getD 3 qs)]) st :=
  hA.walk hp wkSc0_32_5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkSc0_32_5]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
