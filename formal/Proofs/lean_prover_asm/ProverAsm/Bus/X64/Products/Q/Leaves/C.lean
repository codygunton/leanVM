module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.CallLeaves
public import ProverAsm.Bus.X64.Products.Q.Walks.C

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/C`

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

/-- The walk from `c0.a1C` (`wkC0`): 2 leaves, 1 given. -/
theorem qwC0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c0.a1C.i) (Xc c0.a1C))
    (hsub : ∀ B ∈ [c0.jnC], ∀ σr g d, Xc c0.a1C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.a1C) c0.a1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.jnC, c0.b1C] stops c0.a1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.jnC, c0.b1C]) st :=
  hA.walk hp wkC0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC0_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC0]; rfl) _ h, trivial⟩

/-- The walk from `c0.b1C` (`wkC1`): 2 leaves, `malloc`'s call by `q_mallocQ` (`hR`). -/
theorem qwC1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c0.b1C.i) (Xc c0.b1C))
    (hsub : ∀ B ∈ [c0.a1C], ∀ σr g d, Xc c0.b1C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.b1C) c0.b1C g st)
    (hR : ∀ st1, MallocRest k rt S σ0 m0 T scr a Xc c0.b1C c0.pmC (srcσ wkC1.S1 [(236, (.reg .r14)), (237, (.reg .r12)), (238, (.reg .rcx))]) [(.rax, 235)] []
      26 g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a1C, c0.pmC]) st :=
  hA.walk hp wkC1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC1_0 (by decide +kernel) (by decide +kernel) (by decide), fun st1 ⟨hm, _, hpc⟩ => q_mallocQ hpre hS (.tail _ (.head _)) (std_of mlC1_cut.1) (std_of mlC1_cut.2.1) mlC1_cut.2.2.1 mlC1_cut.2.2.2.1
      mlC1_cut.2.2.2.2.1 mlC1_cut.2.2.2.2.2.1 mlC1_cut.2.2.2.2.2.2.1 mlC1_cut.2.2.2.2.2.2.2 hA hm mlC1_leaf.1 hpc okCC1_1 mlC1_leaf.2.1 mlC1_leaf.2.2.1
      mlC1_leaf.2.2.2.1 mlC1_leaf.2.2.2.2 (hR st1), trivial⟩

/-- The walk from `c0.pmC` (`wkC2`): 2 leaves, 1 given. -/
theorem qwC2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.pmC) c0.pmC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.bkC] stops c0.pmC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.bkC]) st :=
  hA.walk hp wkC2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC2_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC2]; rfl) _ h, trivial⟩

/-- The walk from `c0.bkC` (`wkC3`): 1 leaves, 1 given. -/
theorem qwC3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.bkC) c0.bkC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a2C] stops c0.bkC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a2C]) st :=
  hA.walk hp wkC3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC3]; rfl) _ h, trivial⟩

/-- The walk from `c0.a2C` (`wkC4`): 2 leaves, 1 given. -/
theorem qwC4 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c0.a2C.i) (Xc c0.a2C))
    (hsub : ∀ B ∈ [c0.jnC], ∀ σr g d, Xc c0.a2C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.a2C) c0.a2C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.jnC, c0.b2C] stops c0.a2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.jnC, c0.b2C]) st :=
  hA.walk hp wkC4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC4_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC4]; rfl) _ h, trivial⟩

/-- The walk from `c0.b2C` (`wkC5`): 5 leaves, 1 given. -/
theorem qwC5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c0.b2C.i) (Xc c0.b2C))
    (hsub : ∀ B ∈ [c0.a2C, snC5_3, snC5_4], ∀ σr g d, Xc c0.b2C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.b2C) c0.b2C g st)
    (hlen : ∀ σr g d, Xc c0.b2C σr g d → (g 241).toNat < 2 ^ 57)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a2C, c0.stC, snC5_3, snC5_4] (stops ++ calls) c0.b2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a2C, c0.stC, snC5_3, snC5_4]) st :=
  hA.walk hp wkC5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC5_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC5]; rfl) _ h, fun _ ⟨_, hc, _⟩ => (q_leafCap hA hlen hc).elim, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okC5_3 qkC5_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okC5_4 qkC5_4 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snC5_3` (`wkC5_3`): 1 leaves, 1 given. -/
theorem qwC5_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snC5_3) snC5_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c0.grow c0.rb)] stops snC5_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c0.grow c0.rb)]) st :=
  hA.walk hp wkC5_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC5_3]; rfl) _ h, trivial⟩

/-- The walk from `snC5_4` (`wkC5_4`): 1 leaves, 1 given. -/
theorem qwC5_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snC5_4) snC5_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c0.grow c0.ra)] stops snC5_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c0.grow c0.ra)]) st :=
  hA.walk hp wkC5_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC5_4]; rfl) _ h, trivial⟩

/-- The walk from `(c0.grow c0.ra)` (`wkC6`): 1 leaves, 0 given. -/
theorem qwC6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (c0.grow c0.ra).i) (Xc (c0.grow c0.ra)))
    (hsub : ∀ B ∈ [(c0.grow c0.rb)], ∀ σr g d, Xc (c0.grow c0.ra) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (c0.grow c0.ra)) (c0.grow c0.ra) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c0.grow c0.rb)]) st :=
  hA.walk hp wkC6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC6_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(c0.grow c0.rb)` (`wkC7`): 2 leaves, 1 given. -/
theorem qwC7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (c0.grow c0.rb)) (c0.grow c0.rb) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.stC] stops (c0.grow c0.rb) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.stC]) st :=
  hA.walk hp wkC7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC7_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC7]; rfl) _ h, trivial⟩

/-- The walk from `c0.stC` (`wkC8`): 1 leaves, 1 given. -/
theorem qwC8 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.stC) c0.stC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a2C] stops c0.stC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c0.a2C]) st :=
  hA.walk hp wkC8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC8]; rfl) _ h, trivial⟩

/-- The walk from `c0.jnC` (`wkC9`): 1 leaves, 1 given. -/
theorem qwC9 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c0.jnC) c0.jnC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a1C] stops c0.jnC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a1C]) st :=
  hA.walk hp wkC9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC9]; rfl) _ h, trivial⟩

/-- The walk from `c1.a1C` (`wkC10`): 2 leaves, 1 given. -/
theorem qwC10 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c1.a1C.i) (Xc c1.a1C))
    (hsub : ∀ B ∈ [c1.jnC], ∀ σr g d, Xc c1.a1C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.a1C) c1.a1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.jnC, c1.b1C] stops c1.a1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.jnC, c1.b1C]) st :=
  hA.walk hp wkC10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC10_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC10]; rfl) _ h, trivial⟩

/-- The walk from `c1.b1C` (`wkC11`): 2 leaves, `malloc`'s call by `q_mallocQ` (`hR`). -/
theorem qwC11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c1.b1C.i) (Xc c1.b1C))
    (hsub : ∀ B ∈ [c1.a1C], ∀ σr g d, Xc c1.b1C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.b1C) c1.b1C g st)
    (hR : ∀ st1, MallocRest k rt S σ0 m0 T scr a Xc c1.b1C c1.pmC (srcσ wkC11.S1 [(236, (.reg .r15)), (237, (.reg .r12)), (238, (.reg .rcx))]) [(.rax, 235)] []
      26 g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a1C, c1.pmC]) st :=
  hA.walk hp wkC11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC11_0 (by decide +kernel) (by decide +kernel) (by decide), fun st1 ⟨hm, _, hpc⟩ => q_mallocQ hpre hS (.tail _ (.head _)) (std_of mlC11_cut.1) (std_of mlC11_cut.2.1) mlC11_cut.2.2.1 mlC11_cut.2.2.2.1
      mlC11_cut.2.2.2.2.1 mlC11_cut.2.2.2.2.2.1 mlC11_cut.2.2.2.2.2.2.1 mlC11_cut.2.2.2.2.2.2.2 hA hm mlC11_leaf.1 hpc okCC11_1 mlC11_leaf.2.1 mlC11_leaf.2.2.1
      mlC11_leaf.2.2.2.1 mlC11_leaf.2.2.2.2 (hR st1), trivial⟩

/-- The walk from `c1.pmC` (`wkC12`): 2 leaves, 1 given. -/
theorem qwC12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.pmC) c1.pmC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.bkC] stops c1.pmC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.bkC]) st :=
  hA.walk hp wkC12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC12_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC12]; rfl) _ h, trivial⟩

/-- The walk from `c1.bkC` (`wkC13`): 1 leaves, 1 given. -/
theorem qwC13 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.bkC) c1.bkC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a2C] stops c1.bkC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a2C]) st :=
  hA.walk hp wkC13 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC13]; rfl) _ h, trivial⟩

/-- The walk from `c1.a2C` (`wkC14`): 2 leaves, 1 given. -/
theorem qwC14 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c1.a2C.i) (Xc c1.a2C))
    (hsub : ∀ B ∈ [c1.jnC], ∀ σr g d, Xc c1.a2C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.a2C) c1.a2C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.jnC, c1.b2C] stops c1.a2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.jnC, c1.b2C]) st :=
  hA.walk hp wkC14 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC14_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC14]; rfl) _ h, trivial⟩

/-- The walk from `c1.b2C` (`wkC15`): 5 leaves, 1 given. -/
theorem qwC15 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c1.b2C.i) (Xc c1.b2C))
    (hsub : ∀ B ∈ [c1.a2C, snC15_3, snC15_4], ∀ σr g d, Xc c1.b2C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.b2C) c1.b2C g st)
    (hlen : ∀ σr g d, Xc c1.b2C σr g d → (g 241).toNat < 2 ^ 57)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a2C, c1.stC, snC15_3, snC15_4] (stops ++ calls) c1.b2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a2C, c1.stC, snC15_3, snC15_4]) st :=
  hA.walk hp wkC15 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC15_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC15]; rfl) _ h, fun _ ⟨_, hc, _⟩ => (q_leafCap hA hlen hc).elim, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okC15_3 qkC15_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okC15_4 qkC15_4 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snC15_3` (`wkC15_3`): 1 leaves, 1 given. -/
theorem qwC15_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snC15_3) snC15_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c1.grow c1.rb)] stops snC15_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c1.grow c1.rb)]) st :=
  hA.walk hp wkC15_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC15_3]; rfl) _ h, trivial⟩

/-- The walk from `snC15_4` (`wkC15_4`): 1 leaves, 1 given. -/
theorem qwC15_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snC15_4) snC15_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c1.grow c1.ra)] stops snC15_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c1.grow c1.ra)]) st :=
  hA.walk hp wkC15_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC15_4]; rfl) _ h, trivial⟩

/-- The walk from `(c1.grow c1.ra)` (`wkC16`): 1 leaves, 0 given. -/
theorem qwC16 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (c1.grow c1.ra).i) (Xc (c1.grow c1.ra)))
    (hsub : ∀ B ∈ [(c1.grow c1.rb)], ∀ σr g d, Xc (c1.grow c1.ra) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (c1.grow c1.ra)) (c1.grow c1.ra) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c1.grow c1.rb)]) st :=
  hA.walk hp wkC16 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC16_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(c1.grow c1.rb)` (`wkC17`): 2 leaves, 1 given. -/
theorem qwC17 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (c1.grow c1.rb)) (c1.grow c1.rb) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.stC] stops (c1.grow c1.rb) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.stC]) st :=
  hA.walk hp wkC17 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC17_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC17]; rfl) _ h, trivial⟩

/-- The walk from `c1.stC` (`wkC18`): 1 leaves, 1 given. -/
theorem qwC18 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.stC) c1.stC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a2C] stops c1.stC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c1.a2C]) st :=
  hA.walk hp wkC18 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC18]; rfl) _ h, trivial⟩

/-- The walk from `c1.jnC` (`wkC19`): 1 leaves, 1 given. -/
theorem qwC19 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c1.jnC) c1.jnC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a1C] stops c1.jnC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a1C]) st :=
  hA.walk hp wkC19 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC19]; rfl) _ h, trivial⟩

/-- The walk from `c2.a1C` (`wkC20`): 2 leaves, 1 given. -/
theorem qwC20 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c2.a1C.i) (Xc c2.a1C))
    (hsub : ∀ B ∈ [c2.jnC], ∀ σr g d, Xc c2.a1C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.a1C) c2.a1C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.jnC, c2.b1C] stops c2.a1C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.jnC, c2.b1C]) st :=
  hA.walk hp wkC20 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC20_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC20]; rfl) _ h, trivial⟩

/-- The walk from `c2.b1C` (`wkC21`): 2 leaves, `malloc`'s call by `q_mallocQ` (`hR`). -/
theorem qwC21 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c2.b1C.i) (Xc c2.b1C))
    (hsub : ∀ B ∈ [c2.a1C], ∀ σr g d, Xc c2.b1C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.b1C) c2.b1C g st)
    (hR : ∀ st1, MallocRest k rt S σ0 m0 T scr a Xc c2.b1C c2.pmC (srcσ wkC21.S1 [(236, (.reg .r15)), (237, (.reg .r12)), (238, (.reg .rcx))]) [(.rax, 235)] []
      26 g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a1C, c2.pmC]) st :=
  hA.walk hp wkC21 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC21_0 (by decide +kernel) (by decide +kernel) (by decide), fun st1 ⟨hm, _, hpc⟩ => q_mallocQ hpre hS (.tail _ (.head _)) (std_of mlC21_cut.1) (std_of mlC21_cut.2.1) mlC21_cut.2.2.1 mlC21_cut.2.2.2.1
      mlC21_cut.2.2.2.2.1 mlC21_cut.2.2.2.2.2.1 mlC21_cut.2.2.2.2.2.2.1 mlC21_cut.2.2.2.2.2.2.2 hA hm mlC21_leaf.1 hpc okCC21_1 mlC21_leaf.2.1 mlC21_leaf.2.2.1
      mlC21_leaf.2.2.2.1 mlC21_leaf.2.2.2.2 (hR st1), trivial⟩

/-- The walk from `c2.pmC` (`wkC22`): 2 leaves, 1 given. -/
theorem qwC22 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.pmC) c2.pmC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.bkC] stops c2.pmC [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.bkC]) st :=
  hA.walk hp wkC22 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC22_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC22]; rfl) _ h, trivial⟩

/-- The walk from `c2.bkC` (`wkC23`): 1 leaves, 1 given. -/
theorem qwC23 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.bkC) c2.bkC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a2C] stops c2.bkC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a2C]) st :=
  hA.walk hp wkC23 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC23]; rfl) _ h, trivial⟩

/-- The walk from `c2.a2C` (`wkC24`): 2 leaves, 1 given. -/
theorem qwC24 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c2.a2C.i) (Xc c2.a2C))
    (hsub : ∀ B ∈ [c2.jnC], ∀ σr g d, Xc c2.a2C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.a2C) c2.a2C g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.jnC, c2.b2C] stops c2.a2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.jnC, c2.b2C]) st :=
  hA.walk hp wkC24 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC24_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC24]; rfl) _ h, trivial⟩

/-- The walk from `c2.b2C` (`wkC25`): 5 leaves, 1 given. -/
theorem qwC25 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c2.b2C.i) (Xc c2.b2C))
    (hsub : ∀ B ∈ [c2.a2C, snC25_3, snC25_4], ∀ σr g d, Xc c2.b2C σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.b2C) c2.b2C g st)
    (hlen : ∀ σr g d, Xc c2.b2C σr g d → (g 241).toNat < 2 ^ 57)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a2C, c2.stC, snC25_3, snC25_4] (stops ++ calls) c2.b2C [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a2C, c2.stC, snC25_3, snC25_4]) st :=
  hA.walk hp wkC25 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC25_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkC25]; rfl) _ h, fun _ ⟨_, hc, _⟩ => (q_leafCap hA hlen hc).elim, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.head _))) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okC25_3 qkC25_3 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.tail _ (.tail _ (.head _)))) hX.stableQ (hsub _ (.tail _ (.tail _ (.head _)))) hA hm hpc okC25_4 qkC25_4 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snC25_3` (`wkC25_3`): 1 leaves, 1 given. -/
theorem qwC25_3 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snC25_3) snC25_3 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c2.grow c2.rb)] stops snC25_3 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c2.grow c2.rb)]) st :=
  hA.walk hp wkC25_3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC25_3]; rfl) _ h, trivial⟩

/-- The walk from `snC25_4` (`wkC25_4`): 1 leaves, 1 given. -/
theorem qwC25_4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snC25_4) snC25_4 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c2.grow c2.ra)] stops snC25_4 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c2.grow c2.ra)]) st :=
  hA.walk hp wkC25_4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC25_4]; rfl) _ h, trivial⟩

/-- The walk from `(c2.grow c2.ra)` (`wkC26`): 1 leaves, 0 given. -/
theorem qwC26 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (c2.grow c2.ra).i) (Xc (c2.grow c2.ra)))
    (hsub : ∀ B ∈ [(c2.grow c2.rb)], ∀ σr g d, Xc (c2.grow c2.ra) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (c2.grow c2.ra)) (c2.grow c2.ra) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(c2.grow c2.rb)]) st :=
  hA.walk hp wkC26 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okC26_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(c2.grow c2.rb)` (`wkC27`): 2 leaves, 1 given. -/
theorem qwC27 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (c2.grow c2.rb)) (c2.grow c2.rb) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.stC] stops (c2.grow c2.rb) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.stC]) st :=
  hA.walk hp wkC27 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC27_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC27]; rfl) _ h, trivial⟩

/-- The walk from `c2.stC` (`wkC28`): 1 leaves, 1 given. -/
theorem qwC28 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.stC) c2.stC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a2C] stops c2.stC [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [c2.a2C]) st :=
  hA.walk hp wkC28 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkC28]; rfl) _ h, trivial⟩

/-- The walk from `c2.jnC` (`wkC29`): 4 leaves, 1 given; `malloc`'s call (leaf 3) by `q_mallocQ` (`hR`). -/
theorem qwC29 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc c2.jnC.i) (Xc c2.jnC))
    (hsub : ∀ B ∈ [ch], ∀ σr g d, Xc c2.jnC σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc c2.jnC) c2.jnC g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [se, ch, rp] stops c2.jnC [1] g st)
    (hR : ∀ st1, MallocRest k rt S σ0 m0 T scr a Xc c2.jnC rp (srcσ wkC29.S2 [(686, (.reg .r8)), (687, (.lit (.var 239))), (688, (.lit (.var 241)))]) [(.rax, 247)] []
      26 g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [se, ch, rp]) st :=
  hA.walk hp wkC29 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspC29_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkC29]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.head _)) hA hm hpc okC29_2 (by decide +kernel) (by decide +kernel) (by decide), fun st1 ⟨hm, _, hpc⟩ => q_mallocQ hpre hS (.tail _ (.tail _ (.head _))) (std_of mlC29_cut.1) (std_of mlC29_cut.2.1) mlC29_cut.2.2.1 mlC29_cut.2.2.2.1
      mlC29_cut.2.2.2.2.1 mlC29_cut.2.2.2.2.2.1 mlC29_cut.2.2.2.2.2.2.1 mlC29_cut.2.2.2.2.2.2.2 hA hm mlC29_leaf.1 hpc okCC29_3 mlC29_leaf.2.1 mlC29_leaf.2.2.1
      mlC29_leaf.2.2.2.1 mlC29_leaf.2.2.2.2 (hR st1), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
