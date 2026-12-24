module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.P2b

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/P2b`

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

theorem lfP2_6_0 : leafAt rkP2_6 0 = wkP2_6.S0 := by
  rw [rkP2_6, wkP2_6]; rfl
theorem lfP2_7_0 : leafAt rkP2_7 0 = wkP2_7.S0 := by
  rw [rkP2_7, wkP2_7]; rfl
theorem lfP2_8_0 : leafAt rkP2_8 0 = wkP2_8.S0 := by
  rw [rkP2_8, wkP2_8]; rfl
theorem lfP2_9_0 : leafAt rkP2_9 0 = wkP2_9.S0 := by
  rw [rkP2_9, wkP2_9]; rfl
theorem lfP2_10_0 : leafAt rkP2_10 0 = wkP2_10.S0 := by
  rw [rkP2_10, wkP2_10]; rfl
theorem lfP2_11_0 : leafAt rkP2_11 0 = wkP2_11.S0 := by
  rw [rkP2_11, wkP2_11]; rfl

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- The walk from `gcP2_5` (`wkP2_6`): 1 leaves, 0 given. -/
theorem qwP2_6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP2_5.i) (Xc gcP2_5))
    (hsub : ∀ B ∈ [gcP2_6], ∀ σr g d, Xc gcP2_5 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_5) gcP2_5 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP2_6]) st :=
  hA.walk hp wkP2_6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP2_6_0 ▸ hm) hpc okP2_6_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP2_6` (`wkP2_7`): 1 leaves, 0 given. -/
theorem qwP2_7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP2_6.i) (Xc gcP2_6))
    (hsub : ∀ B ∈ [gcP2_7], ∀ σr g d, Xc gcP2_6 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_6) gcP2_6 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP2_7]) st :=
  hA.walk hp wkP2_7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP2_7_0 ▸ hm) hpc okP2_7_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP2_7` (`wkP2_8`): 1 leaves, 0 given. -/
theorem qwP2_8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP2_7.i) (Xc gcP2_7))
    (hsub : ∀ B ∈ [gcP2_8], ∀ σr g d, Xc gcP2_7 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_7) gcP2_7 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP2_8]) st :=
  hA.walk hp wkP2_8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP2_8_0 ▸ hm) hpc okP2_8_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP2_8` (`wkP2_9`): 1 leaves, 0 given. -/
theorem qwP2_9 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP2_8.i) (Xc gcP2_8))
    (hsub : ∀ B ∈ [gcP2_9], ∀ σr g d, Xc gcP2_8 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_8) gcP2_8 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP2_9]) st :=
  hA.walk hp wkP2_9 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP2_9_0 ▸ hm) hpc okP2_9_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP2_9` (`wkP2_10`): 1 leaves, 0 given. -/
theorem qwP2_10 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP2_9.i) (Xc gcP2_9))
    (hsub : ∀ B ∈ [gcP2_10], ∀ σr g d, Xc gcP2_9 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_9) gcP2_9 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP2_10]) st :=
  hA.walk hp wkP2_10 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP2_10_0 ▸ hm) hpc okP2_10_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP2_10` (`wkP2_11`): 1 leaves, 0 given. -/
theorem qwP2_11 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc gcP2_10.i) (Xc gcP2_10))
    (hsub : ∀ B ∈ [gcP2_11], ∀ σr g d, Xc gcP2_10 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_10) gcP2_10 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [gcP2_11]) st :=
  hA.walk hp wkP2_11 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA (lfP2_11_0 ▸ hm) hpc okP2_11_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `gcP2_11` (`wkP2_12`): 3 leaves, 2 given. -/
theorem qwP2_12 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc gcP2_11) gcP2_11 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tp 2), (th 2)] stops gcP2_11 [0, 2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tp 2), (th 2)]) st :=
  hA.walk hp wkP2_12 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkP2_12]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspP2_12_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkP2_12]; rfl) _ h, trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
