module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.EqTable
public import ProverAsm.Bus.X64.Products.Q.Walks.S

/-!
# `gkr::prove_products_with`: `Q`'s walks' leaves, `Q/Walks/S`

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

/-- The walk from `rp` (`wkS0`): 3 leaves, 1 given. -/
theorem qwS0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc rp.i) (Xc rp))
    (hsub : ∀ B ∈ [ch], ∀ σr g d, Xc rp σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc rp) rp g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [se, ch] stops rp [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [se, ch]) st :=
  hA.walk hp wkS0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS0_S0 (by decide) hpc, fun _ h => hman 1 (by decide) _ (by rw [wkS0]; rfl) _ h, fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.head _)) hA hm hpc okS0_2 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `se` (`wkS1`): 2 leaves, `eq_table`'s call (leaf 1) by `q_eqTableR`, the rest of its
hypotheses given (`hR`). -/
theorem qwS1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc se) se g st)
    (hR : ∀ st1, EqTabRest k rt S σ0 m0 T pl wp cell scr a Xc se et1 (srcσ wkS1.S1 [(262, (.reg .rdx))]) []
      [(8, 1472, 248), (8, 1480, 249), (8, 1488, 250)] 27 g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [et1]) st :=
  hA.walk hp wkS1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS1_S0 (by decide) hpc,
    fun st1 ⟨hm, _, hpc⟩ => q_eqTableR hpre hS (.head _) (std_of eqS1_std.1) (std_of eqS1_std.2) eqS1_born
      eqS1_phase.1 eqS1_phase.2 eqS1_task.1 eqS1_task.2.1 eqS1_task.2.2 eqS1_pool hA hm eqS1_regs.1 hpc okCS1_1
      eqS1_keys.1 eqS1_keys.2 eqS1_lim.1 eqS1_lim.2 eqS1_regs.2 eqS1_clim.1 eqS1_clim.2 (hR st1), trivial⟩

/-- The walk from `et1` (`wkS2`): 2 leaves, 0 given. -/
theorem qwS2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc et1.i) (Xc et1))
    (hsub : ∀ B ∈ [snS2_0, snS2_1], ∀ σr g d, Xc et1 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc et1) et1 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [snS2_0, snS2_1]) st :=
  hA.walk hp wkS2 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okS2_0 qkS2_0 (snapσ_qKc _ _ _) (by decide), fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.tail _ (.head _)) hX.stableQ (hsub _ (.tail _ (.head _))) hA hm hpc okS2_1 qkS2_1 (snapσ_qKc _ _ _) (by decide), trivial⟩

/-- The walk from `snS2_0` (`wkS2_0`): 1 leaf, `eq_table`'s call by `q_eqTableR`, the rest of its
hypotheses given (`hR`). -/
theorem qwS2_0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snS2_0) snS2_0 g st)
    (hR : ∀ st1, EqTabRest k rt S σ0 m0 T pl wp cell scr a Xc snS2_0 et2 (srcσ wkS2_0.S0 [(252, (.reg .r15))]) []
      [(8, 672, 263), (8, 680, 264), (8, 688, 265)] 26 g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [et2]) st :=
  hA.walk hp wkS2_0 (BL.retsOk_retOk (by decide +kernel)) ⟨fun st1 ⟨hm, _, hpc⟩ => q_eqTableR hpre hS (.head _)
      (std_of eqS2_std.1) (std_of eqS2_std.2) eqS2_born eqS2_phase.1 eqS2_phase.2 eqS2_task.1 eqS2_task.2.1
      eqS2_task.2.2 eqS2_pool hA hm eqS2_regs.1 hpc okCS2_0_0 eqS2_keys.1 eqS2_keys.2 eqS2_lim.1 eqS2_lim.2
      eqS2_regs.2 eqS2_clim.1 eqS2_clim.2 (hR st1), trivial⟩

/-- The walk from `snS2_1` (`wkS2_1`): 1 leaves, 1 given. -/
theorem qwS2_1 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc snS2_1) snS2_1 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [pa] stops snS2_1 [0] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [pa]) st :=
  hA.walk hp wkS2_1 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkS2_1]; rfl) _ h, trivial⟩

/-- The walk from `pa` (`wkS3`): 3 leaves, 1 given. -/
theorem qwS3 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc pa) pa g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [l8] stops pa [2] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [l8]) st :=
  hA.walk hp wkS3 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS3_S0 (by decide) hpc, fun _ ⟨hm, _, hpc⟩ => q_leafPanic hp hpre hS (by decide +kernel) hA hm rspS3_S1 (by decide) hpc, fun _ h => hman 2 (by decide) _ (by rw [wkS3]; rfl) _ h, trivial⟩

/-- The walk from `l8` (`wkS4`): 2 leaves, 2 given. -/
theorem qwS4 (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc l8) l8 g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [l8, et2] stops l8 [0, 1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [l8, et2]) st :=
  hA.walk hp wkS4 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ h => hman 0 (by decide) _ (by rw [wkS4]; rfl) _ h, fun _ h => hman 1 (by decide) _ (by rw [wkS4]; rfl) _ h, trivial⟩

/-- The walk from `et2` (`wkS5`): 1 leaves, 0 given. -/
theorem qwS5 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc et2.i) (Xc et2))
    (hsub : ∀ B ∈ [(tl 0)], ∀ σr g d, Xc et2 σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc et2) et2 g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(tl 0)]) st :=
  hA.walk hp wkS5 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okS5_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

/-- The walk from `(fin 5145)` (`wkS6`): 2 leaves, 1 given. -/
theorem qwS6 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (fin 5145).i) (Xc (fin 5145)))
    (hsub : ∀ B ∈ [(fin 5151)], ∀ σr g d, Xc (fin 5145) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (fin 5145)) (fin 5145) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(fin 5151)] stops (fin 5145) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(fin 5151)]) st :=
  hA.walk hp wkS6 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okS6_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkS6]; rfl) _ h, trivial⟩

/-- The walk from `(fin 5151)` (`wkS7`): 2 leaves, 1 given. -/
theorem qwS7 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (fin 5151).i) (Xc (fin 5151)))
    (hsub : ∀ B ∈ [(fin 5157)], ∀ σr g d, Xc (fin 5151) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (fin 5151)) (fin 5151) g st)
    (hman : QLeaves k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(fin 5157)] stops (fin 5151) [1] g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [(fin 5157)]) st :=
  hA.walk hp wkS7 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okS7_0 (by decide +kernel) (by decide +kernel) (by decide), fun _ h => hman 1 (by decide) _ (by rw [wkS7]; rfl) _ h, trivial⟩

/-- The walk from `(fin 5157)` (`wkS8`): 1 leaves, 0 given. -/
theorem qwS8 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0) (hS : 3200 ≤ S)
    (hX : StableW m0 S σ0 T pl wp cell scr a (qKc (fin 5157).i) (Xc (fin 5157)))
    (hsub : ∀ B ∈ [rl], ∀ σr g d, Xc (fin 5157) σr g d → Xc B σr g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc (fin 5157)) (fin 5157) g st) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held Xc [rl]) st :=
  hA.walk hp wkS8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun _ ⟨hm, _, hpc⟩ => q_leafEdge hpre hS (.head _) hX.stableQ (hsub _ (.head _)) hA hm hpc okS8_0 (by decide +kernel) (by decide +kernel) (by decide), trivial⟩

end

end ProverAsm.Bus.X64.Products.Q
