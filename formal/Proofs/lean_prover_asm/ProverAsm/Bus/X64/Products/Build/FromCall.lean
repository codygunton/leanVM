module

public import ProverAsm.Bus.X64.Products.Build.Proof
import ProverAsm.Bus.X64.Products.Build.Prod
import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Confined
import ProverAsm.Bus.X64.ProductsInto.Spec
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The trees' levels, from the call of `prove_products_with`

`build_call`: `Parts.build` from the placed code, the library's contracts and the call's precondition.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {k S S0 Sw : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {off : Nat}

/-- **A tree's levels** (`Parts.build`), for a layer of at least one level. -/
theorem build_call (hB : BusCalls rt S0 Sw tb cell off) (hp : Placed productsCode k) (hS : busStack S0 ≤ S + 2464) (hb : rt.budget = S0) (ho : sc.off = off) (h0 : 0 < g.D) (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) :
    ∀ t < 3, Part k 310 (Frame.Build rt S σ T pool wp tb cell sc g m0 t) fun st ↦
      if t = 2 then At k 1207 (Root rt S σ T pool wp tb cell sc g m0) st else At k 310 (Frame.Build rt S σ T pool wp tb cell sc g m0 (t + 1)) st := by
  subst ho
  unfold busStack at hS
  obtain ⟨⟨-, hcell, hcpy, -, -, -, hmal, -, -, -, hfree, -, -, -, -⟩, hdr, -⟩ := hB.contracts
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨_, hpi⟩ := at_ 0 (b := 29) (F := ProverX64V3Clmul.Bus.GkrProductsInto.code) rfl rfl
  obtain ⟨_, hpk⟩ := at_ 0 (b := 81) (F := ProverX64V3Clmul.Bus.ProductsIntoClosure0.code) rfl rfl
  obtain ⟨_, hnl⟩ := at_ 0 (b := 79) (F := ProverX64V3Clmul.Bus.NextLevelClosure0Closure0.code) rfl rfl
  have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hC.pre.2.2.2.2.2.2.2.2.1.1
  have hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live := fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  have hw := hB.worker
  have cpy := hcpy.up (S' := S0 + 128) (by omega)
  have X : Cx rt S (S0 + 4096) σ T pool wp tb cell sc g m0 k :=
    ⟨home_of hC (by omega), hC, hp, hmal.up (by omega), hfree.up (by omega), by omega, h0, ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩⟩
  have D : Dx rt S (S0 + 16472) cell sc.off :=
    ⟨hdr _ (by omega) (by omega), NextLevelTramp.nextLevel_runIn hnl hpi hpk (by omega : rt.budget + 3704 ≤ S0 + 4096) (by omega) (by omega),
      NextLevelTramp.nextLevelJob_spec hnl hpi hpk cpy (by omega : S0 + 128 + 3704 ≤ S0 + 4096) (by omega) (by omega) (by omega) _ _, by unfold drainFrame; omega, by unfold drainFrame; omega⟩
  exact build_rows X D (ProductsInto.products_into_ret hpi hpk cpy (by omega) (by omega)) (last_row X) (root_row X) hop

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.build_call
