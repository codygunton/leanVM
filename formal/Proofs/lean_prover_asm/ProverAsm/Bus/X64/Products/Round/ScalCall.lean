module

public import ProverAsm.Bus.X64.Products.FromCall
import ProverAsm.Bus.X64.Products.Round.Scal
import ProverAsm.Bus.X64.Fams.Spec
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.X64.RustRealloc
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The fold below 1024 rows, from the call of `prove_products_with`

`scalar_call`: `FoldParts.scalar` from the placed code, the library's contracts and the call's precondition.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame

public section

variable [Host] {rt : Runtime} {k S S0 Sw : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {off : Nat}

/-- **A turn of the fold below 1024 rows** (`FoldParts.scalar`). -/
theorem scalar_call (hB : BusCalls rt S0 Sw tb cell off) (hp : Placed productsCode k) (hS : busStack S0 ≤ S + 2464) (ho : sc.off = off) (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (j r u : Nat) (hu : u < 3) :
    Part k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r u)
      fun st ↦ if u = 2 then At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) st else At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st := by
  subst ho
  unfold busStack at hS
  have H := home_of hC (by omega)
  have Rt := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hps, -, -⟩, ⟨hT, -⟩, -⟩ := hC.pre
  have hlive := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps
  have hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live := fun b hb ↦ hlive b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, hre, hpm, hfree, -⟩ := hB.contracts.1
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨_, hfm⟩ := at_ 0 (b := 22) (F := ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0.code) rfl rfl
  obtain ⟨_, hra⟩ := at_ 4 (b := 42) (F := ProverX64V3Clmul.Isa.RustcRustAlloc.code) rfl rfl
  obtain ⟨_, hrr⟩ := at_ 4 (b := 45) (F := ProverX64V3Clmul.Isa.RustcRustRealloc.code) rfl rfl
  have mal := hmal.up (S' := S0 + 3840) (by omega)
  have rea := hre.up (S' := S0 + 3840) (by omega)
  exact scalar H hop hp Rt hT (ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hra mal hpm (by omega)) mal rea (ProverAsm.Runtime.X64.RustRealloc.rust_realloc_spec hrr rea hpm hcpy hfree (by omega)) (hfree.up (by omega))
    (ProverAsm.Bus.X64.Fams.fams_spec hfm hcpy (Nat.le_refl _)) (by omega) u hu

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.scalar_call
