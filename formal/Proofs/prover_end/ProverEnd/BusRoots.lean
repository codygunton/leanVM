module

public import ProverAsm.Bus.X64.Balance.Trees.Model
import LeanVM.Prover.Assemble
import LeanVM.Protocol.LeanIsa.Complete

/-!
# The push and the pull tree of the bus have one root

`honestRoots`: the premise `HonestRoots` of `lean_prover_asm`'s `prove_balance`, by which the assertion of `prove_products_with` holds. The bus of an execution balances (`prod_push_eq_pull`, of `lean_vm`'s honest stack), and the arrays that the prover fills are the leaves of that stack (`toList_pushLeaves`, `toList_pullLeaves`).
-/

namespace ProverEnd

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.Trees

public section

/-- **The push and the pull tree of an honest run have one root.** -/
theorem honestRoots : HonestRoots := by
  rintro _ _ ⟨prog, input, t, W, hW, rfl, rfl⟩ w beta hw
  obtain ⟨hv, hcap⟩ := (isSome_witness?_iff prog input t).mp (by rw [hW]; rfl)
  obtain ⟨W', hW', S⟩ := witness?_spec hv hcap
  obtain rfl : W' = W := Option.some.inj (hW'.symm.trans hW)
  obtain ⟨⟨-, hsat, hs, -, -⟩, -⟩ := childFor_trace hv hcap (ρ := 1) ⟨le_rfl, by decide⟩
  have hq := m3Honest_stackOf hsat hs
  have hcols := S.cols
  rw [S.layout]
  generalize traceSizes prog input t = s at hcols hs hq ⊢
  generalize traceWitness prog input t = x at hcols hs hq ⊢
  generalize stackOf prog s x = q at hcols hq ⊢
  have hcols : ColsOk prog s q W'.cols := hcols
  have hD : ProverAsm.Model.Bus.Stages.busDepth (verifierLayout prog s) = busDepth prog s := busLayout_depth_verifier prog s
  have h0 := toList_pushLeaves hcols w beta
  have h1 := toList_pullLeaves hcols w beta
  rw [← hD] at h0 h1
  have r0 := root_eq_prod (length_pushLeaves prog s q w beta) (fun k hk ↦ by rw [getD_treeLayers _ _ k hk, h0])
  have r1 := root_eq_prod (length_pullLeaves prog s q w beta) (fun k hk ↦ by rw [getD_treeLayers _ _ k hk, h1])
  rw [← hD] at r0 r1
  exact r1.trans ((prod_push_eq_pull prog s q hq.1.1 w hw beta).symm.trans r0.symm)

end

end ProverEnd
