import ProverEnd.Values.Stage
import LeanVM.Prover.ExecuteSound
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Heavy

/-!
# The witness of a run, as completeness speaks of it

`Inst x W s q`: the witness `W` of the input `x` is the specification's data at the sizes `s` and the honest stack `q` of `lean_vm`'s completeness. **`inst_of`**: each witness that a run has is one.
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

/-- **The witness `W` of `x` at the sizes `s` and the honest stack `q`.** -/
structure Inst (x : ProverAsm.Statement.Input) (W : Witness) (s : Sizes) (q : Column (leanIsaμ x.prog s)) : Prop where
  witness : ∃ t, x.execution = .ok t ∧ witness? x.prog x.input t = some W
  adm : s.Admissible x.prog
  rate : validRate x.rho
  honest : M3Honest (inst x.prog s) x.input q
  zero : ZeroPastBlocks x.prog s q
  cols : ColsOk x.prog s q W.cols
  layout : W.layout = verifierLayout x.prog s
  stack : W.stack = q.values.toArray
  announce : ∀ ρ, W.announce ρ = announce s ρ

/-- **Each witness of a run is the specification's data.** -/
theorem inst_of {x : ProverAsm.Statement.Input} {t : Execution x.prog} {W : Witness} (hρ : x.RateOk) (ht : x.execution = .ok t) (hW : witness? x.prog x.input t = some W) : ∃ s q, Inst x W s q := by
  obtain ⟨hv, hcap⟩ := (isSome_witness?_iff x.prog x.input t).1 (by rw [hW]; rfl)
  obtain ⟨W', hW', h⟩ := witness?_spec hv hcap
  obtain rfl : W' = W := Option.some.inj (hW'.symm.trans hW)
  obtain ⟨⟨-, hw, hs, hadm, -⟩, -⟩ := childFor_trace hv hcap hρ
  exact ⟨_, _, ⟨⟨t, ht, hW⟩, hadm, hρ, m3Honest_stackOf hw hs, zeroPastBlocks_stackOf _, h.cols, h.layout, h.stack, h.announce⟩⟩

#guard_axioms inst_of

end ProverEnd.Values
