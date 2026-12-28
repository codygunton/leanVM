module

public import ProverAsm.Model.Shim.Main
import ProverAsm.Heavy

/-!
# The hints of a valid input are ones the code computes as the model does

`start_hints`: the program that `start` returns on a valid input's words has hints of the compiled shapes (`Hint.Shaped`), so `hintWF` holds of each.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Statement

@[expose] public section

/-- A hint of a compiled shape is one the code computes as the model does. -/
theorem hintWF_ofExec {h : Exec.Hint} (hs : ProverAsm.Statement.Hint.Shaped h) : hintWF (RHint.ofExec h) := by
  cases h with
  | log2Ceil bits dst nbits floor =>
    have : nbits ≤ 64 := hs
    show nbits ≤ 128
    omega
  | bitDecomposeExp value bits nbits =>
    have : nbits ≤ 64 := hs
    show nbits < 81
    omega
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    have : nbits ≤ 64 ∧ digitBits ≤ 64 := hs
    show nbits < 81 ∧ digitBits ≤ 64
    omega
  | windowsExp value dest pos start width count => exact ⟨hs.1, Nat.lt_succ_of_le hs.2⟩
  | bitDecompose => exact hs
  | fieldLimbs => exact hs
  | _ => trivial

/-- **`start`'s program on a valid input's words has only such hints.** -/
theorem start_hints {x : Input} {A : Areas} (hv : ValidInput x) (he : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8) (hA : AreaOk pA A.armSizes.length 8)
    (hNB : AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1) (hNL : AreaOk pNL A.names.length 8)
    (hS : AreaOk pS A.streams.length 8) (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8) :
    ∃ p : Program, OkOr (start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A)) p ∧
      ∀ e ∈ p.decoded.hints, ∀ h ∈ e.2, hintWF h := by
  obtain ⟨hs, ops, hperm, -, hmap, -, -, hok⟩ := decode_okOr gInj hv he hmf hI hH hA hNB hNL hS hE hV
  have hlen : ops.length = 2 ^ x.prog.logSize := by simpa using congrArg List.length hmap
  refine ⟨⟨⟨ops, hs.map fun e ↦ (e.1, e.2.map RHint.ofExec), x.adv.mainFrame, x.adv.streams, (x.input.word0, x.input.word1)⟩,
    stackBytecode (ops.map fun op ↦ (encode op).getD [])⟩, ?_, fun e he h hh ↦ ?_⟩
  · unfold start
    exact hok.bind ((programNew_okOr hlen hv.1).bind (OkOr.pure _))
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
    exact hintWF_ofExec ((hv.2.2.1 e' (List.mem_filter.mp (hperm.mem_iff.mp he')).1).2 h' hh')

end

end ProverAsm.Model.Shim

#guard_axioms ProverAsm.Model.Shim.start_hints
