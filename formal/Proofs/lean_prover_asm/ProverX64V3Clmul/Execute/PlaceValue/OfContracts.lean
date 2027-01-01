module

public import ProverX64V3Clmul.Execute.PlaceValue.Spec
public import ProverX64V3Clmul.Execute.Holed
import ProverAsm.Runtime.Mono

/-!
# `isa::keccak::place_value` (x86-64) from the runtime's contracts and the linked image

`placeValue_holed`: `PlaceValueSpec` at every runtime that also owns some bytes of the hole, as `walk::<Mem>`'s proof takes it, from
`RuntimeContracts`, the placed code and the image's alignments.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)
open ProverAsm.Contract.Prove.EntryImage (Image LinkOk executeImage)

public section

variable [Host] {k : Nat} {rt : Runtime} {S0 Sw off : Nat} {tb cell : BitVec 64}

/-- **The program's own run, from the runtime's contracts** at its budget, also when the runtime owns bytes `H` of the hole. -/
theorem seq_holed (hc : RuntimeContracts rt S0 Sw tb cell off) (hb : rt.budget = S0) {H : BitVec 64 → Prop} (hH : ∀ p, H p → InHole p) :
    (seqCfg (rt.holed H)).Ok := by
  obtain ⟨⟨-, -, hcp, hmv, hms, -, hma, hca, hre, -, hfr, -⟩, -⟩ := hc
  subst hb
  exact seq_ok (fun _ h => (hma.up h).holed hH) (fun _ h => (hca.up h).holed hH) (fun _ h => (hre.up h).holed hH)
    (fun _ h => (hfr.up h).holed hH) (fun _ h => (hcp.up h).holed) (fun _ h => (hmv.up h).holed) fun _ h => (hms.up h).holed

/-- **`isa::keccak::place_value` meets its contract** in the linked image, with `192` bytes of stack above the runtime's budget, at every runtime that also
owns bytes of the hole. -/
theorem placeValue_holed {I : Image} (hI : executeImage.Sub I) (hl : LinkOk I) (hp : Placed code k)
    (hc : RuntimeContracts rt S0 Sw tb cell off) (hb : rt.budget = S0) {S : Nat} (hS : S0 + 192 ≤ S) :
    ∀ H, (∀ p, H p → InHole p) → SegWalk.PlaceValueSpec (rt.holed H) S := fun H hH => by
  have h : S - fsz + fsz = S := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) hS)
  have hle : (rt.holed H).budget ≤ S - fsz := by
    show rt.budget ≤ S - 192
    omega
  exact h ▸ placeValue_spec hI hl hp (seq_holed hc hb hH) hle

end

#guard_axioms placeValue_holed

end ProverX64V3Clmul.Execute.PlaceValue
