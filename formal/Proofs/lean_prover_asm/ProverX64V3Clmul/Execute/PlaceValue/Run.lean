module

public import ProverX64V3Clmul.Execute.PlaceValue.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
import ProverAsm.Heavy

/-!
# `isa::keccak::place_value` on a claim's run (x86-64)

`placeValue_E`: `PlaceValueE` on any run `E` (`RunCfg.Ok`), with `.LCPI195_0` aligned to 32 bytes: `run` at the call that the contract describes.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)

public section

/-- **`isa::keccak::place_value` meets `PlaceValueE`** on any run `E`, with `192` bytes of stack above the runtime's budget. `vmovdqa`
reads `.LCPI195_0`, so its address must be a multiple of 32 (`hal`; the linked image gives it, `pool_align`). -/
theorem placeValue_E [Host] {k : Nat} (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) {E : RunCfg} (hE : E.Ok) (hp : Placed code k) {S : Nat}
    (hS : E.rt.budget + 192 ≤ S) : SegWalk.Keccak.PlaceValueE E E.rt S := by
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + fsz := ⟨S - 192, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) hS)).symm⟩
  intro σ prior lanes cc m0 ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hin⟩
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact (run hp (c := ⟨E, S, σ, prior, lanes, cc, m0⟩) hE (Nat.le_of_add_le_add_right (b := 192) hS)
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hal, hin.stk, hin.out, hin.reads,
      fun σ' d hi ha hb q hq => (hE.live σ' d hi ha q ⟨_, hb _ hin.prior, hq⟩).1, hin.thaw⟩).monoR fun _ h ↦ h.imp_right And.left

end

#guard_axioms placeValue_E

end ProverX64V3Clmul.Execute.PlaceValue
