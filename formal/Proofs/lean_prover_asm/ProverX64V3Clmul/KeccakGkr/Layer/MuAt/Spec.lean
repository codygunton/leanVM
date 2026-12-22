module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Tail
public import ProverAsm.Heavy

/-!
# `mu_at` on x86-64

**`muAt_spec`**: rustc's `protocol::mu_at`, placed in the program with `powers` placed, meets its
contract (`MuAtPre`, `MuAtPost`) or stops, given `malloc`'s, `memcpy`'s and `free`'s contracts
(`MuAtCorrect`). The run: `to_mid` (the pushes, `powers`), `to_copy` (the sums), `to_tail`
(`memcpy`), `to_end` (`free` by a tail call, the return).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

public section

/-- **`mu_at` meets its contract.** -/
theorem muAt_spec : MuAtCorrect := by
  intro _ k hp kp hpp hdk rt S hmal hcpy hfree σ s m0 P
  exact to_mid hp hpp hdk hmal P (fun _ h ↦ .inr h) fun st buf σc A ↦
    to_copy hp hdk P A fun st' A' ↦ to_tail hp hdk hcpy P A' fun st'' A'' ↦ to_end hp hdk hfree P A''

end

#guard_axioms muAt_spec

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
