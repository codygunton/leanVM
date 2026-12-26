module

public import ProverAsm.Runtime.Holed
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Execute.Links.Call
public import ProverX64V3Clmul.Hash.Contracts
import ProverAsm.Heavy

/-!
# The links' `reserve_rehash` as `link` calls it, from the runtime's contracts

`linksRehashKept_at`: `LinksRehashKept` is `Hash.linksRehash` at any budget with 184 bytes above the
runtime's; `linksRehashKept_holed`: at the runtimes that also own bytes of the hole.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {k kc : Nat} {rt : Runtime} {S0 T : Nat}

/-- **The links' `reserve_rehash`**: 184 bytes of stack above `S0`. -/
theorem linksRehashKept_at (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt S0) (hms : MemsetSpec S0)
    (hfree : FreeSpec rt S0) (hmv : MemmoveSpec S0) (hS : S0 + 184 ≤ T) : LinksRehashKept rt T := by
  intro σ ctrl t mp
  have h := ProverX64V3Clmul.Hash.linksRehash hp hc (S := T - 112) hmal hms (by omega)
    (hfree.up (by omega)) (hmv.up (by omega)) σ ctrl t mp
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- The same at the runtimes that also own bytes of the hole. -/
theorem linksRehashKept_holed (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt S0) (hms : MemsetSpec S0)
    (hfree : FreeSpec rt S0) (hmv : MemmoveSpec S0) (hS : S0 + 184 ≤ T) :
    ∀ H, (∀ p, H p → InHole p) → LinksRehashKept (rt.holed H) T :=
  fun _ hH ↦ linksRehashKept_at hp hc (hmal.holed hH) hms (hfree.holed hH) hmv hS

end

#guard_axioms linksRehashKept_at
#guard_axioms linksRehashKept_holed

end ProverX64V3Clmul.Execute.Links
