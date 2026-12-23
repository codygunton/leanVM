module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts

/-!
# W5: `Program::new`'s collect, sort and push (`CollStep`)

`coll_step`: the collect (`CollectStep`), the sort (`SortStep`) and the push (`PushStep`) give
`CollStep`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **W5's step**, from its three parts. -/
theorem coll_step_of (h1 : CollectStep rt S) (h2 : SortStep rt S) (h3 : PushStep rt S) :
    CollStep rt S := by
  intro r hr cj g st hA
  refine Eventually.bind (h1 r hr cj g st hA) fun st1 hs1 => ?_
  rcases hs1 with hs | ⟨g1, hB⟩
  · exact .done _ (.inl hs)
  refine Eventually.bind (h2 r hr cj g1 st1 hB) fun st2 hs2 => ?_
  rcases hs2 with hs | ⟨g2, hC⟩
  · exact .done _ (.inl hs)
  exact Eventually.mono (h3 r hr cj g2 st2 hC) fun _ h => .inr h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
