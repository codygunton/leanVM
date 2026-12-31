module

public import ProverX64V3Clmul.Shim.ProgramNew.Iv.StepA
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.StepC
public import ProverAsm.Heavy

/-!
# `Program::new`'s IV phase: `IvStep`

From `iv` to the first block's cut (`chunk`, `PChunk 0`) or a stop entry (an allocation failure):
the IV's input allocated (`iv_a1`, `a1_bk`), filled (`bk_mc`), hashed (`mc_kh`), freed (`kh_fr`);
`bytecode.blocks`' buffer allocated (`fr_a2`, `a2_chunk`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-- **The IV phase**, given its callees' contracts with `Sc` bytes of stack. -/
theorem iv_step [Host] {rt : Runtime} {S Sc : Nat} (hra : RustAllocSpec rt Sc)
    (hmc : MemcpySpec rt Sc) (hkh : KeccakHashSpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : Sc + fsz ≤ S) : IvStep rt S := by
  intro r hr g st hA
  have hp := hr.1
  have hS' : fsz ≤ S := by omega
  refine Eventually.bind (iv_a1 hp hra hS hr hA) fun st1 ⟨g1, h1⟩ => ?_
  refine Eventually.bind (a1_bk hp hS' hr h1) fun st2 h2 => ?_
  rcases h2 with hs | ⟨g2, h2⟩
  · exact .done _ (.inl hs)
  refine Eventually.bind (bk_mc hp hmc hS hr h2) fun st3 ⟨g3, h3⟩ => ?_
  refine Eventually.bind (mc_kh hp hkh hS hr h3) fun st4 ⟨g4, h4⟩ => ?_
  refine Eventually.bind (kh_fr hp hfree hS hr h4) fun st5 ⟨g5, h5⟩ => ?_
  refine Eventually.bind (fr_a2 hp hra hS hr h5) fun st6 ⟨g6, h6⟩ => ?_
  exact a2_chunk hp hS' hr h6

end

#guard_axioms iv_step

end ProverX64V3Clmul.Shim.ProgramNew.Iv
