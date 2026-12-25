module

public import ProverX64V3Clmul.Execute.Links.MemStates
import ProverAsm.Heavy

/-!
# `Mem::link` (x86-64): the walks around the pushes

The entry's, the second half's first move's, the panic's, the exit's and each half's walks have the
leaves `Links.MemStates` expects, decided in the kernel by running them.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

public section

set_option Elab.async false

theorem mhalfA_walks : MHalfWalks MemLink.code (jumpTable MemLink.code) mhalfA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem mhalfB_walks : MHalfWalks MemLink.code (jumpTable MemLink.code) mhalfB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ment_walk : chk (run MemLink.code (jumpTable MemLink.code) memCuts2 0 (entS 768))
    mentE = true := by decide +kernel

theorem mmov_walk : chk (run MemLink.code (jumpTable MemLink.code) memCuts2 122
    (bodyS 768 [] [])) mmovE = true := by decide +kernel

theorem mfail_walk : chk (run MemLink.code (jumpTable MemLink.code) memCuts2 304
    (bodyS 768 [] [])) mfailE = true := by decide +kernel

theorem mexit_walk : chk (run MemLink.code (jumpTable MemLink.code) memCuts2 230
    (exitS 768)) exitE = true := by decide +kernel

#guard_axioms mhalfA_walks

end

end ProverX64V3Clmul.Execute.Links
