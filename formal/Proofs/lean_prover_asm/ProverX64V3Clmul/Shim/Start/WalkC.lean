module

public import ProverX64V3Clmul.Shim.Start.EntryWalk
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Shim.Start.Copy12
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s phase C: the instructions' walks

The walks of phase C (`Shim/Start/EntryCuts.lean`'s cuts `c56`, `vR`, `l59`, `dR`): `vec_with::<Op>`,
the `Vec<Op>`'s copy, the loop over the instruction records calling `decode_op`.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wC56 := run code jt cutsC c56.i c56.S
sym_walk wVR := run code jt cutsC vR.i vR.S
sym_walk wL59 := run code jt cutsC l59.i (l59.S.withKnownBytes 0 (slot 152) 8 (.var 34))
sym_walk wDR := run code jt cutsC dR.i (dR.S.withKnownBytes 0 (slot 152) 8 (.var 34))

/-- The `Vec<Op>`'s pointer and length copied to `152(%rsp)` by the 12-byte copy
(`Shim/Start/Copy12.lean`), on `vR`'s leaves to `c63` and `l59`. -/
theorem cpVR1 : copyAt wVR.S1 (slot 152) 121 122 = true := by decide +kernel
theorem cpVR2 : copyAt wVR.S2 (slot 152) 121 122 = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.Start
