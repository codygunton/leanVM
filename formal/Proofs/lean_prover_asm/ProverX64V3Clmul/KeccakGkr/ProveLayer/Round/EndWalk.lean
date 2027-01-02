module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverAsm.Heavy

/-!
# An index of three words in the walks of a round (x86-64)

`tri`: the address of an element by its number.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- Three times a register, in bytes of words. -/
abbrev tri (x : Sym) : Sym := .bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
