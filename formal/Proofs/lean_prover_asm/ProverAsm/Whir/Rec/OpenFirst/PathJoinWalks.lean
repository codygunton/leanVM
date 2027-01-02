module

public import ProverAsm.Whir.Rec.OpenFirst.PathSites
public import ProverAsm.Whir.Rec.OpenFirst.PathWalks
public meta import ProverAsm.Whir.Rec.OpenFirst.PathWalks
public meta import ProverAsm.Whir.Rec.Kit.Stage
public import ProverX64V3Clmul.Whir.JoinBytes.Contract
import ProverAsm.Heavy

/-!
# The openings of level 0: the walk to the call that joins the tokens (x86-64)
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open

set_option Elab.async false

@[expose] public section

/-- The list has all tokens. -/
def p4284 : Cut2 := tB 4284 [] [(.rbp, .var 18), (.r15, .var 19), (.rbx, .var 20)] [1168, 1176, 1184] [] [] (ret := 4299)
sym_walk q4284 := run recCode [] [] p4284.i p4284.S

end

public section

theorem callee_join : ProverX64V3Clmul.Std.SpecFromIterNestedFromIter.entryLabel ∈ recCallees := callee_of_site 4298 (by decide +kernel) (by decide +kernel)

end

end ProverAsm.Whir.Rec.OpenFirst
