module

public import ProverAsm.Whir.Open.Target.Walks
public meta import ProverAsm.Whir.Open.Target.Walks

/-!
# The ring claim is finished: the short walks between the calls and the loops (x86-64)

The start of the transposition, the start of the loop over the other claims, and the two exits after a refused allocation.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- A template that does not see the stack arguments, as its walk reads the table `t`, region `r`. -/
def noArgs (A : Cut2) (t : Label) (r : Nat) : Cut2 := { A with rs := (17, 18072) :: A.rs.tail, labels := A.labels ++ [(t, r)] }

/-- **1750**: the transposition starts. Region 2 is the reduction's table. -/
def t9 : Cut2 := noArgs (tmplG 1750 "memcpy" [] [] [(19, 16)] 0 [1, 2] [alignFactAt 2 0 16]) ".LCPI648_0" 2

/-- **2051**: the other claims are counted. 21: their number. -/
def t19 : Cut2 := { tmplG 2051 "memcpy" [] [fw 18064 (.var 20), fw 168 (.var 20)] with vregs := [(.mm0, [.var 21, .var 22])] }

/-- **2058**: the loop over the other claims starts. 20: their number, 21 the powers. -/
def t19' : Cut2 := { noArgs (tmplG 2058 "memcpy" [(.rcx, .var 20)] [fw 96 (.var 21), fw 64 (.lit 3)] [(19, 16)] 0 [1, 2] [alignFactAt 2 0 16]) ".LCPI648_0" 2 with vregs := [(.mm0, [.var 22, .var 23])] }

/-- **4468**: the block was refused. -/
def t30 : Cut2 := tmplG 4468 "malloc" [] [] [] 4473

/-- **3903**: the smaller block was refused. -/
def t31 : Cut2 := tmplG 3903 "realloc" [] [] [] 3908

sym_walk w9 := run code jt cuts t9.i t9.S
sym_walk w19 := run code jt (2058 :: cuts) t19.i t19.S
sym_walk w19' := run code jt cuts t19'.i t19'.S
sym_walk w30 := run code jt cuts t30.i t30.S
sym_walk w31 := run code jt cuts t31.i t31.S

end

end ProverAsm.Whir.Open.Target
