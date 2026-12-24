module

public import ProverX64V3Clmul.Shim.Start.WalkC
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s phases D and E: the `pc`s' check and the hint map's walks

The walks of `Shim/Start/EntryCuts.lean`'s cuts `c63`, `d73`, `e65`, `kR`, `rR`, each from the
cut's state with the instructions' `Vec`'s pointer and length bytes known (`OpsPL`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

/-- A cut's state with the `Vec<Op>`'s pointer and length known. -/
def withPL (A : Cut2) : SState :=
  (A.S.withKnownBytes 0 (slot 152) 8 (.var 34)).withKnownBytes 0 (slot 160) 8 (.var 35)

sym_walk wC63 := run code jt cutsDE c63.i (withPL c63)
sym_walk wD0 := run code jt cutsDE d0.i (withPL d0)
sym_walk wD73 := run code jt cutsDE d73.i (withPL d73)
sym_walk wE65 := run code jt cutsDE e65.i (withPL e65)
sym_walk wKR := run code jt cutsDE kR.i (withPL kR)
sym_walk wRR := run code jt cutsDE rR.i (withPL rR)

/-- Into `d0` from `c63`: record `0`'s first word. -/
def σC0 : List (Nat × Sym) := σOf d0 wC63.S1 ++ [(147, .var 103)]

/-- Into `d73` from `d0`: record `1`'s first word. -/
def σ0L : List (Nat × Sym) := σOf d73 wD0.S2 ++ [(147, .bin .add .W64 (.var 103) (.lit 88))]

/-- Into `d73` from `d73`: record `i + 1`'s first word. -/
def σLL : List (Nat × Sym) :=
  σOf d73 wD73.S2 ++ [(147, .bin .add .W64 (.var 103) (rg wD73.S2 .rsi))]

/-- `reserve_rehash`'s result: RAX, the table's four words. -/
def rrM : List (Nat × Nat × Nat) := [(0, 616, 44), (0, 624, 45), (0, 632, 46), (0, 640, 47)]

section checks
example : edgeOk2 (σOf e65 wC63.S0) c63 e65 6 wC63.S0 dirty0 = true := by decide +kernel
example : edgeOk2 σC0 c63 d0 6 wC63.S1 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errOps wD0.S0) d0 errOps 6 wD0.S0 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf e65 wD0.S1) d0 e65 6 wD0.S1 dirty0 = true := by decide +kernel
example : edgeOk2 σ0L d0 d73 6 wD0.S2 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errOps wD73.S0) d73 errOps 6 wD73.S0 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errOps wD73.S1) d73 errOps 6 wD73.S1 dirty0 = true := by decide +kernel
example : edgeOk2 σLL d73 d73 6 wD73.S2 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf e65 wD73.S2) d73 e65 6 wD73.S2 dirty0 = true := by decide +kernel
example : callOk2 [] [(.rax, 144), (.rdx, 145)] [] e65 kR 6 wE65.S0 dirty0 [] [] = true := by
  decide +kernel
example : callOk2 (σOf rR wKR.S0) [(.rax, 146)] rrM kR rR 6 wKR.S0 dirty0 [(0, 616, 32)] [] = true := by
  decide +kernel
example : edgeOk2 (σOf group wKR.S1) kR group 6 wKR.S1 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errMap wRR.S0) rR errMap 6 wRR.S0 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf group wRR.S0) rR group 6 wRR.S0 dirty0 = true := by decide +kernel
end checks

end

end ProverX64V3Clmul.Shim.Start
