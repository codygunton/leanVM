module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `predict`'s `None`, its templates and walks

The drops on the way from a refusal to the loop's head: the arguments (1007), the steps' `Vec` (1015, or 1019 with
its pointer in RDI), iteration 2's cursors (1021), iteration 1's (1026), then `frame1`'s flag (1026 or 1051).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The templates of `Cuts2` with their `free`'s return. -/
def pnR : Cut2 := { pn with ret := 1011 }
def pn2R : Cut2 := { pn2 with ret := 1021 }
def pn3R : Cut2 := { pn3 with ret := 1026 }
def pn4R : Cut2 := { pn4 with ret := 1049 }

/-- The steps' `Vec`'s pointer (140) in RDI (1019). -/
def pj : Cut2 := sc 1019 ((.rdi, .var 140) :: (.r13, .ptr 4 0) :: a2R) a2bW (ret := 1021)

/-- `frame1`'s block's drop (1591): R12 its pointer (90); its `free`'s return (1600). -/
def frN : Cut2 := sc 1591 [(.r12, .var 90)] (ret := 1600)
def frN1 : Cut2 := sc 1600 []

/-- `None`: iteration 2's cursors' capacity's word is `-1`. -/
def noneW : List Write := [⟨0, 136, 8, .lit 18446744073709551615⟩]

/-- `None`, after iteration 1's cursors' `free` (1049), and at the test (1051). -/
def nf : Cut2 := sc 1049 ((.r13, .ptr 4 0) :: a2R) (w3W ++ noneW)
def nq : Cut2 := sc 1051 ((.r13, .ptr 4 0) :: a2R) (w3W ++ noneW)

/-- The loop's head. -/
def hdN : Cut2 := sc 44 []

end

set_option Elab.async false

sym_walk wNPn := run code jt stops pnR.i pnR.S
sym_walk wNPn1 := run code jt stops pn1.i pn1.S
sym_walk wNPn2 := run code jt stops pn2R.i pn2R.S
sym_walk wNPj := run code jt stops pj.i pj.S
sym_walk wNPn3 := run code jt stops pn3R.i pn3R.S
sym_walk wNPn4 := run code jt stops pn4R.i pn4R.S
sym_walk wNFr := run code jt stops frN.i frN.S
sym_walk wNFr1 := run code jt stops frN1.i frN1.S
sym_walk wNNf := run code jt stops nf.i nf.S
sym_walk wNNq := run code jt stops nq.i nq.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
