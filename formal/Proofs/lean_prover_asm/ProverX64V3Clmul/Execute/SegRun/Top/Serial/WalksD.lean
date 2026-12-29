module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): the walks from 549 to `predict`'s loop

The walks from iteration 2's cursors (549) through the cursors' steps to 704. The steps' loop (611) stops at two more places, where
the two entries are read and no window is needed: 617 (`dc`), the entry's step in R15, and 626 (`dx`), an entry that went down.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

/-- The step in R15 (144), before the test of the `Vec`'s capacity. -/
@[expose] public def dc : Cut2 :=
  sc 617 ((.rcx, .var 139) :: (.r14, .var 137) :: (.rbp, .var 132) :: (.r15, .var 144) :: (.r13, .ptr 4 0) :: a2R) (dW ++ dVecW)

/-- An entry that went down: the `Vec` to drop. -/
@[expose] public def dx : Cut2 := sc 626 ((.r13, .ptr 4 0) :: a2R) (dW ++ dVecW)

/-- The stops of the steps' loop. -/
@[expose] public def stopsD : List Nat := 617 :: 626 :: stops

public section

sym_walk wSj := run code jt stops a2j.i a2j.S
sym_walk wS0 := run code jt stops d0.i d0.S
sym_walk wSm := run code jt stops dm.i dm.S
sym_walk wSn := run code jt stops dm2.i dm2.S
sym_walk wSl := run code jt stopsD dl.i dl.S
sym_walk wSc := run code jt stops dc.i dc.S
sym_walk wSx := run code jt stops dx.i dx.S
sym_walk wSr := run code jt stops dr.i dr.S
sym_walk wSs := run code jt stops ds.i ds.S
sym_walk wSd := run code jt stops dj.i dj.S
sym_walk wSp := run code jt stops p0.i p0.S

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
