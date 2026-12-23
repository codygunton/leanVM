module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the walks and their checks

One `sym_walk` per cut (`Read.Cuts`), and each edge's check (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk highBorn low σPageOf σPend σPendS limOverAt
  climOverGrow limPendS usedS cntS countsS nbumpW)

set_option Elab.async false

sym_walk wE := run code jt [P.i, 9665] E.i E.S
sym_walk wP := run code jt [Co.i, 9665] P.i P.S
sym_walk wCo := run code jt [X.i, W.i, Q.i, 9665] Co.i Co.S
sym_walk wO := run code jt [Q.i, 9665] O.i O.S
sym_walk wQ := run code jt [] Q.i Q.S
sym_walk wO2 := run code jt [G.i] O2.i O2.S
sym_walk wG := run code jt [H.i] G.i G.S
sym_walk wH := run code jt [X.i, W.i] H.i H.S

@[expose] public section

/-- A call's ranges in the cut's regions: the segment, which a call on it may write whole. -/
def climS : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- The copy of a cell (region `r`) to `p`'s lanes (RBX, `112(%rsp)`, `24(%rsp)`). -/
def σlanes (r : Nat) : List (Nat × Sym) := [(25, .load r 0 8), (26, .load r 8 8), (28, .load r 16 8)]

/-- The copy's writes: `used`, the abandoned flag, `p`'s lanes 1, 2 at `112(%rsp)`, `24(%rsp)`. -/
def limCopy : List (Nat × Nat × Nat) := [(1, 248, 256), (1, 264, 265), (0, 120, 128), (0, 32, 40)]

/-- An own cell's copy and count: the copy's, the old count at `160(%rsp)`, the cell's count,
`counts`, `nbump`. -/
def limOwn : List (Nat × Nat × Nat) :=
  limCopy ++ [(0, 168, 176), (4, 24, 28), (1, 260, 264), (1, 265, 266)]

/-- The overlay cell's count's leaf: the kit's, `nbump` spilled to `32(%rsp)`. -/
def limOv : List (Nat × Nat × Nat) := limOverAt 168 ++ [(0, 40, 41)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
