module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# Part of `EventCuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts`:
`scrLim`, `evPg`, `evT`, `evAligned`, `pgWin`, `evJ`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- The frame's 16-byte spills the events' code moves by `vmovdqa`/`vmovaps`: `704`, `448`, `800`,
`528` (frame offset `o` is region offset `o + 8`; `R` is 16-aligned). -/
def evAligned : List (Sym × Nat) :=
  [alignFactAt 0 712 16, alignFactAt 0 456 16, alignFactAt 0 808 16, alignFactAt 0 536 16]

/-- A cut of the events at `i`: the merge's words (`mw`), output `j` and the windows `ws` (sizes, with their aliases)
from region `14`, those of `ro` read-only. -/
def evT (i : Nat) (ro : List Nat) (ws : List (Nat × List (Sym × Int))) : Cut2 :=
  sc i [] (words := mw) (rs := outR :: ws.zipIdx.map fun (w, k) ↦ (46 + k, w.1))
    (al := outAl :: ws.zipIdx.flatMap fun (w, k) ↦ w.2.map fun (a, o) ↦ (a, 14 + k, o)) (ro := ro)
    (bnds := evAligned)

/-- The page slot at `base + 8 · RDI`. -/
def pgWin (base : Reg64) : Nat × List (Sym × Int) :=
  (8, [(.bin .add .W64 (.reg base) (.bin .mul .W64 (.reg .rdi) (.lit 8)), 0)])

/-- A join of the events at `i` (`3064`, `.LSegmentsRun_459`, the next event; the calls' return
sites): no window. -/
def evJ (i : Nat) : Cut2 := evT i [] []

/-- A page slot's cut at `i` (read-only), the base register `base`. -/
def evPg (i : Nat) (base : Reg64) : Cut2 := evT i [14] [pgWin base]

/-- **The scratch words** as ranges of the frame's region (eight bytes before `R`): a call's return address and
the words off which `OffE` (`EvKeep`) keeps. -/
def scrLim : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 96, 100), (0, 292, 296), (0, 456, 480), (0, 504, 528), (0, 536, 640), (0, 712, 736),
    (0, 808, 904), (0, 1032, 1136)]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
