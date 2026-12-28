module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts

/-!
# `merge`'s events in `segments::run` (x86-64): the cuts

From `3022` (`.LSegmentsRun_451`) the merge replays the segment's events on memory in order
(`segments.rs:408-428`, the model's `replay`): the `Vec<Event>` at output offset `288` (32-byte
events: the tag at `0`, the first cell at `4`, `Put`'s word at `8`, `Link`'s second cell at `8`).
`Mem::put` and `Mem::deref_cell` are inlined: a cell at or past `used` grows memory (`Mem::grow`), a
page index past the pages is the panic `5091`/`5094` (dead below `used`), a written cell holding
another word is a conflict (`Mem::conflict`, its error dropped, the failure `4339` or `4364`), a
linked one spreads the word (`Mem::spread`; an error is dropped, the failure). A link into the next
segment's first frame (`held`) checks both ends written alike (the word compare `vptest` at `3231`,
which the walk from `3222` steps);
`Mem::link` links two unwritten cells. Then the counts (`3480`).

The templates (`sc`, output `j` region `13`) name the registers they need by their atoms
(`.reg r`): each cut's facts (the part's proof) say what the registers hold. The windows, from
region `14` (ghosts `46` on):

- `3070` (`.LSegmentsRun_460`): the event, 32 bytes from `R13 - 8`;
- a page slot (`P`): 8 bytes at `base + 8 · RDI`, the base register as the site has it;
- a cell (`C`): 32 bytes at `page + offset`, in both orders of the sum (a load's address and an
  `add`'s).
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

/-- The cell at `page + off`, both sums. -/
def cellWin (page off : Reg64) : Nat × List (Sym × Int) :=
  (32, [(.bin .add .W64 (.reg page) (.reg off), 0), (.bin .add .W64 (.reg off) (.reg page), 0)])

/-- A join of the events at `i` (`3064`, `.LSegmentsRun_459`, the next event; the calls' return
sites): no window. -/
def evJ (i : Nat) : Cut2 := evT i [] []

/-- A call's block at `i` (no window): the walk from it calls and returns to `r`. A walk takes one return address, so
each call of the events has a cut of its own. -/
def evB (i r : Nat) : Cut2 := { evJ i with ret := r }

/-- `3070`: the event (read-only) from `R13 - 8`. -/
def cEv : Cut2 := evT 3070 [14] [(32, [(.reg .r13, 8)])]

/-- A page slot's cut at `i` (read-only), the base register `base`. -/
def evPg (i : Nat) (base : Reg64) : Cut2 := evT i [14] [pgWin base]

/-- A cell's cut at `i`. -/
def evCl (i : Nat) (page off : Reg64) : Cut2 := evT i [] [cellWin page off]

/-- `3222`: `Link`'s second cell, the first's still at `RCX + RDX`. -/
def cCl2 : Cut2 := evT 3222 [] [cellWin .rcx .rdx, cellWin .rax .rsi]

/-- The page and cell sites of the events: `(P, base)` and `(C, page, offset)`. -/
def pgSites : List (Nat × Reg64) :=
  [(3120, .rax), (3187, .rcx), (3209, .r8), (3220, .r8), (3246, .rcx), (3269, .rax), (3311, .rcx),
    (3334, .rax)]

def clSites : List (Nat × Reg64 × Reg64) :=
  [(3122, .rdx, .rcx), (3189, .rcx, .rax), (3211, .rcx, .rdx), (3248, .rcx, .rdx),
    (3271, .rdx, .rcx), (3313, .rcx, .rdx), (3336, .rdx, .rcx)]

/-- The calls' return sites and the joins: no window. -/
def evJoins : List Nat :=
  [3064, 3166, 3291, 3373, 3383, 3394, 3411, 3419, 3437, 3449, 3467, 4794]

/-- **The calls' blocks**, each with its return site: `Mem::link` (`3058`), `Mem::spread` (`3146`, `3366`, `3460`),
`Mem::conflict` (`3284`, `3387`, `3412`), `Mem::grow` (`3406`, `3432`, `3444`), the error's drop (`3152`), and past a
conflict the error's `free`s (`4364`, `4370`) and its drop (`4781`). -/
def evCalls : List (Nat × Nat) :=
  [(3058, 3064), (3146, 3152), (3366, 3373), (3460, 3467), (3284, 3291), (3387, 3394), (3412, 3419), (3406, 3411),
    (3432, 3437), (3444, 3449), (3152, 3166), (4364, 4370), (4370, 4339), (4781, 4794)]

/-- The cuts of the events. -/
def evCuts : List Nat :=
  evJoins ++ [3070, 3222] ++ pgSites.map (·.1) ++ clSites.map (·.1) ++
    evCalls.map (·.1) ++ [3480, 4339, 5091, 5094]

/-- **The scratch words** as ranges of the frame's region (eight bytes before `R`): a call's return address and
the words off which `OffE` (`EvKeep`) keeps. -/
def scrLim : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 96, 100), (0, 292, 296), (0, 456, 480), (0, 504, 528), (0, 536, 640), (0, 712, 736),
    (0, 808, 904), (0, 1032, 1136)]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
