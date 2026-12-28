module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the cuts

From `2528` (`.LSegmentsRun_363`), unless output `j` is the last (`j + 1 = segments`, the frame's
word at `72`), the merge checks that what the segment wrote in the next segment's first frame
(`held = seg.next`, output offsets `528`, `532`) is the arguments it assumed
(`segments.rs:383-391`): `Prediction::args(b)` into a `HashMap<u32, Cell>` at `R + 1024`, then
for each cell `c` of `held` the overlay's cell (`seg.overlay`, output offset `408`, 48-byte
buckets) against the arguments' (40-byte buckets), `Cell::UNWRITTEN` for a missing one, each by
hashbrown's probe (`Fold`'s hash, `h2` the hash's top seven bits). A difference stops the scan at
`c`; the map is freed (`2683`), and `c` short of `held`'s end is the failure `4339`. Then the deltas
(`2698`).

The cuts past `2528` (own ghosts from `90`): `2543` (after `Prediction::args`), `2551`
(`.LSegmentsRun_366`, cell `c` in R8D, ghost 90, the scan's end in ECX, ghost 91), `2570`
(`.LSegmentsRun_369`, the overlay's probe at position ghost 92, stride ghost 93), `2572` (its group,
region 14), `2584` (a candidate bucket, ghost 95 its negated scaled index, region 14 its 48 bytes),
`2624` (`.LSegmentsRun_378`, the arguments' probe: position ghost 96, stride ghost 97, the
overlay's cell in R14, R15, R11, R10, R9, ghosts 100 to 104), `2626` (its group), `2637` (its
candidate, ghost 98, region 14 its 40 bytes), `2668` (the two cells), `2683` (the map's free),
`2695` (after it).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `2528`: no window. -/
def cHeld0 : Cut2 := sc 2528 [] (words := hw) (rs := [outR]) (al := [outAl]) (ret := 2543)

/-- The arguments' map's words: its control bytes, mask, items. -/
def argCtrl : Sym := .var 67

def argMask : Sym := .var 68

def argItems : Sym := .var 69

/-- The arguments' map's words, `Prediction::args`' results at the frame's words `1024`, `1032`,
`1048` (ghosts `67` to `69`). -/
def argW : List Write := mw ++ [⟨0, 1032, 8, .var 67⟩, ⟨0, 1040, 8, .var 68⟩, ⟨0, 1056, 8, .var 69⟩]

/-- `2543`, after `Prediction::args(b)`. -/
def cArgsRet : Cut2 := sc 2543 [] (words := argW) (rs := [outR]) (al := [outAl])

/-- The scan's registers: the cell, the end, the arguments' map. -/
def heldRegs : List (Reg64 × Sym) :=
  [(.r8, .var 90), (.rcx, .var 91), (.rsi, argItems), (.rdi, argCtrl), (.rax, argMask)]

/-- `2551`: cell `c` next. -/
def cHeldLoop : Cut2 := sc 2551 heldRegs (words := argW) (rs := [outR]) (al := [outAl])

/-- The overlay's control bytes and mask (output `j` region `13`). -/
def ovC : Sym := .var 54

def ovM : Sym := .var 55

/-- `h2`'s byte broadcast, XMM0's two lanes. -/
def h2Lanes (v : Nat) : List Sym := [.var v, .var v]

/-- The overlay's probe's registers: the cell (RBX), the position, the stride, the table. -/
def ovRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 90), (.r10, .var 92), (.r14, .var 93), (.r9, ovC), (.r11, ovM)] ++ heldRegs.filter (·.1 != .r8)

/-- `2570` (`.LSegmentsRun_369`): the probe's step, the position not yet masked. -/
def cOvProbe0 : Cut2 := sc 2570 ovRegs (words := argW) (rs := [outR]) (al := [outAl]) (vregs := [(.mm0, h2Lanes 94)])

/-- `2572`: the overlay's group at the masked position (region 14, read-only). -/
def cOvProbe : Cut2 :=
  sc 2572 ovRegs (words := argW) (rs := [outR, (46, 16)]) (al := [outAl, (.bin .add .W64 ovC (.var 92), 14, 0)])
    (ro := [14]) (vregs := [(.mm0, h2Lanes 94)])

/-- `2584`: a candidate bucket (region 14, 48 bytes), its end at `ovC + ghost 95`; the group's
matches left in R15 (ghost 99). -/
def cOvCand : Cut2 :=
  sc 2584 ((.r12, .var 95) :: (.r15, .var 99) :: ovRegs) (words := argW) (rs := [outR, (46, 48)])
    (al := [outAl, (.bin .add .W64 ovC (.var 95), 14, 48), (.bin .add .W64 (.var 95) ovC, 14, 48)])
    (ro := [14]) (vregs := [(.mm0, h2Lanes 94), (.mm1, [.var 106, .var 107])])

/-- The overlay's cell, found or unwritten: R14, R15, R11 the word, R10D the count, R9B the
state. -/
def ovCell : List (Reg64 × Sym) :=
  [(.r14, .var 100), (.r15, .var 101), (.r11, .var 102), (.r10, .var 103), (.r9, .var 104)]

/-- The arguments' probe's registers. -/
def argRegs : List (Reg64 × Sym) :=
  (.rbx, .var 90) :: (.rdx, .var 96) :: (.r8, .var 97) :: ovCell ++
    [(.rcx, .var 91), (.rsi, argItems), (.rdi, argCtrl), (.rax, argMask)]

/-- `2624` (`.LSegmentsRun_378`): the probe's step, the position not yet masked. -/
def cArgProbe0 : Cut2 := sc 2624 argRegs (words := argW) (rs := [outR]) (al := [outAl]) (vregs := [(.mm0, h2Lanes 105)])

/-- `2626`: the arguments' group at the masked position (region 14, read-only). -/
def cArgProbe : Cut2 :=
  sc 2626 argRegs (words := argW) (rs := [outR, (46, 16)]) (al := [outAl, (.bin .add .W64 argCtrl (.var 96), 14, 0)])
    (ro := [14]) (vregs := [(.mm0, h2Lanes 105)])

/-- `2637`: a candidate bucket of the arguments (region 14, 40 bytes), at `argCtrl + 8 · ghost 98`
less 40; the matches left in R12 (ghost 99). -/
def cArgCand : Cut2 :=
  sc 2637 ((.r13, .var 98) :: (.r12, .var 99) :: argRegs) (words := argW) (rs := [outR, (46, 40)])
    (al := [outAl, (.bin .add .W64 argCtrl (x8 (.var 98)), 14, 40)]) (ro := [14])
    (vregs := [(.mm0, h2Lanes 105), (.mm1, [.var 106, .var 107])])

/-- `2668` (`.LSegmentsRun_386`): the two cells, the overlay's (R14, R15, R11, R10D, R9B) and the
arguments' (R13, RBP, R12, R8D, DL; ghosts 110 to 114). -/
def cCmpCells : Cut2 :=
  sc 2668 ([(.rbx, .var 90), (.r13, .var 110), (.rbp, .var 111), (.r12, .var 112), (.r8, .var 113),
      (.rdx, .var 114)] ++ ovCell ++ [(.rcx, .var 91), (.rsi, argItems), (.rdi, argCtrl), (.rax, argMask)])
    (words := argW) (rs := [outR]) (al := [outAl])

/-- `2683` (`.LSegmentsRun_392`): the scan stopped at cell `c` (EBX, ghost 90); the map's block
freed next. -/
def cEndScan : Cut2 :=
  sc 2683 [(.rbx, .var 90), (.rdi, argCtrl), (.rax, argMask)] (words := argW) (rs := [outR]) (al := [outAl]) (ret := 2695)

/-- `2695` (`.LSegmentsRun_395`): the map freed. -/
def cScanDone : Cut2 := sc 2695 [(.rbx, .var 90)] (words := mw) (rs := [outR]) (al := [outAl])

/-- The cuts of the check. -/
def heldCuts : List Nat :=
  [2543, 2551, 2570, 2572, 2584, 2624, 2626, 2637, 2668, 2683, 2695, 2698, 4339]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
