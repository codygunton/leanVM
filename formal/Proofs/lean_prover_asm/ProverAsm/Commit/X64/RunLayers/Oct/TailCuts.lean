module

public import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public import ProverAsm.Commit.X64.RunLayers.Affine
public import ProverAsm.Commit.X64.RunLayers.TailLoad
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts

/-!
# The radix-8 closure: the cuts of a group's last lanes

From the tail's head `c367`, lane `c` next with `r = n - c < 8` lanes left, the code takes sixteen half-rows of four
lanes, row `j`'s half `h` its lanes `c + 4h …`: each loaded whole (`vmovdqu`) when it has four lanes, else copied by
`memcpy` into the frame's zeroed buffer at `32(%rsp)` (region offset `40`) and loaded from there, else zero. It then
runs the radix-8 schedule on them and stores the half-rows back the same way. With `r < 4` every first half goes through
`memcpy` and every second half is zero; with `r = 4` the first halves are loaded whole and the second are zero; with
`r > 4` the first halves are loaded whole and the second go through `memcpy`.

The tail's ghosts: `r` (`110`, at `320(%rsp)`), `8 min(r, 4)` (`111`, `288(%rsp)`), `r - 4` cut at zero (`112`,
`224(%rsp)`), `8 min(r - 4, 4)` (`113`, `352(%rsp)`), `c + 4 + min(r - 4, 4)` (`114`, `256(%rsp)`), `c + min(r, 4)`
(`115`, `576(%rsp)`, with a source), and in the stores `r` (`116`, R15) and `min(r, 4)` (`117`, RBX). The half-rows'
words are `gh 200 m j h t` (`RunLayers/Lanes`), lane `t` of half `h` of row `j` after the schedule's first `m`
butterflies.

The cuts:
- `cWh s`: `r ≥ 4`, before the first whole load; the rows' first halves at lane `c` are regions `14` to `21`, the
  source's `22` to `29`;
- `cL s k`: after the `memcpy` of half-row `k` (row `k / 2`, half `k % 2`), half-rows `0 … k - 1` in the frame's slots;
- `cT q`: the schedule's cuts, `q` from `0` to `10`, each with its registers and its frame slots (`stg`);
- `cO big`: the outputs before the stores (`big`: `r ≥ 4`, the block's first halves at lane `c` regions `14` to `21`);
- `cS k`: after the `memcpy` of output half-row `k` to the block.

From the schedule on the code does not use the source. These cuts name the source's words of the frame in each case:
without a source their ghosts (`srcGh`) are what the frame holds.

Each walk's cut list is `cutsFor`: the closure's cuts and the `memcpy` calls but the walk's own, so that the other
calls' leaves, which only other lane counts reach, end at a cut.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- A half-row's four words, `(m, j, h)`, in the frame at region offset `o`. -/
def tgW (o : Nat) (e : Nat × Nat × Nat) : List Write :=
  (List.range 4).map fun t => ⟨4, o + 8 * t, 8, .var (gh 200 e.1 e.2.1 e.2.2 t)⟩

/-- `c + 4`. -/
def a4 : Sym := .bin .add .W64 (.var 76) (.lit 4)

/-- Row `b`'s chunk at lane `c + 4`. -/
def a84 (b : Nat) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 a4 (.lit 8))

/-- The tail's frame words that stay to the group's end. -/
def tailG : List Write :=
  [⟨4, 328, 8, .var 110⟩, ⟨4, 232, 8, .var 112⟩, ⟨4, 360, 8, .var 113⟩, ⟨4, 264, 8, .var 114⟩, ⟨4, 672, 8, a4⟩]

/-- The frame words with `k` half-rows loaded: `288(%rsp)` holds half-row `14` from `k = 15` on. -/
def tailW (s : Bool) (k : Nat) : List Write :=
  lnW s ++ tailG ++ (if k < 15 then [⟨4, 296, 8, .var 111⟩] else []) ++ (if s then [⟨4, 584, 8, .var 115⟩] else [])

/-- The frame slots (region offsets) of the half-rows as loaded. -/
def slotI : List Nat := [712, 72, 104, 200, 680, 616, 392, 520, 1000, 936, 968, 776, 1096, 744, 296]

/-- Half-rows `0 … k - 1`, as loaded, in their slots. -/
def halfW (k : Nat) : List Write :=
  (List.range k).flatMap fun m => tgW (slotI.getD m 0) (0, m / 2, m % 2)

/-- The registers `memcpy` keeps: with a source RBX is its row `0`, else `r`. -/
def regsT (s : Bool) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 65), (.r14, nnS), (.r15, .var 30),
    (.rbx, if s then .var 59 else .var 110), (.r13, .var 76)]

/-- The registers the code loads again after a `memcpy`. -/
def regsF : List (Reg64 × Sym) := [(.r8, .var 51), (.r9, .var 50), (.r10, .var 31), (.r11, .var 32)]

/-- The rows' first halves at lane `c`: the block's (regions `14` to `21`), with a source also the source's (`22` to
`29`). -/
def ldX (s : Bool) : List (Nat × Nat) :=
  (List.range 8).map (fun j => (94 + j, 32)) ++ if s then (List.range 8).map (fun j => (102 + j, 32)) else []

/-- Row `j`'s ghost where the closure reads it: the source's rows with a source, the block's without. -/
def rowV (s : Bool) (j : Nat) : Nat := if s then (if j = 0 then 59 else 78 + j) else 60 + j

/-- Their aliases. -/
def ldY (s : Bool) : List (Sym × Nat × Int) :=
  (List.range 8).map (fun j => (a8 (60 + j), 14 + j, 0)) ++
    if s then (List.range 8).map (fun j => (a8 (rowV true j), 22 + j, 0)) else []

/-- The read-only regions: `rs14`'s, with a source the source's. -/
def roB : List Nat := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def ldRo (s : Bool) : List Nat := roB ++ if s then (List.range 8).map (22 + ·) else []

/-- The bytes a cut may have written: the frames, with the first halves' regions also these. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, 48), (4, 0, 1384)]
def blkD : List (Nat × Nat × Nat) := frD ++ (List.range 8).map fun j => (14 + j, 0, 32)

/-- The regions born with the first halves. -/
def bornB : List Nat := (List.range 8).map (14 + ·)

/-- The directive after the `memcpy` of half-row `k`. -/
def retL (s : Bool) (k : Nat) : Nat :=
  (if s then [1009, 1078, 1107, 1141, 1172, 1208, 1241, 1277, 1310, 1348, 1383, 1421, 1456, 1494, 1529, 2927]
    else [1040, 1568, 1585, 1625, 1644, 1679, 1704, 1746, 1767, 1804, 1829, 1864, 1891, 1928, 1955, 2927]).getD k 0

/-- The directive after the `memcpy` of output half-row `k`. -/
def retS (k : Nat) : Nat :=
  [2489, 2534, 2551, 2595, 2611, 2655, 2671, 2715, 2731, 2774, 2789, 2830, 2845, 2882, 2897, 281].getD k 0

/-- **Before the first whole load** (`r ≥ 4`). -/
def cWh (s : Bool) : Cut2 where
  i := if s then 406 else 998
  rs := rs14 ++ ldX s
  regs := regsT s ++ regsF ++ (if s then [(.rsi, .var 115)] else [])
  words := tailW s 0
  bounds := bnds
  aliases := cellAl ++ ldY s
  dirty := blkD
  labels := labR
  born := bornB
  ro := ldRo s
  ret := retL s 1

/-- **After the `memcpy` of half-row `k`**: `k` even with `r < 4`, odd with `r > 4`. -/
def cL (s : Bool) (k : Nat) : Cut2 where
  i := retL s k
  rs := rs14 ++ if k % 2 = 1 then ldX s else []
  regs := regsT s
  words := tailW s k ++ halfW k
  bounds := bnds
  aliases := cellAl ++ if k % 2 = 1 then ldY s else []
  dirty := if k % 2 = 1 then blkD else frD
  labels := labR
  born := if k % 2 = 1 then bornB else []
  ro := if k % 2 = 1 then ldRo s else roB
  ret := if k + 2 < 16 then retL s (k + 2) else 0

/-! ## The schedule's cuts -/

/-- **A cut of the schedule**: its directive, its YMM registers `(n, m, j, h)` and its frame slots `(o, m, j, h)` (as
`laneVR` and `laneW` read them), the twiddles the code found zero before it, its other vector registers. -/
structure Stg where
  i : Nat
  Y : List (Nat × Nat × Nat × Nat)
  F : List (Nat × Nat × Nat × Nat)
  z : List Nat := []
  v : List (RegMm × List Sym) := []

/-- Rows `0` to `3` after the first stage's tops, rows `4` to `7` as loaded; and as loaded, rows `0` and `1` or all. -/
def yIn (m0 m1 m2 : Nat) : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 7, 1), (6, m1, 1, 1), (7, m1, 1, 0), (10, m0, 0, 1), (12, m2, 3, 0), (13, m2, 3, 1)]
def fIn (m0 m2 : Nat) : List (Nat × Nat × Nat × Nat) :=
  [(288, 0, 7, 0), (608, m2, 2, 1), (672, m2, 2, 0), (704, m0, 0, 0), (736, 0, 6, 1), (768, 0, 5, 1), (928, 0, 4, 1),
    (960, 0, 5, 0), (992, 0, 4, 0), (1088, 0, 6, 0)]

/-- After the second stage's pairs `(0, 2)`, `(1, 3)`; then with rows `4` to `7` after its other pairs. -/
def y2183 : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 7, 1), (3, 2, 1, 1), (4, 4, 3, 0), (5, 4, 3, 1), (7, 2, 1, 0), (8, 5, 0, 0), (9, 3, 2, 1), (10, 1, 0, 1),
    (11, 5, 0, 1), (13, 6, 1, 1), (14, 6, 1, 0), (15, 3, 2, 0)]
def f2183 : List (Nat × Nat × Nat × Nat) :=
  [(96, 6, 3, 1), (192, 6, 3, 0), (288, 0, 7, 0), (608, 3, 2, 1), (672, 3, 2, 0), (704, 1, 0, 0), (736, 0, 6, 1),
    (768, 0, 5, 1), (928, 0, 4, 1), (960, 0, 5, 0), (992, 0, 4, 0), (1088, 0, 6, 0)]
def y2200 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (4, 8, 5, 1), (5, 8, 7, 1), (6, 8, 7, 0), (7, 8, 5, 0), (8, 5, 0, 0), (11, 5, 0, 1),
    (12, 3, 6, 0), (13, 6, 1, 1), (14, 6, 1, 0)]
def f2200 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (96, 6, 3, 1), (192, 6, 3, 0), (608, 3, 2, 1), (672, 3, 2, 0)]

/-- After the third stage's pair `(0, 1)`. -/
def y2360 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (4, 8, 5, 1), (5, 8, 7, 1), (6, 8, 7, 0), (7, 8, 5, 0), (9, 9, 0, 0), (12, 3, 6, 0),
    (13, 5, 2, 1), (14, 5, 2, 0)]
def f2360 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (96, 6, 3, 1), (192, 6, 3, 0), (288, 9, 1, 0), (512, 9, 0, 1), (576, 9, 1, 1)]

/-- After its pair `(2, 3)`. -/
def y2246 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (4, 8, 5, 1), (5, 8, 7, 1), (6, 8, 7, 0), (7, 8, 5, 0), (9, 9, 0, 0), (12, 3, 6, 0),
    (14, 10, 2, 0)]
def f2246 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (288, 9, 1, 0), (512, 9, 0, 1), (576, 9, 1, 1), (608, 10, 3, 0), (768, 10, 3, 1), (928, 10, 2, 1)]

/-- After its pair `(4, 5)`. -/
def y2411 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (5, 8, 7, 1), (6, 8, 7, 0), (9, 9, 0, 0), (12, 3, 6, 0), (14, 10, 2, 0)]
def f2411 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (288, 9, 1, 0), (384, 11, 4, 0), (512, 9, 0, 1), (576, 9, 1, 1), (608, 10, 3, 0), (704, 11, 5, 0),
    (736, 11, 4, 1), (768, 10, 3, 1), (928, 10, 2, 1), (992, 11, 5, 1)]

/-- The outputs. -/
def yO : List (Nat × Nat × Nat × Nat) := [(0, 12, 7, 1), (7, 12, 6, 1), (8, 12, 6, 0), (9, 9, 0, 0), (14, 10, 2, 0)]
def fO : List (Nat × Nat × Nat × Nat) :=
  [(288, 9, 1, 0), (384, 11, 4, 0), (512, 9, 0, 1), (576, 9, 1, 1), (608, 10, 3, 0), (672, 12, 7, 0), (704, 11, 5, 0),
    (736, 11, 4, 1), (768, 10, 3, 1), (928, 10, 2, 1), (992, 11, 5, 1)]

/-- **The schedule's cuts**: the inputs (`0`), the first stage's first four products (`1`), its end (`2`), the second
stage's halves (`3`, then `4`, or `5` with twiddle `3` zero), the third stage's pairs (`6` or `7`, `8` or `9`, `10`),
the outputs (`11`). -/
def stg : Nat → Stg
  | 0 => { i := 1985, Y := yIn 0 0 0, F := fIn 0 0 }
  | 1 =>
    { i := 2045
      Y := [(0, 0, 7, 1), (6, 2, 1, 1), (7, 2, 1, 0), (10, 1, 0, 1), (12, 0, 3, 0), (13, 0, 3, 1)]
      F := fIn 1 0
      v := [(.mm4, (List.range 4).map fun _ => .var 30), (.mm5, tabL)] }
  | 2 =>
    { i := 2102
      Y := [(0, 0, 7, 1), (6, 2, 1, 1), (7, 2, 1, 0), (10, 1, 0, 1), (12, 4, 3, 0), (13, 4, 3, 1)]
      F := fIn 1 3 }
  | 3 => { i := 2183, Y := y2183, F := f2183 }
  | 4 => { i := 2200, Y := y2200, F := f2200 }
  | 5 => { i := 2349, Y := y2200, F := f2200, z := [3] }
  | 6 => { i := 2360, Y := y2360, F := f2360 }
  | 7 => { i := 2238, Y := y2360, F := f2360, z := [4] }
  | 8 => { i := 2246, Y := y2246, F := f2246 }
  | 9 => { i := 2404, Y := y2246, F := f2246, z := [5] }
  | 10 => { i := 2411, Y := y2411, F := f2411 }
  | _ => { i := 2454, Y := yO, F := fO }

/-- The schedule's cut `q`; with `big` the block's rows' first halves at lane `c` are regions. -/
def cTb (s big : Bool) (q : Nat) : Cut2 where
  i := (stg q).i
  rs := rs14 ++ if big then ldX false else []
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 65), (.r14, nnS), (.r15, .var 30), (.r13, .var 76)] ++ regsF
  vregs := laneVR (stg q).Y ++ (stg q).v
  words := lnW s ++ tailG ++ laneW (stg q).F
  bounds := bnds
  aliases := cellAl ++ if big then ldY false else []
  dirty := if big then blkD else frD
  labels := labR
  born := if big then bornB else []
  ro := roB
  ret := if big then retS 1 else retS 0

def cT (q : Nat) : Cut2 := cTb true false q

/-- **The outputs, before the stores** (`big`: `r ≥ 4`). -/
def cO (big : Bool) : Cut2 := cTb true big 11

/-- The source's words in the frame (`srcW`), each with its ghost. -/
def srcGh : List (Nat × Nat × Nat) :=
  (List.range 7).map (fun j => (4, 504 - 8 * j, 79 + j)) ++ (List.range 7).map fun j => (4, 840 + 8 * j, 86 + j)

/-! ## The stores' cuts -/

/-- The output half-rows in the frame, from the first store on. -/
def fS : List (Nat × Nat × Nat × Nat) := fO ++ [(960, 12, 7, 1), (64, 12, 6, 1), (96, 12, 6, 0), (192, 10, 2, 0)]

/-- The output half-rows still to store after half-row `k`: the later ones, with `r < 4` (`k` even) the first halves. -/
def fSk (k : Nat) : List (Nat × Nat × Nat × Nat) :=
  fS.filter fun e => decide (k < 2 * e.2.2.1 + e.2.2.2) && (k % 2 == 1 || e.2.2.2 == 0)

/-- The registers `memcpy` keeps in the stores: `r` (R15) and `min(r, 4)` (RBX; `8 min(r, 4)` after the last `memcpy`
with `r < 4`); the last `memcpy` with `r > 4` is after R15's restore. -/
def regsS (k : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 65), (.r14, nnS), (.r15, if k = 15 then .var 30 else .var 116),
    (.r13, .var 76)] ++ if k = 14 then [] else [(.rbx, .var 117)]

/-- **After the `memcpy` of output half-row `k`**: `k` even with `r < 4`, odd with `r > 4`. -/
def cS (k : Nat) : Cut2 where
  i := retS k
  rs := rs14 ++ if k % 2 = 1 then ldX false else []
  regs := regsS k
  words := lnW true ++ tailG ++ laneW (fSk k)
  bounds := bnds
  aliases := cellAl ++ if k % 2 = 1 then ldY false else []
  dirty := if k % 2 = 1 then blkD else frD
  labels := labR
  born := if k % 2 = 1 then bornB else []
  ro := roB
  ret := if k + 2 < 16 then retS (k + 2) else 0

/-! ## The edges -/

/-- `r = n - c`, `min(r, 4)`, `r - 4` cut at zero, `min(r - 4, 4)`, as the code computes them. -/
def rS : Sym := .bin .sub .W64 nnS (.var 76)
def minR : Sym := .ite (.cmp .ult .W64 rS (.lit 4)) rS (.lit 4)
def r4S : Sym := .ite (.not (.cmp .ult .W64 nnS a4)) (.bin .sub .W64 nnS a4) (.lit 0)
def minR4 : Sym := .ite (.cmp .ult .W64 r4S (.lit 4)) r4S (.lit 4)

/-- **The edges from the tail's head**: its ghosts, and the stores' `r` and `min(r, 4)` (`116`, `117`), which no cut
before the stores holds. -/
def σ367 : List (Nat × Sym) :=
  [(110, rS), (111, .bin .shl .W32 minR (.lit 3)), (112, r4S), (113, .un .trunc .W32 (.bin .mul .W64 minR4 (.lit 8))),
    (114, .bin .add .W64 (.lit 4) (.bin .add .W64 (.var 76) minR4)), (115, .bin .add .W64 minR (.var 76)), (116, rS),
    (117, minR)]

/-- The block's rows' first halves at lane `c`. -/
def chσ : List (Nat × Sym) := (List.range 8).map fun j => (94 + j, a8 (60 + j))

/-- **Into the first whole load**: also the rows' first halves at lane `c`. -/
def σWh (s : Bool) : List (Nat × Sym) :=
  σ367 ++ chσ ++ if s then (List.range 8).map (fun j => (102 + j, a8 (rowV true j))) else []

/-- Half-row `k` loaded from the frame's buffer. -/
def σBuf (k : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (gh 200 0 (k / 2) (k % 2) t, .load 4 (40 + 8 * t) 8)

/-- Half-row `k` zero. -/
def σZero (k : Nat) : List (Nat × Sym) := (List.range 4).map fun t => (gh 200 0 (k / 2) (k % 2) t, .lit 0)

/-- The region of row `j`'s first half at lane `c`: the source's with a source. -/
def ldReg (s : Bool) (j : Nat) : Nat := (if s then 22 else 14) + j

/-- Row `j`'s first half loaded whole. -/
def σWhole (s : Bool) (j : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (gh 200 0 j 0 t, .load (ldReg s j) (8 * t) 8)

/-- **The loads after the `memcpy` of half-row `k`**: `k` from the buffer, with `r < 4` the next half zero, with `r > 4`
the next row's first half loaded whole. -/
def σLd (s : Bool) (k : Nat) : List (Nat × Sym) :=
  σBuf k ++ if k % 2 = 0 then σZero (k + 1) else if k = 15 then [] else σWhole s (k / 2 + 1)

/-- **The whole loads with `r = 4`**: the second halves zero. -/
def σWE (s : Bool) : List (Nat × Sym) := (List.range 8).flatMap fun j => σWhole s j ++ σZero (2 * j + 1)

/-- **Into the stores**: `r` and `min(r, 4)` as the code computes them, in R15 and RBX (the same values as `σ367`'s). -/
def rS' : Sym := .ite (.not (.cmp .ult .W64 nnS (.var 76))) rS (.lit 0)
def σS : List (Nat × Sym) := [(116, rS'), (117, .ite (.cmp .ult .W64 rS' (.lit 4)) rS' (.lit 4))]

/-- **The group's end**: every lane done. -/
def σEnd : List (Nat × Sym) := [(76, nnS)]

/-- The leaves' writes: the frame; the buffer `memcpy` writes. -/
def frL : List (Nat × Nat × Nat) := [(4, 0, 1384)]
def bufL : List (Nat × Nat × Nat) := [(4, 40, 72)]

/-! ## The cut lists -/

/-- The directives after the tail's `memcpy` calls. -/
def tlRets : List Nat := (List.range 16).flatMap fun k => [retL true k, retL false k, retS k]

/-- Where the code takes a second half whole, `r - 4 > 3`: no lane count of the tail reaches these. As cuts they keep a
walk's leaves few: past them every row would double its paths. -/
def wideL : List Nat :=
  [1025, 1055, 1124, 1192, 1260, 1332, 1405, 1478, 1549, 1601, 1663, 1722, 1788, 1850, 1912, 1975, 2504, 2566, 2625,
    2685, 2745, 2803, 2858, 2910]

/-- **A walk's cut list**: the closure's cuts, the tail's, the paths `wideL` of no lane count, and the `memcpy` calls
but the walk's own, back at `live`. -/
def cutsFor (live : Nat) : List Nat :=
  cuts ++ [406, 998] ++ wideL ++ (List.range 12).map (fun q => (stg q).i) ++ tlRets ++
    (tlRets.filter (· != live)).map (· - 1)

/-! ## The readings -/

/-- **The readings at the tail's head** with `r` lanes left: `n` is `c + r`, the source's row zero without a source. -/
def tB (s : Bool) (r : Nat) : Nat → Option Aff
  | 47 => some (true, r) | 76 => some (true, 0) | 59 => if s then none else some (false, 0)
  | _ => none

/-- **The tail's readings**: also its ghosts. -/
def tA (s : Bool) (r : Nat) : Nat → Option Aff
  | 110 => some (false, r) | 111 => some (false, 8 * min r 4) | 112 => some (false, r - 4)
  | 113 => some (false, 8 * min (r - 4) 4) | 114 => some (true, 4 + min (r - 4) 4)
  | 115 => some (true, min r 4) | 116 => some (false, r) | 117 => some (false, min r 4)
  | j => tB s r j

/-- The ghosts known nonzero: the source's row, with a source. -/
def nzOf (s : Bool) : List Nat := if s then [59] else []

/-- **A leaf no lane count `r ∈ R` reaches.** -/
def Dead (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (tA s r) (nzOf s) cs

/-- **A leaf of the tail's head no lane count `r ∈ R` reaches.** -/
def Dead0 (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (tB s r) (nzOf s) cs

/-- The ghosts the tail reads. -/
def tD : List Nat := [47, 59, 76, 110, 111, 112, 113, 114, 115, 116, 117]

/-! ## The twiddles' tests -/

/-- The code's test that twiddle `k` is zero: `t0`, `a`, `d = a`, `c`, `e0 = c`, `e1 = c`, `c + e0 = e1`. -/
def tstS : Nat → SBool
  | 0 => .cmp .eq .W64 (.bin .and .W64 (.var 30) (.var 30)) (.lit 0)
  | 1 => .cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)
  | 2 => .cmp .eq .W64 (.var 50) (.var 31)
  | 3 => .cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)
  | 4 => .cmp .eq .W64 (.var 51) (.var 32)
  | 5 => .cmp .eq .W64 (.var 52) (.var 32)
  | _ => .cmp .eq .W64 ce0S (.var 52)

/-- **A leaf's tests found twiddle `k` zero.** -/
def zTest (k : Nat) (cs : List (SBool × Bool)) : Bool :=
  decide (k < 7) && cs.any fun q => q == (tstS k, true) || q == (.not (tstS k), false)

/-- Every twiddle multiplied but those of `sk`. -/
def fk (sk : List Nat) (k : Nat) : Bool := !sk.contains k

end

end ProverAsm.Commit.X64.RunLayers.Oct
