module

public import ProverAsm.Prove.Exec.G6.Base
public import ProverAsm.Prove.Exec.G6.Refute
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `cpu::prove_execution`, piece G6b: `r_pi`, its `eq` table and the Keccak output claim's weights

From `.LBB325_870` (directive 5436, assembly line 105806) to `.LBB325_905` (5841, line 106217): the seven words of
`r_pi` (`sample_vec(7)` inlined: each the `ProverState`'s waiting sample at `968(%rsp)` when its first word is `1`,
else `FiatShamirState::duplex(480, 960)`) into a block of `168` bytes, `eq_table(r_pi)` into the `Vec` at
`1344(%rsp)`, the block freed; the clone of table `5`'s first column `Vec` (`__rust_alloc`, `memcpy`); the output
words' weights (`weights_of(output_word_windows, eq[0..36], 1600)` on a copy of the first `864` bytes) and their
inner product with table `5`'s claims `43..79` (the loop at `.LBB325_900`, 36 rounds); the input words' weights
(`weights_of(input_word_windows, eq[48..75], 4096)` on a copy); the `eq` table freed.

| directive | callee | back at |
| --- | --- | --- |
| 5442 | `malloc(168)` | 5443 |
| 5462 … 5573 | `duplex(480, 960)`, seven times at most | 5463, 5482, 5501, 5520, 5539, 5558, 5574 |
| 5582 | `eq_table(1344, r_pi, 7)` | 5583 |
| 5584 | `free`, `r_pi`'s block | 5585 |
| 5610 | `__rust_alloc(24 n, 8)`, the clone | 5611 |
| 5617 | `memcpy` into it | 5618 |
| 5624 | `malloc(864)` | 5625 |
| 5689 | `weights_of(480, output_word_windows, copy, 36, 1600)` | 5690 |
| 5696 | `free`, the copy | 5697 |
| 5759 | `malloc(648)` | 5760 |
| 5812 | `weights_of(480, input_word_windows, copy, 27, 4096)` | 5813 |
| 5817 | `free`, the copy | 5818 |
| 5840 | `free`, the `eq` table | 5841 |

The stop cuts: the panics `panic_bounds_check` (7915: fewer than six tables), `slice_index_fail` (7416 to 7433: an
`eq` table or claims too short); `handle_error` after a failed allocation (7920, 7941, 7925, 7930).

Regions past the base: `15` the table claims (ghost `41`, born, at `824(%rsp)`); then `16` `r_pi`'s block (ghost `40`,
`168` bytes) up to 5574; from 5583 `16` the `eq` table (ghost `42`, the `1800` bytes read, at `1352(%rsp)`), `17` table
`5`'s claims (ghost `47`, `1896` bytes) up to the loop, `18` (`17` after the loop) a copy (ghosts `48`, `57`). Ghosts:
`43` the clone's block, `44` the column's buffer, `45` its bytes, `46` its length, `49` the output weights' length,
`50` the loop's offset, `51` and `52`, `53` the inner product's limbs (R13 and XMM9), `56` the second copy before its
test, `58` to `60` the input weights' `Vec`.
-/

namespace ProverAsm.Prove.Exec.G6.Sample

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The jumps G6b's walks take (`jumpTable code` restricted to directives `5436` to `5841` and the stops). -/
def jt : List (Nat × Nat) :=
  [(5439, 7915), (5444, 7920), (5450, 5459), (5458, 5478), (5469, 5478), (5477, 5497), (5488, 5497),
    (5496, 5516), (5507, 5516), (5515, 5535), (5526, 5535), (5534, 5554), (5545, 5554), (5553, 5570),
    (5564, 5570), (5569, 5574), (5589, 7416), (5591, 7419), (5594, 7424), (5597, 7428), (5600, 7433),
    (5604, 5619), (5612, 7941), (5618, 5622), (5627, 7925), (5756, 5701), (5761, 7930), (5838, 5841)]

/-- The table claims, at `824(%rsp)`. -/
def tcR : List (Nat × Nat) := [(41, 288)]

def tcW : List Write := [⟨0, 832, 8, .ptr 15 0⟩]

/-- The `eq` table, at `1352(%rsp)`. -/
def eqR : List (Nat × Nat) := tcR ++ [(42, 1800)]

def eqW : List Write := tcW ++ [⟨0, 1360, 8, .ptr 16 0⟩]

/-- Table `5`'s claims. -/
def clR : List (Nat × Nat) := eqR ++ [(47, 1896)]

def c5436 : Cut2 := mk 5436 [] tcR tcW (born := [15]) (ret := 5443)

def c5443 : Cut2 := mk 5443 [(.rax, .var 40), (.rbx, .ptr 15 0)] tcR tcW (born := [15])

/-- `r_pi`'s block, from the null test on. -/
def piR : List (Nat × Nat) := tcR ++ [(40, 168)]

def c5445 : Cut2 := mk 5445 [(.rax, .ptr 16 0), (.rbx, .ptr 15 0)] piR tcW (born := [15, 16])

/-- **A word of `r_pi`** (5463 to 5574, after a `duplex`): R15 the block, R14 the waiting sample. -/
def cS (i ret : Nat) : Cut2 :=
  mk i [(.r15, .ptr 16 0), (.r14, .ptr 0 976), (.rbx, .ptr 15 0)] piR tcW (born := [15, 16]) (ret := ret)

/-- **`eq_table`'s return**: R15 `r_pi`'s block (ghost `40`) for `free`. -/
def c5583 : Cut2 := mk 5583 [(.r15, .var 40), (.rbx, .ptr 15 0)] eqR eqW (born := [15, 16]) (ret := 5585)

def c5585 : Cut2 := mk 5585 [(.rbx, .ptr 15 0)] eqR eqW (born := [15, 16]) (ret := 5611)

/-- **`__rust_alloc`'s return** (the clone): R14 the column's buffer, RBX its bytes, RBP its length. -/
def c5611 : Cut2 :=
  mk 5611 [(.rax, .var 43), (.r15, .ptr 16 0), (.r12, .ptr 17 0), (.r14, .var 44), (.rbx, .var 45),
    (.rbp, .var 46)] clR eqW (born := [15, 16, 17]) (ret := 5618)

def c5618 : Cut2 :=
  mk 5618 [(.r15, .ptr 16 0), (.r12, .ptr 17 0), (.rbp, .var 46)] clR eqW (born := [15, 16, 17]) (ret := 5625)

def c5625 : Cut2 :=
  mk 5625 [(.rax, .var 48), (.r15, .ptr 16 0), (.r12, .ptr 17 0), (.rbp, .var 46)] clR eqW (born := [15, 16, 17])

/-- **The first copy** (`864` bytes, region `18`). -/
def c5628 : Cut2 :=
  mk 5628 [(.rax, .ptr 18 0), (.r15, .ptr 16 0), (.r12, .ptr 17 0)] (clR ++ [(48, 864)]) eqW
    (born := [15, 16, 17, 18]) (ret := 5690)

def c5690 : Cut2 :=
  mk 5690 [(.rbx, .var 48), (.r15, .ptr 16 0), (.r12, .ptr 17 0)] clR eqW (born := [15, 16, 17]) (ret := 5697)

def c5697 : Cut2 :=
  mk 5697 [(.r15, .ptr 16 0), (.r12, .ptr 17 0), (.r14, .var 49)] clR eqW (born := [15, 16, 17])

/-- **The inner product's loop** (`.LBB325_900`, 5701): RAX the offset (below `841`), R13 and XMM9 the sum, XMM8
`.LCPI325_8`. -/
def c5701 : Cut2 :=
  mk 5701 [(.r15, .ptr 16 0), (.r12, .ptr 17 0), (.r14, .var 49), (.rax, .var 50), (.r13, .var 51)] clR eqW
    (born := [15, 16, 17]) (ret := 5760) (bounds := [(.var 50, 841)])
    (vregs := [(.mm9, [.var 52, .var 53]), (.mm8, lcpiWords.map .lit)])

def c5760 : Cut2 :=
  mk 5760 [(.rax, .var 56), (.r15, .ptr 16 0), (.r13, .var 51), (.r14, .var 49)] eqR eqW (born := [15, 16])

/-- **The second copy** (`648` bytes, region `17`). -/
def c5762 : Cut2 :=
  mk 5762 [(.rax, .ptr 17 0), (.r15, .ptr 16 0), (.r13, .var 51), (.r14, .var 49)] (eqR ++ [(57, 648)]) eqW
    (born := [15, 16, 17]) (ret := 5813)

def c5813 : Cut2 := mk 5813 [(.rbx, .var 57), (.r15, .ptr 16 0), (.r13, .var 51)] eqR eqW (born := [15, 16]) (ret := 5818)

def c5818 : Cut2 :=
  mk 5818 [(.r15, .ptr 16 0), (.r13, .var 51), (.rbp, .var 58), (.r14, .var 59), (.r12, .var 60)] eqR eqW
    (born := [15, 16])

/-- **The `eq` table's `free`** (5839): R15 its block (ghost `42`). -/
def c5839 : Cut2 := mk 5839 [(.r15, .var 42)] tcR tcW (born := [15]) (ret := 5841)

/-- **`.LBB325_905`** (5841): G6b's exit. -/
def c5841 : Cut2 := mk 5841 [] tcR tcW (born := [15])

def stops : List Nat := [7915, 7920, 7416, 7419, 7424, 7428, 7433, 7941, 7925, 7930]

def cuts : List Nat :=
  [5443, 5445, 5463, 5482, 5501, 5520, 5539, 5558, 5574, 5583, 5585, 5611, 5618, 5625, 5628, 5690, 5697, 5701,
    5760, 5762, 5813, 5818, 5839, 5841] ++ stops

/-! ## The walks -/

sym_walk w5436 := run code jt cuts c5436.i c5436.S
sym_walk w5443 := run code jt cuts c5443.i c5443.S
sym_walk w5445 := run code jt cuts c5445.i c5445.S
sym_walk w5463 := run code jt cuts (cS 5463 0).i (cS 5463 0).S
sym_walk w5482 := run code jt cuts (cS 5482 0).i (cS 5482 0).S
sym_walk w5501 := run code jt cuts (cS 5501 0).i (cS 5501 0).S
sym_walk w5520 := run code jt cuts (cS 5520 0).i (cS 5520 0).S
sym_walk w5539 := run code jt cuts (cS 5539 0).i (cS 5539 0).S
sym_walk w5558 := run code jt cuts (cS 5558 0).i (cS 5558 0).S
sym_walk w5574 := run code jt cuts (cS 5574 0).i (cS 5574 0).S
sym_walk w5583 := run code jt cuts c5583.i c5583.S
sym_walk w5585 := run code jt cuts c5585.i c5585.S
sym_walk w5611 := run code jt cuts c5611.i c5611.S
sym_walk w5618 := run code jt cuts c5618.i c5618.S
sym_walk w5625 := run code jt cuts c5625.i c5625.S
sym_walk w5628 := run code jt cuts c5628.i c5628.S
sym_walk w5690 := run code jt cuts c5690.i c5690.S
sym_walk w5697 := run code jt cuts c5697.i c5697.S
sym_walk w5701 := run code jt cuts c5701.i c5701.S
sym_walk w5760 := run code jt cuts c5760.i c5760.S
sym_walk w5762 := run code jt cuts c5762.i c5762.S
sym_walk w5813 := run code jt cuts c5813.i c5813.S
sym_walk w5818 := run code jt cuts c5818.i c5818.S
sym_walk w5839 := run code jt cuts c5839.i c5839.S

/-! ## The edge checks

Each walk's leaves against their cuts, by the kernel, in this module (a leaf's stop picks its target).
`duplex` writes its output (`480..504`) and the `ProverState` (`960..1248`); `eq_table` the `Vec` at `1344`;
`weights_of` the `Vec` at `480`; the allocators, `memcpy` and `free` none of the regions. -/

def duplexW : List (Nat × Nat × Nat) := [(0, 488, 512), (0, 968, 1256)]

def vecW (o : Nat) : List (Nat × Nat × Nat) := [(0, o + 8, o + 32)]

/-- The two `duplex` cuts a word's walk may call (back at `i + 19` or `i + 38`). -/
theorem w5436_ok : (leavesOf w5436).all (fun lf => match lf.stop with
    | .at 7915 => edgeOk2 [] c5436 (stopCut 7915) 15 lf.S c5436.dirty
    | .call _ 5443 => callOk2 [] [(.rax, 40)] [] c5436 c5443 16 lf.S c5436.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5443_ok : (leavesOf w5443).all (fun lf => match lf.stop with
    | .at 7920 => edgeOk2 [] c5443 (stopCut 7920) 15 lf.S c5443.dirty
    | .at 5445 => edgeOk2 [] c5443 c5445 16 lf.S c5443.dirty
    | _ => false) = true := by
  decide +kernel

theorem w5445_ok : (leavesOf w5445).all (fun lf => match lf.stop with
    | .call _ 5463 => callOk2 [] [] [] c5445 (cS 5463 0) 17 lf.S c5445.dirty duplexW []
    | .call _ 5482 => callOk2 [] [] [] c5445 (cS 5482 0) 17 lf.S c5445.dirty duplexW []
    | _ => false) = true := by
  decide +kernel

/-- From a word's cut at `i`: `duplex` back at `j` or `j'`. -/
def wordOk (lv : List Leaf) (i j j' : Nat) : Bool :=
  lv.all fun lf => match lf.stop with
    | .call _ k => (k == j || k == j') &&
        callOk2 [] [] [] (cS i 0) (cS k 0) 17 lf.S (cS i 0).dirty duplexW []
    | _ => false

theorem w5463_ok : wordOk (leavesOf w5463) 5463 5482 5501 = true := by decide +kernel
theorem w5482_ok : wordOk (leavesOf w5482) 5482 5501 5520 = true := by decide +kernel
theorem w5501_ok : wordOk (leavesOf w5501) 5501 5520 5539 = true := by decide +kernel
theorem w5520_ok : wordOk (leavesOf w5520) 5520 5539 5558 = true := by decide +kernel
theorem w5539_ok : wordOk (leavesOf w5539) 5539 5558 5574 = true := by decide +kernel

/-- The last word: `duplex` back at `.LBB325_887`, or the waiting sample straight there. -/
theorem w5558_ok : (leavesOf w5558).all (fun lf => match lf.stop with
    | .call _ 5574 => callOk2 [] [] [] (cS 5558 0) (cS 5574 0) 17 lf.S (cS 5558 0).dirty duplexW []
    | .at 5574 => edgeOk2 [] (cS 5558 0) (cS 5574 0) 17 lf.S (cS 5558 0).dirty
    | _ => false) = true := by
  decide +kernel

/-- **`eq_table`**: its `Vec`'s buffer at `1352` a new region (memory result, ghost `42`). -/
theorem w5574_ok : (leavesOf w5574).all (fun lf => match lf.stop with
    | .call _ 5583 => callOk2 [(40, .ptr 16 0)] [] [(0, 1360, 42)] (cS 5574 0) c5583 16 lf.S (cS 5574 0).dirty
        (vecW 1344) []
    | _ => false) = true := by
  decide +kernel

theorem w5583_ok : (leavesOf w5583).all (fun lf => match lf.stop with
    | .call _ 5585 => callOk2 [] [] [] c5583 c5585 17 lf.S c5583.dirty [] []
    | _ => false) = true := by
  decide +kernel

/-- Table `5`'s claims' values (`272` in the table claims, its length at `280`) and its point's `Vec` (`248`, `256`). -/
def clIn : List (Nat × Sym) :=
  [(44, .load 15 248 8), (45, .bin .mul .W64 (.load 15 256 8) (.lit 24)), (46, .load 15 256 8),
    (47, .load 15 272 8)]

theorem w5585_ok : (leavesOf w5585).all (fun lf => match lf.stop with
    | .at i => (i == 7416 || i == 7419 || i == 7424 || i == 7428 || i == 7433) &&
        edgeOk2 [] c5585 (stopCut i) 15 lf.S c5585.dirty
    | .call _ 5611 => callOk2 clIn [(.rax, 43)] [] c5585 c5611 17 lf.S c5585.dirty [] []
    | .call _ 5625 => callOk2 [(46, .load 15 256 8), (47, .load 15 272 8)] [(.rax, 48)] [] c5585 c5625 17 lf.S
        c5585.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5611_ok : (leavesOf w5611).all (fun lf => match lf.stop with
    | .at 7941 => edgeOk2 [] c5611 (stopCut 7941) 15 lf.S c5611.dirty
    | .call _ 5618 => callOk2 [] [] [] c5611 c5618 18 lf.S c5611.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5618_ok : (leavesOf w5618).all (fun lf => match lf.stop with
    | .call _ 5625 => callOk2 [] [(.rax, 48)] [] c5618 c5625 18 lf.S c5618.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5625_ok : (leavesOf w5625).all (fun lf => match lf.stop with
    | .at 7925 => edgeOk2 [] c5625 (stopCut 7925) 15 lf.S c5625.dirty
    | .at 5628 => edgeOk2 [] c5625 c5628 18 lf.S c5625.dirty
    | _ => false) = true := by
  decide +kernel

theorem w5628_ok : (leavesOf w5628).all (fun lf => match lf.stop with
    | .call _ 5690 => callOk2 [(48, .ptr 18 0)] [] [] c5628 c5690 18 lf.S c5628.dirty (vecW 480) []
    | _ => false) = true := by
  decide +kernel

theorem w5690_ok : (leavesOf w5690).all (fun lf => match lf.stop with
    | .call _ 5697 => callOk2 [(49, .load 0 504 8)] [] [] c5690 c5697 18 lf.S c5690.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5697_ok : (leavesOf w5697).all (fun lf => match lf.stop with
    | .at 5701 => edgeOk2 [(50, .lit 0), (51, .lit 0), (52, .lit 0), (53, .lit 0)] c5697 c5701 18 lf.S
        c5697.dirty
    | _ => false) = true := by
  decide +kernel

/-- The loop's next round: the offset `24` on, the sum the leaf's. -/
def nextSum (S : SState) : List (Nat × Sym) :=
  [(50, .bin .add .W64 (.var 50) (.lit 24)), (51, regOf S .r13), (52, laneOf S .mm9 0), (53, laneOf S .mm9 1)]

theorem w5701_ok : (leavesOf w5701).all (fun lf => match lf.stop with
    | .at 5701 => edgeOk2 (nextSum lf.S) c5701 c5701 18 lf.S c5701.dirty
    | .call _ 5760 => callOk2 [(51, regOf lf.S .r13)] [(.rax, 56)] [] c5701 c5760 17 lf.S c5701.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5760_ok : (leavesOf w5760).all (fun lf => match lf.stop with
    | .at 7930 => edgeOk2 [] c5760 (stopCut 7930) 15 lf.S c5760.dirty
    | .at 5762 => edgeOk2 [(57, .var 56)] c5760 c5762 17 lf.S c5760.dirty
    | _ => false) = true := by
  decide +kernel

theorem w5762_ok : (leavesOf w5762).all (fun lf => match lf.stop with
    | .call _ 5813 => callOk2 [(57, .ptr 17 0)] [] [] c5762 c5813 17 lf.S c5762.dirty (vecW 480) []
    | _ => false) = true := by
  decide +kernel

theorem w5813_ok : (leavesOf w5813).all (fun lf => match lf.stop with
    | .call _ 5818 => callOk2 [(58, .load 0 488 8), (59, .load 0 496 8), (60, .load 0 504 8)] [] [] c5813 c5818 17
        lf.S c5813.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w5818_ok : (leavesOf w5818).all (fun lf => match lf.stop with
    | .at 5841 => edgeOk2 [] c5818 c5841 16 lf.S c5818.dirty
    | .at 5839 => edgeOk2 [(42, .ptr 16 0)] c5818 c5839 16 lf.S c5818.dirty
    | _ => false) = true := by
  decide +kernel

theorem w5839_ok : (leavesOf w5839).all (fun lf => match lf.stop with
    | .call _ 5841 => callOk2 [] [] [] c5839 c5841 16 lf.S c5839.dirty [] []
    | _ => false) = true := by
  decide +kernel


/-! ## The internal panics refuted (decision 14 (c))

Under the facts the composition proves at the walk's cut (`Facts.dead`): `panic_bounds_check` at 7915 needs fewer
than six table claims (the `Vec` at `824(%rsp)`, `TablePost`: six); `slice_index_fail` at 7416 to 7433 needs the
`eq` table (`1352(%rsp)`, `2^KECCAK_WORD_BITS = 128` weights) below `75` or the `KECCAK` table's claim's values
(`280` of the claims) below `79`. -/

/-- At 5436: the table claims' length (word `2` of the `Vec` at `824(%rsp)`) is `6`. -/
def f5436 : Facts := { iv := [(.load 0 840 8, 6, 6)] }

theorem dead5436 : f5436.deadIn [7915] (leavesOf w5436) = true := by decide +kernel

/-- At 5585: the `eq` table has at least `75` weights, the `KECCAK` table's claim at least `79` values. -/
def f5585 : Facts := { iv := [(.load 0 1368 8, 75, 18446744073709551615), (.load 15 280 8, 79, 18446744073709551615)] }

theorem dead5585 : f5585.deadIn [7416, 7419, 7424, 7428, 7433] (leavesOf w5585) = true := by decide +kernel

end

end ProverAsm.Prove.Exec.G6.Sample
