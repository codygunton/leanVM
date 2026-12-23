module

public import ProverAsm.Bus.X64.Balance.Build.Cuts
public import ProverAsm.Bus.X64.Balance.Build.LevChk
public import ProverAsm.Bus.X64.Balance.Samples
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Build.Cuts
public meta import ProverAsm.Bus.X64.Balance.Build.LevChk
public meta import ProverAsm.Bus.X64.Balance.Samples
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance` from `count_weights` to the shapes (776 to 1584): the walks

The walk from each cut of this part to the cuts it reaches (`cutsC`), and what their leaves are (`walkB`): an edge,
a panic, or a call returning to a cut (`malloc`, `memcpy`, `push_terms`, `grow_one`, `__rust_alloc`). `push_terms`
writes the terms' `Vec` at `1392(%rsp)` and the constant at `2080(%rsp)`, `grow_one` the blocks' `Vec` at
`648(%rsp)` (`clim`). The levels' walks (from 1195) are checked by `walkL`.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk wB := run code jumpTargets cutsC cB.i cB.S
sym_walk w779 := run code jumpTargets cutsC c779.i c779.S
sym_walk w781 := run code jumpTargets cutsC c781.i c781.S
sym_walk w871 := run code jumpTargets cutsC c871.i c871.S
sym_walk w880 := run code jumpTargets cutsC c880.i c880.S
sym_walk w888 := run code jumpTargets cutsC c888.i c888.S
sym_walk w889 := run code jumpTargets cutsC c889.i c889.S
sym_walk w915_0 := run code jumpTargets cutsC (c915 0).i (c915 0).S
sym_walk w915_1 := run code jumpTargets cutsC (c915 1).i (c915 1).S
sym_walk w915_2 := run code jumpTargets cutsC (c915 2).i (c915 2).S
sym_walk w955_0 := run code jumpTargets cutsC (c955 0).i (c955 0).S
sym_walk w955_1 := run code jumpTargets cutsC (c955 1).i (c955 1).S
sym_walk w955_2 := run code jumpTargets cutsC (c955 2).i (c955 2).S
sym_walk w1026_0 := run code jumpTargets cutsC (c1026 0).i (c1026 0).S
sym_walk w1026_1 := run code jumpTargets cutsC (c1026 1).i (c1026 1).S
sym_walk w1026_2 := run code jumpTargets cutsC (c1026 2).i (c1026 2).S
sym_walk w1052_0 := run code jumpTargets cutsC (c1052 0).i (c1052 0).S
sym_walk w1052_1 := run code jumpTargets cutsC (c1052 1).i (c1052 1).S
sym_walk w1052_2 := run code jumpTargets cutsC (c1052 2).i (c1052 2).S
sym_walk w1065_0 := run code jumpTargets cutsC (c1065 0).i (c1065 0).S
sym_walk w1065_1 := run code jumpTargets cutsC (c1065 1).i (c1065 1).S
sym_walk w1065_2 := run code jumpTargets cutsC (c1065 2).i (c1065 2).S
sym_walk w1094_0 := run code jumpTargets cutsC (c1094 0).i (c1094 0).S
sym_walk w1094_1 := run code jumpTargets cutsC (c1094 1).i (c1094 1).S
sym_walk w1094_2 := run code jumpTargets cutsC (c1094 2).i (c1094 2).S
sym_walk w1105_0 := run code jumpTargets cutsC (c1105 0).i (c1105 0).S
sym_walk w1105_1 := run code jumpTargets cutsC (c1105 1).i (c1105 1).S
sym_walk w1105_2 := run code jumpTargets cutsC (c1105 2).i (c1105 2).S
sym_walk w1109_0 := run code jumpTargets cutsC (c1109 0).i (c1109 0).S
sym_walk w1109_1 := run code jumpTargets cutsC (c1109 1).i (c1109 1).S
sym_walk w1109_2 := run code jumpTargets cutsC (c1109 2).i (c1109 2).S
sym_walk w1119_0 := run code jumpTargets cutsC (c1119 0).i (c1119 0).S
sym_walk w1119_1 := run code jumpTargets cutsC (c1119 1).i (c1119 1).S
sym_walk w1119_2 := run code jumpTargets cutsC (c1119 2).i (c1119 2).S
sym_walk w1138_0 := run code jumpTargets cutsC (c1138 0).i (c1138 0).S
sym_walk w1138_1 := run code jumpTargets cutsC (c1138 1).i (c1138 1).S
sym_walk w1138_2 := run code jumpTargets cutsC (c1138 2).i (c1138 2).S
sym_walk w1157_0 := run code jumpTargets cutsC (c1157 0).i (c1157 0).S
sym_walk w1157_1 := run code jumpTargets cutsC (c1157 1).i (c1157 1).S
sym_walk w1157_2 := run code jumpTargets cutsC (c1157 2).i (c1157 2).S
sym_walk w1159_0 := run code jumpTargets cutsC (c1159 0).i (c1159 0).S
sym_walk w1159_1 := run code jumpTargets cutsC (c1159 1).i (c1159 1).S
sym_walk w1159_2 := run code jumpTargets cutsC (c1159 2).i (c1159 2).S
sym_walk w1195 := run code jumpTargets cutsC c1195.i c1195.S
sym_walk w1216 := run code jumpTargets cutsC c1216.i c1216.S
sym_walk w1241 := run code jumpTargets cutsC c1241.i c1241.S
sym_walk w1281 := run code jumpTargets cutsC c1281.i c1281.S
sym_walk w1357 := run code jumpTargets cutsC c1357.i c1357.S
sym_walk w1390 := run code jumpTargets cutsC c1390.i c1390.S
sym_walk w1432 := run code jumpTargets cutsC c1432.i c1432.S
sym_walk w1476 := run code jumpTargets cutsC c1476.i c1476.S
sym_walk w1508 := run code jumpTargets cutsC c1508.i c1508.S
sym_walk w1550 := run code jumpTargets cutsC c1550.i c1550.S
sym_walk w1215 := run code jumpTargets cutsC c1215.i c1215.S
sym_walk w1240 := run code jumpTargets cutsC c1240.i c1240.S
sym_walk w1280 := run code jumpTargets cutsC c1280.i c1280.S
sym_walk w1356 := run code jumpTargets cutsC c1356.i c1356.S
sym_walk w1389 := run code jumpTargets cutsC c1389.i c1389.S
sym_walk w1431 := run code jumpTargets cutsC c1431.i c1431.S
sym_walk w1475 := run code jumpTargets cutsC c1475.i c1475.S
sym_walk w1507 := run code jumpTargets cutsC c1507.i c1507.S
sym_walk w1549 := run code jumpTargets cutsC c1549.i c1549.S

/-- `count_weights`' `malloc(384)` from `β`'s draw, back at `c779`. -/
def call776 : CallB := { B := c779, p := 7, res := [(.rax, 31)], args := [(.rdi, .lit 384)] }

/-- The columns' `malloc` from `c781`: `16 (g 25 + g 33)` bytes, back at `c871`. -/
def call781 : CallB :=
  { B := c871, p := 7, res := [(.rax, 31)],
    args := [(.rdi, Sym.bin .shl .W64 (Sym.bin .add .W64 (.var 25) (.var 33)) (.lit 4))] }

/-- The ghosts `vs` a leaf's edge or call (results `ex`) from `A` to `B` gives (`sigmaOf`), each its value. -/
def hasG (A B : Cut2) (ex : List Nat) (vs : List (Nat × Sym)) (lf : Leaf) : Bool :=
  vs.all fun q => sv (sigmaOf A B lf.S ex) q.1 == q.2

/-- The ghosts `PA` reads at the cuts from 871 to 1159, which their walks keep: the tuples' block (frame `600`), the
layouts' words (`1296` to `1384`), the sides' blocks, counts, weights and their counts (`1888 + 64 s`). -/
def keepA : List Nat := 1075 :: (List.range 12).map (1162 + ·) ++
  (List.range 3).flatMap fun s => [1236 + 8 * s, 1237 + 8 * s, 1239 + 8 * s, 1240 + 8 * s]

/-- `keepA`, each ghost kept. -/
def keepV : List (Nat × Sym) := keepA.map fun j => (j, .var j)

/-- The ghosts `count_weights`' cut gets from `β`'s draw: R13 `16`, the bound `2^59 - 1`, the tuples' block and the
layouts' offsets and counts, R12 `w`'s block, RBP and R15 the pull side's count and slice, the frame's count slice
and push count and slice. -/
def wBvs : List (Nat × Sym) :=
  [(34, .var 40), (1008, .lit 576460752303423487), (1075, .var 33), (1163, .var 43), (1164, .var 44),
    (1167, .var 47), (1168, .var 48), (1171, .var 51), (1172, .var 52), (33, .var 79), (32, .var 8), (36, .var 2),
    (1002, .var 9), (1007, .var 3), (1026, .var 4)]

/-- The ghosts the columns' cut gets from `count_weights`' block: the columns and `16`, R13 `16`, the sides' words at
`1888 + 64 s`, the tuples' block and the layouts' words kept. -/
def w781vs : List (Nat × Sym) :=
  [(36, .bin .add .W64 (.var 25) (.var 33)), (34, .var 33), (1236, .var 1026), (1237, .var 1007),
    (1239, .var 32), (1240, .lit 16), (1244, .var 35), (1245, .var 31), (1247, .var 32), (1248, .lit 16),
    (1252, .var 1002), (1253, .var 23), (1255, .ptr 7 0), (1256, .lit 16), (1075, .var 1075), (1163, .var 1163),
    (1164, .var 1164), (1167, .var 1167), (1168, .var 1168), (1171, .var 1171), (1172, .var 1172)]

/-- The leaf writes no region of `X`. -/
def missesR (X : List Nat) (lf : Leaf) : Bool := (limOf lf.S).all fun q => !X.contains q.1

theorem wB_ok : (run code jumpTargets cutsC cB.i cB.S).all (walkB cB
    [.callTo call776]) = true := by
  rw [wB]; decide +kernel

/-- `β`'s draw's walk writes no byte of the `FiatShamirState` (region 7, an entry region of `cB`), and gives
`count_weights`' cut `wBvs`. -/
theorem wB_chk : (run code jumpTargets cutsC cB.i cB.S).all (fun lv => lv.all fun lf => missesR [7] lf &&
    hasG cB c779 [31] wBvs lf) = true := by
  rw [wB]; decide +kernel

theorem w779_ok : (run code jumpTargets cutsC c779.i c779.S).all (walkB c779
    [.stop,
    .edge c781 7 (some [(1400, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36),
      (1401, .label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51")])]) = true := by
  rw [w779]; decide +kernel

theorem w781_ok : (run code jumpTargets cutsC c781.i c781.S).all (walkB c781
    [.callTo call781,
    .stop]) = true := by
  rw [w781]; decide +kernel

/-- The columns' `malloc`'s leaf (the first) writes no region of `F192::ONE` (8), its size checked against the bound
(1008), and gives the next cut `w781vs`. -/
theorem w781_chk : (run code jumpTargets cutsC c781.i c781.S).all (fun lv => (lv.take 1).all fun lf =>
    missesR [8] lf && lf.conds.contains (.or (.cmp .ult .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008))
      (.cmp .eq .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008)), true) &&
    hasG c781 c871 [31] w781vs lf) = true := by
  rw [w781]; decide +kernel

/-- The columns' `memcpy` from `c871`: to the new block (RAX), from `cols` (stack argument 2), `16 cols.len()` bytes;
back at `c880`. -/
def call871 : CallB :=
  { B := c880, p := 7, res := [],
    args := [(.rdi, .var 31), (.rsi, .var 24), (.rdx, .bin .shl .W64 (.var 25) (.lit 4))] }

/-- The publics' `memcpy` from `c880`: past the columns (RBX + R14), from the tuples' block (`600(%rsp)`), `16 · 16`
bytes; back at `c888`. -/
def call880 : CallB :=
  { B := c888, p := 7, res := [],
    args := [(.rdi, .bin .add .W64 (.var 35) (.var 31)), (.rsi, .var 1075), (.rdx, .bin .shl .W64 (.var 34) (.lit 4))] }

theorem w871_ok : (run code jumpTargets cutsC c871.i c871.S).all (walkB c871
    [.stop,
    .callTo call871]) = true := by
  rw [w871]; decide +kernel

/-- The ghosts `c880` gets from `c871`: R14 the columns' bytes, RBX, R13 and R15 kept, `keepV`. -/
def w871vs : List (Nat × Sym) :=
  [(35, .bin .shl .W64 (.var 25) (.lit 4)), (31, .var 31), (34, .var 34), (36, .var 36)] ++ keepV

/-- The columns' `memcpy` leaf (the second) has RAX nonzero and gives `c880` `w871vs`. -/
theorem w871_chk : (run code jumpTargets cutsC c871.i c871.S).all (fun lv => (lv.drop 1).all fun lf =>
    nzIn lf.conds (.var 31) && hasG c871 c880 [] w871vs lf) = true := by
  rw [w871]; decide +kernel

theorem w880_ok : (run code jumpTargets cutsC c880.i c880.S).all (walkB c880
    [.edge c888 7,
    .callTo call880]) = true := by
  rw [w880]; decide +kernel

theorem w880_chk : (run code jumpTargets cutsC c880.i c880.S).all (fun lv => lv.all fun lf =>
    hasG c880 c888 [] keepV lf) = true := by
  rw [w880]; decide +kernel

theorem w888_ok : (run code jumpTargets cutsC c888.i c888.S).all (walkB c888
    [.edge c889 7]) = true := by
  rw [w888]; decide +kernel

theorem w888_chk : (run code jumpTargets cutsC c888.i c888.S).all (fun lv => lv.all fun lf =>
    hasG c888 c889 [] ((1402, .label ".LCPI332_2") :: (1403, .label ".LCPI332_3") :: keepV) lf) = true := by
  rw [w888]; decide +kernel

theorem w889_ok : (run code jumpTargets cutsC c889.i c889.S).all (walkB c889
    [.edge (c915 0) 7]) = true := by
  rw [w889]; decide +kernel

theorem w915_0_ok : (run code jumpTargets cutsC (c915 0).i (c915 0).S).all (walkB (c915 0)
    [.edge (c915 1) 7,
    .edge (c955 0) 7,
    .edge (c1026 0) 7,
    .edge (c1052 0) 7]) = true := by
  rw [w915_0]; decide +kernel

theorem w915_1_ok : (run code jumpTargets cutsC (c915 1).i (c915 1).S).all (walkB (c915 1)
    [.edge (c915 2) 7,
    .edge (c955 1) 7,
    .edge (c1026 1) 7,
    .edge (c1052 1) 7]) = true := by
  rw [w915_1]; decide +kernel

theorem w915_2_ok : (run code jumpTargets cutsC (c915 2).i (c915 2).S).all (walkB (c915 2)
    [.edge c1195 7,
    .edge (c955 2) 7,
    .edge (c1026 2) 7,
    .edge (c1052 2) 7]) = true := by
  rw [w915_2]; decide +kernel

theorem w955_0_ok : (run code jumpTargets cutsC (c955 0).i (c955 0).S).all (walkB (c955 0)
    [.edge (c955 0) 7,
    .edge (c1052 0) 7,
    .edge (c1026 0) 7]) = true := by
  rw [w955_0]; decide +kernel

theorem w955_1_ok : (run code jumpTargets cutsC (c955 1).i (c955 1).S).all (walkB (c955 1)
    [.edge (c955 1) 7,
    .edge (c1052 1) 7,
    .edge (c1026 1) 7]) = true := by
  rw [w955_1]; decide +kernel

theorem w955_2_ok : (run code jumpTargets cutsC (c955 2).i (c955 2).S).all (walkB (c955 2)
    [.edge (c955 2) 7,
    .edge (c1052 2) 7,
    .edge (c1026 2) 7]) = true := by
  rw [w955_2]; decide +kernel

theorem w1026_0_ok : (run code jumpTargets cutsC (c1026 0).i (c1026 0).S).all (walkB (c1026 0)
    [.edge (c1026 0) 7,
    .edge (c1052 0) 7]) = true := by
  rw [w1026_0]; decide +kernel

theorem w1026_1_ok : (run code jumpTargets cutsC (c1026 1).i (c1026 1).S).all (walkB (c1026 1)
    [.edge (c1026 1) 7,
    .edge (c1052 1) 7]) = true := by
  rw [w1026_1]; decide +kernel

theorem w1026_2_ok : (run code jumpTargets cutsC (c1026 2).i (c1026 2).S).all (walkB (c1026 2)
    [.edge (c1026 2) 7,
    .edge (c1052 2) 7]) = true := by
  rw [w1026_2]; decide +kernel

theorem w1052_0_ok : (run code jumpTargets cutsC (c1052 0).i (c1052 0).S).all (walkB (c1052 0)
    [.edge (c1052 0) 7,
    .edge (c1065 0) 7]) = true := by
  rw [w1052_0]; decide +kernel

theorem w1052_1_ok : (run code jumpTargets cutsC (c1052 1).i (c1052 1).S).all (walkB (c1052 1)
    [.edge (c1052 1) 7,
    .edge (c1065 1) 7]) = true := by
  rw [w1052_1]; decide +kernel

theorem w1052_2_ok : (run code jumpTargets cutsC (c1052 2).i (c1052 2).S).all (walkB (c1052 2)
    [.edge (c1052 2) 7,
    .edge (c1065 2) 7]) = true := by
  rw [w1052_2]; decide +kernel

theorem w1065_0_ok : (run code jumpTargets cutsC (c1065 0).i (c1065 0).S).all (walkB (c1065 0)
    [.stop,
    .stop,
    .stop,
    .stop,
    .edge (c1138 0) 8,
    .callTo { B := (c1094 0), p := 8, res := [(.rax, 31)] }]) = true := by
  rw [w1065_0]; decide +kernel

theorem w1065_1_ok : (run code jumpTargets cutsC (c1065 1).i (c1065 1).S).all (walkB (c1065 1)
    [.stop,
    .stop,
    .stop,
    .stop,
    .edge (c1138 1) 8,
    .callTo { B := (c1094 1), p := 8, res := [(.rax, 31)] }]) = true := by
  rw [w1065_1]; decide +kernel

theorem w1065_2_ok : (run code jumpTargets cutsC (c1065 2).i (c1065 2).S).all (walkB (c1065 2)
    [.stop,
    .stop,
    .stop,
    .stop,
    .edge (c1138 2) 8,
    .callTo { B := (c1094 2), p := 8, res := [(.rax, 31)] }]) = true := by
  rw [w1065_2]; decide +kernel

theorem w1094_0_ok : (run code jumpTargets cutsC (c1094 0).i (c1094 0).S).all (walkB (c1094 0)
    [.stop,
    .edge (c1105 0) 7]) = true := by
  rw [w1094_0]; decide +kernel

theorem w1094_1_ok : (run code jumpTargets cutsC (c1094 1).i (c1094 1).S).all (walkB (c1094 1)
    [.stop,
    .edge (c1105 1) 7]) = true := by
  rw [w1094_1]; decide +kernel

theorem w1094_2_ok : (run code jumpTargets cutsC (c1094 2).i (c1094 2).S).all (walkB (c1094 2)
    [.stop,
    .edge (c1105 2) 7]) = true := by
  rw [w1094_2]; decide +kernel

theorem w1105_0_ok : (run code jumpTargets cutsC (c1105 0).i (c1105 0).S).all (walkB (c1105 0)
    [.stop,
    .edge (c1109 0) 7]) = true := by
  rw [w1105_0]; decide +kernel

theorem w1105_1_ok : (run code jumpTargets cutsC (c1105 1).i (c1105 1).S).all (walkB (c1105 1)
    [.stop,
    .edge (c1109 1) 7]) = true := by
  rw [w1105_1]; decide +kernel

theorem w1105_2_ok : (run code jumpTargets cutsC (c1105 2).i (c1105 2).S).all (walkB (c1105 2)
    [.stop,
    .edge (c1109 2) 7]) = true := by
  rw [w1105_2]; decide +kernel

theorem w1109_0_ok : (run code jumpTargets cutsC (c1109 0).i (c1109 0).S).all (walkB (c1109 0)
    [.callTo { B := (c1119 0), p := 7, res := [], clim := [(0, 1400, 1424), (0, 2088, 2112)] }]) = true := by
  rw [w1109_0]; decide +kernel

theorem w1109_1_ok : (run code jumpTargets cutsC (c1109 1).i (c1109 1).S).all (walkB (c1109 1)
    [.callTo { B := (c1119 1), p := 7, res := [], clim := [(0, 1400, 1424), (0, 2088, 2112)] }]) = true := by
  rw [w1109_1]; decide +kernel

theorem w1109_2_ok : (run code jumpTargets cutsC (c1109 2).i (c1109 2).S).all (walkB (c1109 2)
    [.callTo { B := (c1119 2), p := 7, res := [], clim := [(0, 1400, 1424), (0, 2088, 2112)] }]) = true := by
  rw [w1109_2]; decide +kernel

theorem w1119_0_ok : (run code jumpTargets cutsC (c1119 0).i (c1119 0).S).all (walkB (c1119 0)
    [.edge (c1105 0) 7,
    .edge (c1138 0) 7,
    .stop]) = true := by
  rw [w1119_0]; decide +kernel

theorem w1119_1_ok : (run code jumpTargets cutsC (c1119 1).i (c1119 1).S).all (walkB (c1119 1)
    [.edge (c1105 1) 7,
    .edge (c1138 1) 7,
    .stop]) = true := by
  rw [w1119_1]; decide +kernel

theorem w1119_2_ok : (run code jumpTargets cutsC (c1119 2).i (c1119 2).S).all (walkB (c1119 2)
    [.edge (c1105 2) 7,
    .edge (c1138 2) 7,
    .stop]) = true := by
  rw [w1119_2]; decide +kernel

theorem w1138_0_ok : (run code jumpTargets cutsC (c1138 0).i (c1138 0).S).all (walkB (c1138 0)
    [.edge (c1159 0) 7,
    .callTo { B := (c1157 0), p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }]) = true := by
  rw [w1138_0]; decide +kernel

theorem w1138_1_ok : (run code jumpTargets cutsC (c1138 1).i (c1138 1).S).all (walkB (c1138 1)
    [.edge (c1159 1) 7,
    .callTo { B := (c1157 1), p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }]) = true := by
  rw [w1138_1]; decide +kernel

theorem w1138_2_ok : (run code jumpTargets cutsC (c1138 2).i (c1138 2).S).all (walkB (c1138 2)
    [.edge (c1159 2) 7,
    .callTo { B := (c1157 2), p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }]) = true := by
  rw [w1138_2]; decide +kernel

theorem w1157_0_ok : (run code jumpTargets cutsC (c1157 0).i (c1157 0).S).all (walkB (c1157 0)
    [.edge (c1159 0) 7]) = true := by
  rw [w1157_0]; decide +kernel

theorem w1157_1_ok : (run code jumpTargets cutsC (c1157 1).i (c1157 1).S).all (walkB (c1157 1)
    [.edge (c1159 1) 7]) = true := by
  rw [w1157_1]; decide +kernel

theorem w1157_2_ok : (run code jumpTargets cutsC (c1157 2).i (c1157 2).S).all (walkB (c1157 2)
    [.edge (c1159 2) 7]) = true := by
  rw [w1157_2]; decide +kernel

theorem w1159_0_ok : (run code jumpTargets cutsC (c1159 0).i (c1159 0).S).all (walkB (c1159 0)
    [.edge (c1065 0) 7,
    .edge (c915 1) 7]) = true := by
  rw [w1159_0]; decide +kernel

theorem w1159_1_ok : (run code jumpTargets cutsC (c1159 1).i (c1159 1).S).all (walkB (c1159 1)
    [.edge (c1065 1) 7,
    .edge (c915 2) 7]) = true := by
  rw [w1159_1]; decide +kernel

theorem w1159_2_ok : (run code jumpTargets cutsC (c1159 2).i (c1159 2).S).all (walkB (c1159 2)
    [.edge (c1065 2) 7,
    .edge c1195 7]) = true := by
  rw [w1159_2]; decide +kernel

theorem w1195_ok : (run code jumpTargets cutsC c1195.i c1195.S).all (walkL c1195 none
    [.stop,
    .stop,
    .stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .go 11,
    .stop,
    .go 9,
    .go 7,
    .stop,
    .go 5,
    .stop,
    .go 3,
    .go 1,
    .stop]) = true := by
  rw [w1195]; decide +kernel

theorem w1216_ok : (run code jumpTargets cutsC c1216.i c1216.S).all (walkL c1216 none
    [.stop,
    .stop,
    .stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .go 11,
    .stop,
    .go 9,
    .go 7,
    .stop,
    .go 5,
    .stop,
    .go 3,
    .stop]) = true := by
  rw [w1216]; decide +kernel

theorem w1241_ok : (run code jumpTargets cutsC c1241.i c1241.S).all (walkL c1241 none
    [.stop,
    .stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .go 11,
    .stop,
    .go 9,
    .go 7,
    .stop,
    .go 5,
    .stop,
    .stop]) = true := by
  rw [w1241]; decide +kernel

theorem w1281_ok : (run code jumpTargets cutsC c1281.i c1281.S).all (walkL c1281 none
    [.stop,
    .stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .go 11,
    .stop,
    .go 9,
    .go 7,
    .stop,
    .stop]) = true := by
  rw [w1281]; decide +kernel

theorem w1357_ok : (run code jumpTargets cutsC c1357.i c1357.S).all (walkL c1357 none
    [.stop,
    .stop,
    .stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .go 11,
    .stop,
    .go 9]) = true := by
  rw [w1357]; decide +kernel

theorem w1390_ok : (run code jumpTargets cutsC c1390.i c1390.S).all (walkL c1390 none
    [.stop,
    .stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .go 11,
    .stop]) = true := by
  rw [w1390]; decide +kernel

theorem w1432_ok : (run code jumpTargets cutsC c1432.i c1432.S).all (walkL c1432 none
    [.stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .go 13,
    .stop,
    .stop]) = true := by
  rw [w1432]; decide +kernel

theorem w1476_ok : (run code jumpTargets cutsC c1476.i c1476.S).all (walkL c1476 none
    [.stop,
    .scan,
    .go 17,
    .stop,
    .go 15,
    .stop]) = true := by
  rw [w1476]; decide +kernel

theorem w1508_ok : (run code jumpTargets cutsC c1508.i c1508.S).all (walkL c1508 none
    [.scan,
    .go 17,
    .stop,
    .stop]) = true := by
  rw [w1508]; decide +kernel

theorem w1550_ok : (run code jumpTargets cutsC c1550.i c1550.S).all (walkL c1550 none
    [.scan,
    .stop]) = true := by
  rw [w1550]; decide +kernel

theorem w1215_ok : (run code jumpTargets cutsC c1215.i c1215.S).all (walkL c1215 (some 32)
    [.alloc 2]) = true := by
  rw [w1215]; decide +kernel

theorem w1240_ok : (run code jumpTargets cutsC c1240.i c1240.S).all (walkL c1240 (some 32)
    [.alloc 4]) = true := by
  rw [w1240]; decide +kernel

theorem w1280_ok : (run code jumpTargets cutsC c1280.i c1280.S).all (walkL c1280 (some 31)
    [.alloc 6]) = true := by
  rw [w1280]; decide +kernel

theorem w1356_ok : (run code jumpTargets cutsC c1356.i c1356.S).all (walkL c1356 (some 32)
    [.alloc 8]) = true := by
  rw [w1356]; decide +kernel

theorem w1389_ok : (run code jumpTargets cutsC c1389.i c1389.S).all (walkL c1389 (some 32)
    [.alloc 10]) = true := by
  rw [w1389]; decide +kernel

theorem w1431_ok : (run code jumpTargets cutsC c1431.i c1431.S).all (walkL c1431 (some 32)
    [.alloc 12]) = true := by
  rw [w1431]; decide +kernel

theorem w1475_ok : (run code jumpTargets cutsC c1475.i c1475.S).all (walkL c1475 (some 32)
    [.alloc 14]) = true := by
  rw [w1475]; decide +kernel

theorem w1507_ok : (run code jumpTargets cutsC c1507.i c1507.S).all (walkL c1507 (some 32)
    [.alloc 16]) = true := by
  rw [w1507]; decide +kernel

theorem w1549_ok : (run code jumpTargets cutsC c1549.i c1549.S).all (walkL c1549 (some 32)
    [.alloc 18]) = true := by
  rw [w1549]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
