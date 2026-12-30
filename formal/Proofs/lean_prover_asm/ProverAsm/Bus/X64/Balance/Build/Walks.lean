module

public import ProverAsm.Bus.X64.Balance.Build.Cuts
public import ProverAsm.Bus.X64.Balance.Build.LevChk
public import ProverAsm.Bus.X64.Balance.Samples
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Balance.Forms.Edges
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
open ProverAsm.Bus.X64.Balance.Forms (wordsChk)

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

/-- The ghosts `PA` and `WV` read at the cuts from 871 to 1159, which their walks keep: the tuples' block (frame
`600`), the layouts' words (`1296` to `1384`), the sides' blocks, counts, weights, their counts and `β`
(`1888 + 64 s`). -/
def keepA : List Nat := 1075 :: (List.range 12).map (1162 + ·) ++
  (List.range 3).flatMap fun s =>
    [1236 + 8 * s, 1237 + 8 * s, 1239 + 8 * s, 1240 + 8 * s, 1241 + 8 * s, 1242 + 8 * s, 1243 + 8 * s]

/-- `keepA`, each ghost kept. -/
def keepV : List (Nat × Sym) := keepA.map fun j => (j, .var j)

/-- The ghosts `count_weights`' cut gets from `β`'s draw: R13 `16`, the bound `2^59 - 1`, the tuples' block and the
layouts' offsets and counts, R12 `w`'s block, RBP and R15 the pull side's count and slice, the frame's count slice
and push count and slice, `β` at `1216(%rsp)`. -/
def wBvs : List (Nat × Sym) :=
  [(34, .var 40), (1008, .lit 576460752303423487), (1075, .var 33), (1163, .var 43), (1164, .var 44),
    (1167, .var 47), (1168, .var 48), (1171, .var 51), (1172, .var 52), (33, .var 79), (32, .var 8), (36, .var 2),
    (1002, .var 9), (1007, .var 3), (1026, .var 4), (1152, .var 128), (1153, .var 129), (1154, .var 130)]

/-- The ghosts the columns' cut gets from `count_weights`' block: the columns and `16`, R13 `16`, the sides' words at
`1888 + 64 s` (`β` from `1216(%rsp)`, `0` on the count side), the tuples' block and the layouts' words kept. -/
def w781vs : List (Nat × Sym) :=
  [(36, .bin .add .W64 (.var 25) (.var 33)), (34, .var 33), (1236, .var 1026), (1237, .var 1007),
    (1239, .var 32), (1240, .lit 16), (1244, .var 35), (1245, .var 31), (1247, .var 32), (1248, .lit 16),
    (1252, .var 1002), (1253, .var 23), (1255, .ptr 7 0), (1256, .lit 16), (1075, .var 1075), (1163, .var 1163),
    (1164, .var 1164), (1167, .var 1167), (1168, .var 1168), (1171, .var 1171), (1172, .var 1172),
    (1241, .var 1152), (1242, .var 1153), (1243, .var 1154), (1249, .var 1152), (1250, .var 1153),
    (1251, .var 1154), (1257, .lit 0), (1258, .lit 0), (1259, .lit 0)]

/-- The leaf writes no region of `X`. -/
def missesR (X : List Nat) (lf : Leaf) : Bool := (limOf lf.S).all fun q => !X.contains q.1

/-- The leaf writes only the frame and region `r`. -/
def onlyR (r : Nat) (lf : Leaf) : Bool := (limOf lf.S).all fun q => q.1 == 0 || q.1 == r

theorem wB_ok : (run code jumpTargets cutsC cB.i cB.S).all (walkB cB
    [.callTo call776]) = true := by
  rw [wB]; decide +kernel

/-- `β`'s draw's walk writes no byte of the `FiatShamirState` (region 7, an entry region of `cB`), and gives
`count_weights`' cut `wBvs`. -/
theorem wB_chk : (run code jumpTargets cutsC cB.i cB.S).all (fun lv => lv.all fun lf => missesR [7] lf &&
    hasG cB c779 [31] wBvs lf && frameOnly lf) = true := by
  rw [wB]; decide +kernel

theorem w779_ok : (run code jumpTargets cutsC c779.i c779.S).all (walkB c779
    [.stop,
    .edge c781 7 (some [(1400, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36),
      (1401, .label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51")])]) = true := by
  rw [w779]; decide +kernel

/-- `count_weights`' block's null check writes only the frame. -/
theorem w779_chk : (run code jumpTargets cutsC c779.i c779.S).all (fun lv => lv.all frameOnly) = true := by
  rw [w779]; decide +kernel

/-- `count_weights`' block as the walk from 781 writes it: `F192::ONE`'s first 16 bytes (region 8), then zeros. -/
def countW : List Write :=
  [⟨7, 0, 8, .load 8 0 8⟩, ⟨7, 8, 8, .load 8 8 8⟩] ++ (List.range 46).map fun q => ⟨7, 16 + 8 * q, 8, .lit 0⟩

theorem w781_ok : (run code jumpTargets cutsC c781.i c781.S).all (walkB c781
    [.callTo call781,
    .stop]) = true := by
  rw [w781]; decide +kernel

/-- The columns' `malloc`'s leaf (the first) writes no region of `F192::ONE` (8), its size checked against the bound
(1008), and gives the next cut `w781vs`. -/
theorem w781_chk : (run code jumpTargets cutsC c781.i c781.S).all (fun lv => (lv.take 1).all fun lf =>
    missesR [8] lf && lf.conds.contains (.or (.cmp .ult .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008))
      (.cmp .eq .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008)), true) &&
    hasG c781 c871 [31] w781vs lf && onlyR 7 lf && wordsChk lf.S false countW) = true := by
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
    nzIn lf.conds (.var 31) && hasG c871 c880 [] w871vs lf && frameOnly lf) = true := by
  rw [w871]; decide +kernel

theorem w880_ok : (run code jumpTargets cutsC c880.i c880.S).all (walkB c880
    [.edge c888 7,
    .callTo call880]) = true := by
  rw [w880]; decide +kernel

theorem w880_chk : (run code jumpTargets cutsC c880.i c880.S).all (fun lv => lv.all fun lf =>
    hasG c880 c888 [] keepV lf && frameOnly lf) = true := by
  rw [w880]; decide +kernel

theorem w888_ok : (run code jumpTargets cutsC c888.i c888.S).all (walkB c888
    [.edge c889 7]) = true := by
  rw [w888]; decide +kernel

theorem w888_chk : (run code jumpTargets cutsC c888.i c888.S).all (fun lv => lv.all fun lf =>
    hasG c888 c889 [] ((1402, .label ".LCPI332_2") :: (1403, .label ".LCPI332_3") :: keepV) lf && frameOnly lf) =
        true := by
  rw [w888]; decide +kernel

theorem w889_ok : (run code jumpTargets cutsC c889.i c889.S).all (walkB c889
    [.edge (c915 0) 7]) = true := by
  rw [w889]; decide +kernel

/-! ## The sides' loop's checks (889 to 1065) -/

/-- The most coordinates a block may have (R9, `isize::MAX / 48`). -/
def r9max : Nat := 192153584101141162

/-- The ghosts every cut of the sides' loop keeps: `keepA`'s and the blocks' `Vec`'s (`8`, `16`, `648`, `656`). -/
def keepS : List Nat := keepA ++ [1001, 1002, 1081, 1082]

/-- `keepS`, each ghost kept. -/
def keepSV : List (Nat × Sym) := keepS.map fun j => (j, .var j)

/-- Side `s`'s blocks' count ghost (`1896 + 64 s`). -/
def cntG (s : Nat) : Nat := 1237 + 8 * s

/-- Side `s`'s blocks' slice ghost (`1888 + 64 s`). -/
def ptrG (s : Nat) : Nat := 1236 + 8 * s

/-- `x mod 16`, or `16` for a multiple of `16`, at 32 bits (`and $15`, `cmove`). -/
def rem16 (x : Sym) : Sym :=
  .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit 15)) (.lit 0)) (.lit 16)
    (.bin .and .W32 (.un .trunc .W32 x) (.lit 15))

/-- `x mod 4`, or `4` for a multiple of `4`, at 32 bits (`and $3`, `cmove`). -/
def rem4 (x : Sym) : Sym :=
  .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit 3)) (.lit 0)) (.lit 4)
    (.bin .and .W32 (.un .trunc .W32 x) (.lit 3))

/-- `b + 40 i` as the code computes it (`lea (i, i, 4)`, `lea (b, ·, 8)`). -/
def at40 (b i : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 (.bin .add .W64 i (.bin .mul .W64 i (.lit 4))) (.lit 8))

/-- The leaf tested `c` with outcome `b`. -/
def condIn (c : SBool) (b : Bool) (lf : Leaf) : Bool := lf.conds.contains (c, b)

/-- Each leaf of a walk passes its check, in order. -/
def leavesOk (cs : List (Leaf → Bool)) (lv : List Leaf) : Bool :=
  lv.length == cs.length && (lv.zip cs).all fun q => q.2 q.1

/-- `x == 0` tested (`test x, x`). -/
def isZ (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- 889 to 915 at side 0: the blocks' `Vec` empty (capacity 0, buffer 8, length 0), R9 `r9max`. -/
def w889vs : List (Nat × Sym) :=
  [(1001, .lit 8), (1002, .lit 0), (1081, .lit 0), (1082, .lit 8), (1083, .lit 0), (32, .lit r9max)] ++ keepV

theorem w889_chk : (run code jumpTargets cutsC c889.i c889.S).all (leavesOk
    [fun lf => missesR [7, 8] lf && hasG c889 (c915 0) [] w889vs lf && frameOnly lf]) = true := by
  rw [w889]; decide +kernel

/-- Side `s`'s head to the next side's (or the levels'), no blocks. -/
def w915vs0 : List (Nat × Sym) := (1083, .var 1083) :: (32, .var 32) :: keepSV

/-- Side `s`'s head to the 16-wide loop (955). -/
def w915vs1 (s : Nat) : List (Nat × Sym) :=
  [(31, .var (cntG s)), (32, .var (ptrG s)), (33, .bin .sub .W64 (.var (cntG s)) (rem16 (.var (cntG s)))),
    (34, rem16 (.var (cntG s))), (35, .var (cntG s)), (36, .var 32), (38, .var (1240 + 8 * s)),
      (1013, .var (1239 + 8 * s)),
    (1420, .bin .add .W64 (.var (ptrG s)) (.lit 624)),
    (1410, .bin .sub .W64 (.bin .add .W64 (.var (ptrG s)) (.lit 624)) (.lit 600)),
    (1142, .var (1241 + 8 * s)), (1143, .var (1242 + 8 * s)),
    (1144, .var (1243 + 8 * s))] ++ keepSV

/-- Side `s`'s head to the 4-wide loop (1026). -/
def w915vs2 (s : Nat) : List (Nat × Sym) :=
  [(31, .var (cntG s)), (32, .var (ptrG s)), (33, .bin .sub .W64 (.var (cntG s)) (rem4 (.var (cntG s)))),
    (34, .bin .sub .W64 (rem4 (.var (cntG s))) (.var (cntG s))), (35, .var 32), (37, .var (1240 + 8 * s)),
    (1013, .var (1239 + 8 * s)),
    (1420, .bin .add .W64 (.lit 144) (.var (ptrG s))),
    (1410, .bin .sub .W64 (.bin .add .W64 (.lit 144) (.var (ptrG s))) (.lit 120)),
    (1142, .var (1241 + 8 * s)), (1143, .var (1242 + 8 * s)),
    (1144, .var (1243 + 8 * s))] ++ keepSV

/-- Side `s`'s head to the scalar loop (1052). -/
def w915vs3 (s : Nat) : List (Nat × Sym) :=
  [(31, .var (cntG s)), (32, .var (ptrG s)), (1410, .bin .add .W64 (.lit 24) (.var (ptrG s))),
    (33, .var (cntG s)), (35, .var 32), (37, .var (1240 + 8 * s)), (1013, .var (1239 + 8 * s)),
    (1142, .var (1241 + 8 * s)), (1143, .var (1242 + 8 * s)),
    (1144, .var (1243 + 8 * s))] ++
    keepSV

/-- The checks of side `s`'s head's leaves: no blocks (to the next head `B`), 16-wide, 4-wide, scalar. -/
def w915chk (s : Nat) (B : Cut2) : List (Leaf → Bool) :=
  [fun lf => condIn (isZ (.var (cntG s))) true lf && hasG (c915 s) B [] w915vs0 lf && frameOnly lf,
   fun lf => condIn (.not (.cmp .ult .W64 (.var (cntG s)) (.lit 17))) true lf && condIn (isZ (.var (cntG s))) false lf
       &&
     hasG (c915 s) (c955 s) [] (w915vs1 s) lf && frameOnly lf,
   fun lf => condIn (.not (.cmp .ult .W64 (.var (cntG s)) (.lit 17))) false lf &&
     condIn (.not (.cmp .ult .W64 (.var (cntG s)) (.lit 5))) true lf && condIn (isZ (.var (cntG s))) false lf &&
     hasG (c915 s) (c1026 s) [] (w915vs2 s) lf && frameOnly lf,
   fun lf => condIn (.not (.cmp .ult .W64 (.var (cntG s)) (.lit 5))) false lf && condIn (isZ (.var (cntG s))) false lf
       &&
     hasG (c915 s) (c1052 s) [] (w915vs3 s) lf && frameOnly lf]

theorem w915_chk0 : (run code jumpTargets cutsC (c915 0).i (c915 0).S).all (leavesOk (w915chk 0 (c915 1))) = true := by
  rw [w915_0]; decide +kernel

theorem w915_chk1 : (run code jumpTargets cutsC (c915 1).i (c915 1).S).all (leavesOk (w915chk 1 (c915 2))) = true := by
  rw [w915_1]; decide +kernel

theorem w915_chk2 : (run code jumpTargets cutsC (c915 2).i (c915 2).S).all (leavesOk (w915chk 2 c1195)) = true := by
  rw [w915_2]; decide +kernel

/-- The 16-wide loop's back edge: RSI on by 640, R8 down by 16. -/
def w955vs0 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 32), (33, .var 33), (34, .var 34), (36, .var 36), (38, .var 38), (1013, .var 1013),
    (35, .bin .add .W64 (.lit 18446744073709551600) (.var 35)), (1420, .bin .add .W64 (.lit 640) (.var 1420)),
    (1410, .bin .sub .W64 (.bin .add .W64 (.lit 640) (.var 1420)) (.lit 600)),
    (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The 16-wide loop to the scalar loop: RCX at block `rcx`'s `kappa`, RDX the blocks left. -/
def w955vs1 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 32), (1410, .bin .add .W64 (.lit 24) (at40 (.var 32) (.var 33))),
    (33, .bin .sub .W64 (.var 31) (.var 33)), (35, .var 36), (37, .var 38), (1013, .var 1013),
    (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The 16-wide loop to the 4-wide loop. -/
def w955vs2 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 32), (33, .bin .sub .W64 (.var 31) (rem4 (.var 31))),
    (34, .bin .sub .W64 (.bin .add .W64 (.var 33) (rem4 (.var 31))) (.var 31)), (35, .var 36), (37, .var 38),
    (1013, .var 1013),
    (1420, .bin .add .W64 (.lit 144) (at40 (.var 32) (.var 33))),
    (1410, .bin .sub .W64 (.bin .add .W64 (.lit 144) (at40 (.var 32) (.var 33))) (.lit 120)),
    (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The 16-wide loop's end test (`cmp %r8, %rdx` after `addq $-16, %r8`). -/
def end16 : SBool := .not (.cmp .eq .W64 (.var 34) (.bin .add .W64 (.lit 18446744073709551600) (.var 35)))

def w955chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => missesR [7] lf && condIn end16 true lf && hasG (c955 s) (c955 s) [] w955vs0 lf && frameOnly lf,
   fun lf => missesR [7] lf && condIn end16 false lf && condIn (.cmp .ult .W32 (.var 34) (.lit 5)) true lf &&
     hasG (c955 s) (c1052 s) [] w955vs1 lf && frameOnly lf,
   fun lf => missesR [7] lf && condIn end16 false lf && condIn (.cmp .ult .W32 (.var 34) (.lit 5)) false lf &&
     hasG (c955 s) (c1026 s) [] w955vs2 lf && frameOnly lf]

theorem w955_chk0 : (run code jumpTargets cutsC (c955 0).i (c955 0).S).all (leavesOk (w955chk 0)) = true := by
  rw [w955_0]; decide +kernel

theorem w955_chk1 : (run code jumpTargets cutsC (c955 1).i (c955 1).S).all (leavesOk (w955chk 1)) = true := by
  rw [w955_1]; decide +kernel

theorem w955_chk2 : (run code jumpTargets cutsC (c955 2).i (c955 2).S).all (leavesOk (w955chk 2)) = true := by
  rw [w955_2]; decide +kernel

/-- The 4-wide loop's back edge: RSI on by 160, RDX up by 4. -/
def w1026vs0 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 32), (33, .var 33), (35, .var 35), (37, .var 37), (1013, .var 1013),
    (34, .bin .add .W64 (.lit 4) (.var 34)),
    (1420, .bin .add .W64 (.lit 160) (.var 1420)),
    (1410, .bin .sub .W64 (.bin .add .W64 (.lit 160) (.var 1420)) (.lit 120)),
    (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The 4-wide loop to the scalar loop. -/
def w1026vs1 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 32), (1410, .bin .add .W64 (.lit 24) (at40 (.var 32) (.var 33))),
    (33, .bin .sub .W64 (.var 31) (.var 33)), (35, .var 35), (37, .var 37), (1013, .var 1013),
    (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

def end4 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.var 34)) (.lit 0))

def w1026chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => missesR [7] lf && condIn end4 true lf && hasG (c1026 s) (c1026 s) [] w1026vs0 lf && frameOnly lf,
   fun lf => missesR [7] lf && condIn end4 false lf && hasG (c1026 s) (c1052 s) [] w1026vs1 lf && frameOnly lf]

theorem w1026_chk0 : (run code jumpTargets cutsC (c1026 0).i (c1026 0).S).all (leavesOk (w1026chk 0)) = true := by
  rw [w1026_0]; decide +kernel

theorem w1026_chk1 : (run code jumpTargets cutsC (c1026 1).i (c1026 1).S).all (leavesOk (w1026chk 1)) = true := by
  rw [w1026_1]; decide +kernel

theorem w1026_chk2 : (run code jumpTargets cutsC (c1026 2).i (c1026 2).S).all (leavesOk (w1026chk 2)) = true := by
  rw [w1026_2]; decide +kernel

/-- The scalar loop's back edge: RCX on by 40, RDX down by 1. -/
def w1052vs0 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 32), (35, .var 35), (37, .var 37), (1013, .var 1013), (1410, .ptr 7 40),
    (33, .bin .sub .W64 (.var 33) (.lit 1)), (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The scalar loop to the blocks' loop at block 0: RBX the side's first block, RBP `0`, R9 `r9max`, R12 the
weights' count, `232(%rsp)` past the side's blocks, region 7 layout `s`'s first offset. -/
def w1052vs1 (s : Nat) : List (Nat × Sym) :=
  [(1412, .var 32), (31, .lit 0), (32, .var 35), (34, .var 37), (1013, .var 1013), (1029, at40 (.var 32) (.var 31)),
    (1411, .bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.lit 0) (.lit 8))),
    (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

def end1 : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 33) (.lit 1)) (.lit 0))

def w1052chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => missesR [7] lf && condIn end1 true lf && hasG (c1052 s) (c1052 s) [] w1052vs0 lf && frameOnly lf,
   fun lf => missesR [7] lf && condIn end1 false lf && hasG (c1052 s) (c1065 s) [] (w1052vs1 s) lf && frameOnly lf]

theorem w1052_chk0 : (run code jumpTargets cutsC (c1052 0).i (c1052 0).S).all (leavesOk (w1052chk 0)) = true := by
  rw [w1052_0]; decide +kernel

theorem w1052_chk1 : (run code jumpTargets cutsC (c1052 1).i (c1052 1).S).all (leavesOk (w1052chk 1)) = true := by
  rw [w1052_1]; decide +kernel

theorem w1052_chk2 : (run code jumpTargets cutsC (c1052 2).i (c1052 2).S).all (leavesOk (w1052chk 2)) = true := by
  rw [w1052_2]; decide +kernel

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

/-- `48 x` as the code computes it (`shl $4`, `lea (x, x, 2)`): the terms' bytes for `x` coordinates. -/
def mul48 (x : Sym) : Sym := .bin .add .W64 (.bin .shl .W64 x (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 x (.lit 4))
    (.lit 2))

theorem w1065_0_ok : (run code jumpTargets cutsC (c1065 0).i (c1065 0).S).all (walkB (c1065 0)
    [.stop,
    .stop,
    .stop,
    .stop,
    .edge (c1138 0) 8,
    .callTo { B := (c1094 0), p := 8, res := [(.rax, 31)], args := [(.rdi, mul48 (.load 8 16 8))] }]) = true := by
  rw [w1065_0]; decide +kernel

theorem w1065_1_ok : (run code jumpTargets cutsC (c1065 1).i (c1065 1).S).all (walkB (c1065 1)
    [.stop,
    .stop,
    .stop,
    .stop,
    .edge (c1138 1) 8,
    .callTo { B := (c1094 1), p := 8, res := [(.rax, 31)], args := [(.rdi, mul48 (.load 8 16 8))] }]) = true := by
  rw [w1065_1]; decide +kernel

theorem w1065_2_ok : (run code jumpTargets cutsC (c1065 2).i (c1065 2).S).all (walkB (c1065 2)
    [.stop,
    .stop,
    .stop,
    .stop,
    .edge (c1138 2) 8,
    .callTo { B := (c1094 2), p := 8, res := [(.rax, 31)], args := [(.rdi, mul48 (.load 8 16 8))] }]) = true := by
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
    [.callTo { B := (c1119 0), p := 7, res := [], clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
    [(0, 1400, 1174), (0, 1408, 1175), (0, 1416, 1176), (0, 2088, 1260), (0, 2096, 1261), (0, 2104, 1262)] }]) =
    true := by
  rw [w1109_0]; decide +kernel

theorem w1109_1_ok : (run code jumpTargets cutsC (c1109 1).i (c1109 1).S).all (walkB (c1109 1)
    [.callTo { B := (c1119 1), p := 7, res := [], clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
    [(0, 1400, 1174), (0, 1408, 1175), (0, 1416, 1176), (0, 2088, 1260), (0, 2096, 1261), (0, 2104, 1262)] }]) =
    true := by
  rw [w1109_1]; decide +kernel

theorem w1109_2_ok : (run code jumpTargets cutsC (c1109 2).i (c1109 2).S).all (walkB (c1109 2)
    [.callTo { B := (c1119 2), p := 7, res := [], clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
    [(0, 1400, 1174), (0, 1408, 1175), (0, 1416, 1176), (0, 2088, 1260), (0, 2096, 1261), (0, 2104, 1262)] }]) =
    true := by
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
    .callTo { B := (c1157 0), p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }])
        = true := by
  rw [w1138_0]; decide +kernel

theorem w1138_1_ok : (run code jumpTargets cutsC (c1138 1).i (c1138 1).S).all (walkB (c1138 1)
    [.edge (c1159 1) 7,
    .callTo { B := (c1157 1), p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }])
        = true := by
  rw [w1138_1]; decide +kernel

theorem w1138_2_ok : (run code jumpTargets cutsC (c1138 2).i (c1138 2).S).all (walkB (c1138 2)
    [.edge (c1159 2) 7,
    .callTo { B := (c1157 2), p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }])
        = true := by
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

/-! ## The blocks' loop's checks (1065 to 1159) -/

/-- The ghosts the blocks' loop keeps besides `keepS`: the block's address (`32(%rsp)`, 1004), the weights
(`104(%rsp)`, 1013), `r9max` (`160(%rsp)`, 1020), past the side's blocks (`232(%rsp)`, 1029), the side's `β`
(`1136(%rsp)`, 1142 to 1144). -/
def keepB : List Nat := [1004, 1013, 1020, 1029, 1142, 1143, 1144]

/-- `keepS` but the blocks' length (1002), each ghost kept. -/
def keepS2V : List (Nat × Sym) := (keepA ++ [1001, 1081, 1082]).map fun j => (j, .var j)

/-- `keepB`, each ghost kept. -/
def keepBV : List (Nat × Sym) := keepB.map fun j => (j, .var j)

/-- The terms' `Vec` (`1392(%rsp)`: capacity, buffer, length; ghosts 1174 to 1176) and the constant part
(`2080(%rsp)`, 1260 to 1262), each kept. -/
def termV : List (Nat × Sym) := [1174, 1175, 1176, 1260, 1261, 1262].map fun j => (j, .var j)

/-- The block's index below layout `s`'s offsets' count (RBP, ghost `b`). -/
def inOffs (s b : Nat) : SBool := .not (.cmp .ult .W64 (.var b) (.var (1164 + 4 * s)))

/-- The block's head (1065) to its `LeafBlock` (1138) with no coordinates: R12 (32) the weights' count, the
block's address and `r9max` saved. -/
def w1065vs0 : List (Nat × Sym) :=
  [(31, .var 31), (32, .var 34), (1004, .ptr 8 0), (1020, .var 32), (1013, .var 1013), (1029, .var 1029),
    (1411, .var 1411), (1412, .ptr 8 0), (1174, .lit 0), (1175, .lit 8), (1176, .lit 0), (1260, .var 1142),
    (1261, .var 1143), (1262, .var 1144), (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The block's head to the terms' `malloc` (1094): RBP (32) the block, R12 (33) the weights' count, R14 (34) the
terms' bytes, R15 (35) the coordinates' count. -/
def w1065vs1 : List (Nat × Sym) :=
  [(32, .var 31), (33, .var 34), (34, mul48 (.load 8 16 8)), (35, .load 8 16 8), (1004, .ptr 8 0), (1020, .var 32),
    (1013, .var 1013), (1029, .var 1029), (1412, .var 1412), (1260, .var 1142), (1261, .var 1143),
    (1262, .var 1144), (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepSV

/-- The coordinates' count above R9 (ghost 32): `48 n` past `isize::MAX`. -/
def big48 : SBool :=
  .and (.not (.cmp .ult .W64 (.load 8 16 8) (.var 32))) (.not (.cmp .eq .W64 (.load 8 16 8) (.var 32)))

/-- The block's head: the offsets' bounds check (1679) with the block's index past layout `s`'s count; the leaves'
sizes past the blocks' (1309); `48 n` past `isize::MAX` (1697); a second bounds check (1559) on the index the first
passed; the edges with the coordinates' count nonzero and at most `r9max` (R9, ghost 32). -/
def w1065chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => condIn (inOffs s 31) true lf, fun _ => true,
   fun lf => condIn (inOffs s 31) false lf && condIn big48 true lf,
   fun lf => condIn (inOffs s 31) true lf && condIn (inOffs s 31) false lf,
   fun lf => missesR [8] lf && condIn (inOffs s 31) false lf && hasG (c1065 s) (c1138 s) [] w1065vs0 lf && frameOnly lf,
   fun lf => missesR [8] lf && condIn (inOffs s 31) false lf &&
     condIn (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0)) false lf &&
     condIn (.and (.not (.cmp .ult .W64 (.load 8 16 8) (.var 32))) (.not (.cmp .eq .W64 (.load 8 16 8) (.var 32))))
       false lf && hasG (c1065 s) (c1094 s) [31] w1065vs1 lf && lf.stop == .call "malloc" 1094 && frameOnly lf]

theorem w1065_chk0 : (run code jumpTargets cutsC (c1065 0).i (c1065 0).S).all (leavesOk (w1065chk 0)) = true := by
  rw [w1065_0]; decide +kernel

theorem w1065_chk1 : (run code jumpTargets cutsC (c1065 1).i (c1065 1).S).all (leavesOk (w1065chk 1)) = true := by
  rw [w1065_1]; decide +kernel

theorem w1065_chk2 : (run code jumpTargets cutsC (c1065 2).i (c1065 2).S).all (leavesOk (w1065chk 2)) = true := by
  rw [w1065_2]; decide +kernel

/-- The terms' block (1094) to the coordinates' loop (1105): RBX (31) `-1`, R13 (34) the weights, R14 (35) the
block's coordinates, R15 (36) `32` a coordinate, `192(%rsp)` (1024) the terms' block. -/
def w1094vs : List (Nat × Sym) :=
  [(31, .lit 18446744073709551615), (32, .var 32), (33, .var 33), (34, .var 1013), (35, .load 7 8 8),
    (36, .bin .shl .W64 (.var 35) (.lit 5)), (1024, .var 31), (1174, .var 35), (1175, .var 31), (1176, .lit 0),
    (1260, .var 1260), (1261, .var 1261), (1262, .var 1262)] ++ keepBV ++ keepSV

def w1094chk (s : Nat) : List (Leaf → Bool) :=
  [fun _ => true,
   fun lf => missesR [7] lf && condIn (.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)) false lf &&
     hasG (c1094 s) (c1105 s) [] w1094vs lf && frameOnly lf]

theorem w1094_chk0 : (run code jumpTargets cutsC (c1094 0).i (c1094 0).S).all (leavesOk (w1094chk 0)) = true := by
  rw [w1094_0]; decide +kernel

theorem w1094_chk1 : (run code jumpTargets cutsC (c1094 1).i (c1094 1).S).all (leavesOk (w1094chk 1)) = true := by
  rw [w1094_1]; decide +kernel

theorem w1094_chk2 : (run code jumpTargets cutsC (c1094 2).i (c1094 2).S).all (leavesOk (w1094chk 2)) = true := by
  rw [w1094_2]; decide +kernel

/-- The coordinates' loop's head (1105) to the `push_terms` call (1109): RBX (31) on by one, region 7 (1413) the
weight. -/
def w1105vs : List (Nat × Sym) :=
  [(31, .bin .add .W64 (.var 31) (.lit 1)), (1413, .var 34), (34, .var 35), (35, .var 36), (32, .var 32),
    (33, .var 33), (1024, .var 1024)] ++ termV ++ keepBV ++ keepSV

def w1105chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => condIn (.cmp .eq .W64 (.var 33) (.bin .add .W64 (.var 31) (.lit 1))) true lf,
   fun lf => condIn (.cmp .eq .W64 (.var 33) (.bin .add .W64 (.var 31) (.lit 1))) false lf && frameOnly lf &&
     hasG (c1105 s) (c1109 s) [] w1105vs lf]

theorem w1105_chk0 : (run code jumpTargets cutsC (c1105 0).i (c1105 0).S).all (leavesOk (w1105chk 0)) = true := by
  rw [w1105_0]; decide +kernel

theorem w1105_chk1 : (run code jumpTargets cutsC (c1105 1).i (c1105 1).S).all (leavesOk (w1105chk 1)) = true := by
  rw [w1105_1]; decide +kernel

theorem w1105_chk2 : (run code jumpTargets cutsC (c1105 2).i (c1105 2).S).all (leavesOk (w1105chk 2)) = true := by
  rw [w1105_2]; decide +kernel

/-- `push_terms`' return (1119): R13 (34) past the weight, R14 (35) the coordinate, R15 (36) as they were. -/
def w1109vs : List (Nat × Sym) :=
  [(34, .ptr 7 0), (35, .var 34), (36, .var 35), (31, .var 31), (32, .var 32), (33, .var 33), (1024, .var 1024)] ++
    keepBV ++ keepSV

def w1109chk (s : Nat) : List (Leaf → Bool) := [fun lf => hasG (c1109 s) (c1119 s) [] w1109vs lf && frameOnly lf]

theorem w1109_chk0 : (run code jumpTargets cutsC (c1109 0).i (c1109 0).S).all (leavesOk (w1109chk 0)) = true := by
  rw [w1109_0]; decide +kernel

theorem w1109_chk1 : (run code jumpTargets cutsC (c1109 1).i (c1109 1).S).all (leavesOk (w1109chk 1)) = true := by
  rw [w1109_1]; decide +kernel

theorem w1109_chk2 : (run code jumpTargets cutsC (c1109 2).i (c1109 2).S).all (leavesOk (w1109chk 2)) = true := by
  rw [w1109_2]; decide +kernel

/-- `R15 - 32`, the coordinates' bytes left. -/
def left32 : Sym := .bin .add .W64 (.lit 18446744073709551584) (.var 36)

/-- The next coordinate: R13 on by 24, R14 by 32, R15 down by 32. -/
def w1119vs0 : List (Nat × Sym) :=
  [(34, .bin .add .W64 (.lit 24) (.var 34)), (35, .bin .add .W64 (.lit 32) (.var 35)), (36, left32), (31, .var 31),
    (32, .var 32), (33, .var 33), (1024, .var 1024)] ++ termV ++ keepBV ++ keepSV

/-- The last coordinate's terms to the `LeafBlock` (1138). -/
def w1119vs1 (s : Nat) : List (Nat × Sym) :=
  [(31, .var 32), (32, .var 33), (1411, .bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.var 32) (.lit 8))),
    (1412, .var 1004)] ++ termV ++ keepBV ++ keepSV

def w1119chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => condIn (.not (.cmp .eq .W64 (.bin .and .W64 left32 left32) (.lit 0))) true lf &&
     hasG (c1119 s) (c1105 s) [] w1119vs0 lf && frameOnly lf,
   fun lf => condIn (.cmp .ult .W64 (.var 32) (.var (1164 + 4 * s))) true lf &&
     condIn (.not (.cmp .eq .W64 (.bin .and .W64 left32 left32) (.lit 0))) false lf &&
     hasG (c1119 s) (c1138 s) [] (w1119vs1 s) lf && frameOnly lf,
   fun lf => condIn (.cmp .ult .W64 (.var 32) (.var (1164 + 4 * s))) false lf]

theorem w1119_chk0 : (run code jumpTargets cutsC (c1119 0).i (c1119 0).S).all (leavesOk (w1119chk 0)) = true := by
  rw [w1119_0]; decide +kernel

theorem w1119_chk1 : (run code jumpTargets cutsC (c1119 1).i (c1119 1).S).all (leavesOk (w1119chk 1)) = true := by
  rw [w1119_1]; decide +kernel

theorem w1119_chk2 : (run code jumpTargets cutsC (c1119 2).i (c1119 2).S).all (leavesOk (w1119chk 2)) = true := by
  rw [w1119_2]; decide +kernel

/-- The `LeafBlock`'s slot `buf + 88 len`. -/
def slot (buf : Nat) : Sym := .bin .add .W64 (.var buf) (.bin .mul .W64 (.var 1002) (.lit 88))

/-- To the store (1159) with room: RBP (32) the block, R12 (33) the weights' count, region 7 (1414) the slot. -/
def w1138vs0 : List (Nat × Sym) := [(32, .var 31), (33, .var 32), (1414, slot 1001)] ++ keepBV ++ keepSV

/-- To `grow_one` (1157), the blocks' `Vec` full. -/
def w1138vs1 : List (Nat × Sym) :=
  [(32, .var 31), (33, .var 32)] ++ keepBV ++ (keepA ++ [1001, 1002]).map fun j => (j, .var j)

def fullV : SBool := .not (.cmp .eq .W64 (.var 1002) (.var 1081))

def w1138chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => missesR [8] lf && condIn fullV true lf && hasG (c1138 s) (c1159 s) [] w1138vs0 lf && frameOnly lf,
   fun lf => missesR [8] lf && condIn fullV false lf && hasG (c1138 s) (c1157 s) [1081, 1082] w1138vs1 lf && frameOnly
       lf]

theorem w1138_chk0 : (run code jumpTargets cutsC (c1138 0).i (c1138 0).S).all (leavesOk (w1138chk 0)) = true := by
  rw [w1138_0]; decide +kernel

theorem w1138_chk1 : (run code jumpTargets cutsC (c1138 1).i (c1138 1).S).all (leavesOk (w1138chk 1)) = true := by
  rw [w1138_1]; decide +kernel

theorem w1138_chk2 : (run code jumpTargets cutsC (c1138 2).i (c1138 2).S).all (leavesOk (w1138chk 2)) = true := by
  rw [w1138_2]; decide +kernel

/-- After `grow_one`: `8(%rsp)` (1001) the new buffer, region 7 the slot. -/
def w1157vs : List (Nat × Sym) :=
  [(1001, .var 1082), (1414, slot 1082), (32, .var 32), (33, .var 33)] ++ keepBV ++
    (keepA ++ [1002, 1081, 1082]).map fun j => (j, .var j)

def w1157chk (s : Nat) : List (Leaf → Bool) := [fun lf => hasG (c1157 s) (c1159 s) [] w1157vs lf && frameOnly lf]

theorem w1157_chk0 : (run code jumpTargets cutsC (c1157 0).i (c1157 0).S).all (leavesOk (w1157chk 0)) = true := by
  rw [w1157_0]; decide +kernel

theorem w1157_chk1 : (run code jumpTargets cutsC (c1157 1).i (c1157 1).S).all (leavesOk (w1157chk 1)) = true := by
  rw [w1157_1]; decide +kernel

theorem w1157_chk2 : (run code jumpTargets cutsC (c1157 2).i (c1157 2).S).all (leavesOk (w1157chk 2)) = true := by
  rw [w1157_2]; decide +kernel

/-- `len + 1`. -/
def len1 : Sym := .bin .add .W64 (.var 1002) (.lit 1)

/-- The store (1159) to the next block's head: RBX (1412) past the block, RBP (31) on by one, R9 (32) `r9max`,
R12 (34) the weights' count, the blocks' length on by one, region 7 (1411) the next offset. -/
def w1159vs0 (s : Nat) : List (Nat × Sym) :=
  [(1412, .bin .add .W64 (.lit 40) (.var 1004)), (31, .bin .add .W64 (.var 32) (.lit 1)), (32, .var 1020),
    (34, .var 33), (1002, len1),
    (1411, .bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.lit 8))),
    (1013, .var 1013), (1029, .var 1029), (1142, .var 1142), (1143, .var 1143), (1144, .var 1144)] ++ keepS2V

/-- The store past the side's last block to the next side's head. -/
def w1159vs1 : List (Nat × Sym) := [(1002, len1), (1083, len1), (32, .var 1020)] ++ keepS2V

/-- The store past the last side's last block to the levels. -/
def w1159vs2 : List (Nat × Sym) := [(1002, len1), (1083, len1)] ++ keepS2V

def end40 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 40) (.var 1004)) (.var 1029))

def w1159chk (s : Nat) (B : Cut2) (vs : List (Nat × Sym)) : List (Leaf → Bool) :=
  [fun lf => condIn end40 true lf && hasG (c1159 s) (c1065 s) [] (w1159vs0 s) lf && onlyR 7 lf,
   fun lf => condIn end40 false lf && hasG (c1159 s) B [] vs lf && onlyR 7 lf]

theorem w1159_chk0 : (run code jumpTargets cutsC (c1159 0).i (c1159 0).S).all
    (leavesOk (w1159chk 0 (c915 1) w1159vs1)) = true := by
  rw [w1159_0]; decide +kernel

theorem w1159_chk1 : (run code jumpTargets cutsC (c1159 1).i (c1159 1).S).all
    (leavesOk (w1159chk 1 (c915 2) w1159vs1)) = true := by
  rw [w1159_1]; decide +kernel

theorem w1159_chk2 : (run code jumpTargets cutsC (c1159 2).i (c1159 2).S).all
    (leavesOk (w1159chk 2 c1195 w1159vs2)) = true := by
  rw [w1159_2]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
