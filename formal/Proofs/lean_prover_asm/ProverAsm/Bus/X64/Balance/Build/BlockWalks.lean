module

public import ProverAsm.Bus.X64.Balance.Build.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Build.Cuts
public meta import ProverAsm.Bus.X64.Balance.Build.LevChk
public meta import ProverAsm.Bus.X64.Balance.Samples
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public meta import ProverAsm.Bus.X64.Balance.Build.Walks

/-!
# `prove_balance`'s blocks' loop: the walks

The walks from a block's head (1065) to the store past it (1159), what their leaves are (`walkB`), and the checks on
them: the ghosts each edge gives, the words the frame gets, the conditions met.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open ProverAsm.Bus.X64.Balance.Forms (wordsChk)

set_option Elab.async false

@[expose] public section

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

/-- `push_terms`' arguments: the coordinate, the weight's copy, the columns' count, the terms' `Vec`, the constant
part. -/
def argsPT : List (Reg64 × Sym) :=
  [(.rdi, .var 34), (.rsi, .ptr 0 280), (.rdx, .var 25), (.rcx, .ptr 0 1400), (.r8, .ptr 0 2088)]

theorem w1109_0_ok : (run code jumpTargets cutsC (c1109 0).i (c1109 0).S).all (walkB (c1109 0)
    [.callTo { B := (c1119 0), p := 7, res := [], args := argsPT, clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
    [(0, 1400, 1174), (0, 1408, 1175), (0, 1416, 1176), (0, 2088, 1260), (0, 2096, 1261), (0, 2104, 1262)] }]) =
    true := by
  rw [w1109_0]; decide +kernel

theorem w1109_1_ok : (run code jumpTargets cutsC (c1109 1).i (c1109 1).S).all (walkB (c1109 1)
    [.callTo { B := (c1119 1), p := 7, res := [], args := argsPT, clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
    [(0, 1400, 1174), (0, 1408, 1175), (0, 1416, 1176), (0, 2088, 1260), (0, 2096, 1261), (0, 2104, 1262)] }]) =
    true := by
  rw [w1109_1]; decide +kernel

theorem w1109_2_ok : (run code jumpTargets cutsC (c1109 2).i (c1109 2).S).all (walkB (c1109 2)
    [.callTo { B := (c1119 2), p := 7, res := [], args := argsPT, clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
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
    .callTo { B := (c1157 0), p := 7, res := [], args := [(.rdi, .ptr 0 656)],
              clim := [(0, 656, 672)], resM := [(0, 656, 1081), (0, 664, 1082)] }])
        = true := by
  rw [w1138_0]; decide +kernel

theorem w1138_1_ok : (run code jumpTargets cutsC (c1138 1).i (c1138 1).S).all (walkB (c1138 1)
    [.edge (c1159 1) 7,
    .callTo { B := (c1157 1), p := 7, res := [], args := [(.rdi, .ptr 0 656)],
              clim := [(0, 656, 672)], resM := [(0, 656, 1081), (0, 664, 1082)] }])
        = true := by
  rw [w1138_1]; decide +kernel

theorem w1138_2_ok : (run code jumpTargets cutsC (c1138 2).i (c1138 2).S).all (walkB (c1138 2)
    [.edge (c1159 2) 7,
    .callTo { B := (c1157 2), p := 7, res := [], args := [(.rdi, .ptr 0 656)],
              clim := [(0, 656, 672)], resM := [(0, 656, 1081), (0, 664, 1082)] }])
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
   fun lf => missesR [8] lf && condIn (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0)) true lf &&
     condIn (inOffs s 31) false lf && hasG (c1065 s) (c1138 s) [] w1065vs0 lf && frameOnly lf,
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

/-- The weight copied to `272(%rsp)`. -/
def wtW : List Write := [⟨0, 280, 8, .load 7 0 8⟩, ⟨0, 288, 8, .load 7 8 8⟩, ⟨0, 296, 8, .load 7 16 8⟩]

/-- The leaf writes none of the `n` bytes of the frame from region offset `o`. -/
def frameFree (o n : Nat) (lf : Leaf) : Bool := (List.range n).all fun t => (findWrite 0 (o + t) lf.S.mem).isNone

def w1109chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => hasG (c1109 s) (c1119 s) [1174, 1175, 1176, 1260, 1261, 1262] w1109vs lf && frameOnly lf &&
    lf.stop == .call ProverAsm.Contract.Bus.Callees.pushTermsLabel 1119 && frameFree 1400 24 lf &&
    frameFree 2088 24 lf && wordsChk lf.S false wtW]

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

/-- The `LeafBlock`'s fields before the push: RBX (31) its offset, R13 (34), R14 (35) and R15 (36) its terms' length,
buffer and capacity, `112` and `120(%rsp)` (1014, 1015) its `kappa` and rows, `272(%rsp)` (1034 to 1036) its constant
part. -/
def fieldsV : List (Nat × Sym) :=
  [(31, .load 7 0 8), (34, .var 1176), (35, .var 1175), (36, .var 1174), (1014, .load 8 24 8), (1015, .load 8 32 8),
    (1034, .var 1260), (1035, .var 1261), (1036, .var 1262)]

/-- The ghosts `fieldsV` gives. -/
def fieldsG : List Nat := [31, 34, 35, 36, 1014, 1015, 1034, 1035, 1036]

/-- To the store (1159) with room: RBP (32) the block, R12 (33) the weights' count, region 7 (1414) the slot. -/
def w1138vs0 : List (Nat × Sym) :=
  fieldsV ++ [(32, .var 31), (33, .var 32), (1414, slot 1001)] ++ keepBV ++ keepSV

/-- To `grow_one` (1157), the blocks' `Vec` full. -/
def w1138vs1 : List (Nat × Sym) :=
  fieldsV ++ [(32, .var 31), (33, .var 32)] ++ keepBV ++ (keepA ++ [1001, 1002]).map fun j => (j, .var j)

def fullV : SBool := .not (.cmp .eq .W64 (.var 1002) (.var 1081))

def w1138chk (s : Nat) : List (Leaf → Bool) :=
  [fun lf => missesR [8] lf && condIn fullV true lf && hasG (c1138 s) (c1159 s) [] w1138vs0 lf && frameOnly lf,
   fun lf => missesR [8] lf && condIn fullV false lf && hasG (c1138 s) (c1157 s) [1081, 1082] w1138vs1 lf && frameOnly
       lf && lf.stop == .call ProverAsm.Contract.Bus.BalanceCallees.leafBlockGrowOneLabel 1157 && frameFree 656 16 lf]

theorem w1138_chk0 : (run code jumpTargets cutsC (c1138 0).i (c1138 0).S).all (leavesOk (w1138chk 0)) = true := by
  rw [w1138_0]; decide +kernel

theorem w1138_chk1 : (run code jumpTargets cutsC (c1138 1).i (c1138 1).S).all (leavesOk (w1138chk 1)) = true := by
  rw [w1138_1]; decide +kernel

theorem w1138_chk2 : (run code jumpTargets cutsC (c1138 2).i (c1138 2).S).all (leavesOk (w1138chk 2)) = true := by
  rw [w1138_2]; decide +kernel

/-- After `grow_one`: `8(%rsp)` (1001) the new buffer, region 7 the slot. -/
def w1157vs : List (Nat × Sym) :=
  fieldsG.map (fun j => (j, Sym.var j)) ++ [(1001, .var 1082), (1414, slot 1082), (32, .var 32), (33, .var 33)] ++
    keepBV ++
    (keepA ++ [1002, 1081, 1082]).map fun j => (j, .var j)

def w1157chk (s : Nat) : List (Leaf → Bool) := [fun lf => hasG (c1157 s) (c1159 s) [] w1157vs lf && frameOnly lf]

theorem w1157_chk0 : (run code jumpTargets cutsC (c1157 0).i (c1157 0).S).all (leavesOk (w1157chk 0)) = true := by
  rw [w1157_0]; decide +kernel

theorem w1157_chk1 : (run code jumpTargets cutsC (c1157 1).i (c1157 1).S).all (leavesOk (w1157chk 1)) = true := by
  rw [w1157_1]; decide +kernel

theorem w1157_chk2 : (run code jumpTargets cutsC (c1157 2).i (c1157 2).S).all (leavesOk (w1157chk 2)) = true := by
  rw [w1157_2]; decide +kernel

/-- **The `LeafBlock` the store writes** at the slot (region 7), 88 bytes: its terms' `Vec`, side `s`, its offset,
`kappa` and rows, its constant part, `onto` clear. -/
def lbW (s : Nat) : List Write :=
  [⟨7, 0, 8, .var 36⟩, ⟨7, 8, 8, .var 35⟩, ⟨7, 16, 8, .var 34⟩, ⟨7, 24, 8, .lit s⟩, ⟨7, 32, 8, .var 31⟩,
    ⟨7, 40, 8, .var 1014⟩, ⟨7, 48, 8, .var 1015⟩, ⟨7, 56, 8, .var 1034⟩, ⟨7, 64, 8, .var 1035⟩, ⟨7, 72, 8, .var 1036⟩,
    ⟨7, 80, 1, .lit 0⟩]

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
  [fun lf => condIn end40 true lf && hasG (c1159 s) (c1065 s) [] (w1159vs0 s) lf && onlyR 7 lf &&
     wordsChk lf.S false (lbW s),
   fun lf => condIn end40 false lf && hasG (c1159 s) B [] vs lf && onlyR 7 lf && wordsChk lf.S false (lbW s)]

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
