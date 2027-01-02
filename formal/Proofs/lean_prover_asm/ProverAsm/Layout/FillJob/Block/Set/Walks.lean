module

public import ProverAsm.Layout.FillJob.Block.Set.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Layout.FillJob.Set
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Layout.FillJob.Block.Reduce
import Elf.X64.Sym.Cfg.DecideFast
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Layout.FillJob.Block.Set.Cuts
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.DecideFast
public meta import ProverAsm.Bus.X64.LayoutTables.Leaf
public meta import ProverAsm.Layout.FillJob.Block.Buf
public meta import ProverAsm.Layout.FillJob.Block.Reduce
public meta import ProverAsm.Layout.FillJob.Set
import ProverAsm.Heavy

/-!
# `SET`'s block closure: the walks between its cuts (`Block.Set.Cuts`)

`wHd` from the start: the guard (`32 t ≥ nRows` or an empty block, to the end, 434), else the row count and the
first row's head (112). `wLoop` from a row's head: the chunk and the row's offset (`rowC`, a panic for an index out
of bounds); `wRow` the row's `pc` and its `Op`'s address (`opC`, a panic past the program); `wOp` the tag (a panic
if not `SET`'s), the immediate, then site 1. From each site's cuts, `wG s`, `wC s`, `wR s`, `wLo s`: the
site's value, then the next site (its `gpow[x]` load, its `Once` read and `OnceLock::initialize`'s call), or after
site 5 the row's eight words stored and the next row's head or the end. `wC s` also reaches `clmul`'s call and the
`TABLES` length checks' panics.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Contract.Layout
open ProverAsm.Bus.X64.LayoutTables (untouched)

set_option Elab.async false

@[expose] public section

/-- The jumps of the code, a hint for the walks: each use is checked against the code. The check of each walk would else look
for the labels of all earlier jumps again. After a change of the code, take the list from `jumpTable code`. -/
def jt : List (Nat × Nat) :=
  [(10, 518), (34, 45), (44, 518), (66, 434), (71, 434), (88, 112), (111, 434), (119, 556), (125, 559), (134, 553),
  (141, 528), (151, 178), (157, 217), (163, 255), (169, 293), (175, 90), (176, 377), (181, 418), (185, 332),
  (189, 546), (192, 549), (216, 158), (220, 421), (224, 344), (228, 546), (231, 549), (254, 164), (258, 424),
  (262, 355), (266, 546), (269, 549), (292, 170), (296, 427), (300, 366), (304, 546), (307, 549), (330, 90),
  (331, 377), (335, 568), (342, 158), (343, 217), (347, 568), (353, 164), (354, 255), (358, 566), (364, 170),
  (365, 293), (369, 568), (375, 90), (380, 430), (384, 412), (388, 546), (391, 549), (411, 94), (415, 568), (417, 92),
  (420, 182), (423, 221), (426, 259), (429, 297), (432, 381), (447, 465), (464, 36), (469, 460), (492, 449),
  (516, 506), (517, 449), (545, 573), (548, 570), (552, 570), (555, 562), (558, 562), (565, 573)]

sym_walk wHd := run code jt [112, 434] hd.i hd.S
sym_walk wLoop := run code jt cuts loopC.i loopC.S
sym_walk wRow := run code jt cuts rowC.i rowC.S
sym_walk wOp := run code jt cuts opC.i opC.S

sym_walk wG1 := run code jt cuts (gC 1).i (gC 1).S
sym_walk wC1 := run code jt cuts (cC 1).i (cC 1).S
sym_walk wR1 := run code jt cuts (rC 1).i (rC 1).S
sym_walk wLo1 := run code jt (loCuts 1) (loC 1).i (loC 1).S

sym_walk wG2 := run code jt cuts (gC 2).i (gC 2).S
sym_walk wC2 := run code jt cuts (cC 2).i (cC 2).S
sym_walk wR2 := run code jt cuts (rC 2).i (rC 2).S
sym_walk wLo2 := run code jt (loCuts 2) (loC 2).i (loC 2).S

sym_walk wG3 := run code jt cuts (gC 3).i (gC 3).S
sym_walk wC3 := run code jt cuts (cC 3).i (cC 3).S
sym_walk wR3 := run code jt cuts (rC 3).i (rC 3).S
sym_walk wLo3 := run code jt (loCuts 3) (loC 3).i (loC 3).S

sym_walk wG4 := run code jt cuts (gC 4).i (gC 4).S
sym_walk wC4 := run code jt cuts (cC 4).i (cC 4).S
sym_walk wR4 := run code jt cuts (rC 4).i (rC 4).S
sym_walk wLo4 := run code jt (loCuts 4) (loC 4).i (loC 4).S

sym_walk wG5 := run code jt cuts (gC 5).i (gC 5).S
sym_walk wC5 := run code jt cuts (cC 5).i (cC 5).S
sym_walk wR5 := run code jt cuts (rC 5).i (rC 5).S
sym_walk wLo5 := run code jt (loCuts 5) (loC 5).i (loC 5).S

/-! ## The calls of stop entries, each walked from `stopS` -/

sym_walk wStop544 := run code jt [] 544 stopS
sym_walk wStop564 := run code jt [] 564 stopS
sym_walk wStop572 := run code jt [] 572 stopS

/-! ## The edges: every leaf at a cut passes `edgeOk2`, and `clmul`'s call `callOk2`, its product's words in RAX and
RDX the ghosts 44, 45 -/

/-- `wHd`'s leaf 2 to `loopC`. -/
def σHd_2 : List (Nat × Sym) := [(26, (.lit 0)), (27, (.var 27)), (36, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.not
    (NativeRustcX64.SBool.cmp
      (NativeRustcX64.CmpOp.ult)
      (Width.W64)
      (NativeRustcX64.Sym.ite
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.var 47)
            (NativeRustcX64.Sym.var 46))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.var 47)
            (NativeRustcX64.Sym.var 49)))
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.add)
          (Width.W64)
          (NativeRustcX64.Sym.var 47)
          (NativeRustcX64.Sym.var 46))
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.add)
          (Width.W64)
          (NativeRustcX64.Sym.var 47)
          (NativeRustcX64.Sym.var 49)))
      (NativeRustcX64.Sym.lit 32)))
  (NativeRustcX64.Sym.lit 32)
  (NativeRustcX64.Sym.ite
    (NativeRustcX64.SBool.cmp
      (NativeRustcX64.CmpOp.ult)
      (Width.W64)
      (NativeRustcX64.Sym.bin
        (NativeRustcX64.BinOp.add)
        (Width.W64)
        (NativeRustcX64.Sym.var 47)
        (NativeRustcX64.Sym.var 46))
      (NativeRustcX64.Sym.bin
        (NativeRustcX64.BinOp.add)
        (Width.W64)
        (NativeRustcX64.Sym.var 47)
        (NativeRustcX64.Sym.var 49)))
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.add)
      (Width.W64)
      (NativeRustcX64.Sym.var 47)
      (NativeRustcX64.Sym.var 46))
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.add)
      (Width.W64)
      (NativeRustcX64.Sym.var 47)
      (NativeRustcX64.Sym.var 49))))), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64
          (.bin .shr .W64 (.bin .add .W64 (.lit 0) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64
          (.bin .add .W64 (.lit 0) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wHd_edges :
    (edgeOk2 σHd_2 hd loopC 6 wHd.S2 dirtyAll) = true := by
  heavy_decide

/-- `wLoop`'s leaf 2 to `rowC`. -/
def σLoop_2 : List (Nat × Sym) := [(37, (.load 6 8 8)), (51, (.bin .shl .W32 (.bin .and .W32 (.bin .add .W64
    (.var 26) (.var 27)) (.lit 16383)) (.lit 4))), (26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (23,
    (.bin .add .W64 (.load 6 8 8) (.bin .shl .W32 (.bin .and .W32 (.bin .add .W64 (.var 26) (.var 27)) (.lit 16383))
    (.lit 4))))]

theorem wLoop_edges :
    (edgeOk2 σLoop_2 loopC rowC 7 wLoop.S2 dirtyAll) = true := by
  heavy_decide

/-- `wRow`'s leaf 1 to `opC`. -/
def σRow_1 : List (Nat × Sym) := [(90, (.bin .add .W64 (.var 51) (.var 37))), (26, (.var 26)), (38, (.load 7 0 4)),
    (52, (.load 3 56 8)), (53, (.bin .shl .W64 (.bin .add .W64 (.load 7 0 4) (.bin .mul .W64 (.load 7 0 4) (.lit 2)))
    (.lit 4))), (54, (.bin .add .W64 (.load 3 56 8) (.bin .shl .W64 (.bin .add .W64 (.load 7 0 4) (.bin .mul .W64
    (.load 7 0 4) (.lit 2))) (.lit 4)))), (27, (.var 27)), (36, (.var 36)), (25, (.bin .add .W64 (.load 3 56 8)
    (.bin .shl .W64 (.bin .add .W64 (.load 7 0 4) (.bin .mul .W64 (.load 7 0 4) (.lit 2))) (.lit 4))))]

theorem wRow_edges :
    (edgeOk2 σRow_1 rowC opC 7 wRow.S1 dirtyAll) = true := by
  heavy_decide

/-- `wOp`'s leaf 2 to `cC1`. -/
def σOp_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.load 7 4 4)), (38, (.var 38)), (27,
    (.var 27)), (36, (.var 36)), (29, (.load 7 8 8)), (30, (.load 7 16 8)), (31, (.load 7 24 8)), (40, (.load 5 8 8)),
    (41, (.load 5 32 8))]

/-- `wOp`'s leaf 3 to `gC1`. -/
def σOp_3 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.load 7 4 4)), (38, (.var 38)), (42,
    (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (29, (.load 7 8 8)), (30,
    (.load 7 16 8)), (31, (.load 7 24 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 38) (.lit 8))))]

theorem wOp_edges :
    (edgeOk2 σOp_2 opC (cC 1) 7 wOp.S2 dirtyAll &&
      edgeOk2 σOp_3 opC (gC 1) 7 wOp.S3 dirtyAll) = true := by
  heavy_decide

/-- `wG1`'s leaf 1 to `cC2`. -/
def σG1_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (38, (.load 6 4 4)), (27,
    (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.load 7 0 8)), (40,
    (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG1`'s leaf 2 to `gC2`. -/
def σG1_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (38, (.load 6 4 4)), (42,
    (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.load 7 0 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 4 4) (.lit 8))))]

theorem wG1_edges :
    (edgeOk2 σG1_1 (gC 1) (cC 2) 7 wG1.S1 dirtyAll &&
      edgeOk2 σG1_2 (gC 1) (gC 2) 7 wG1.S2 dirtyAll) = true := by
  heavy_decide

/-- `wC1`'s leaf 1 to `loC1`. -/
def σC1_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (50, (.var 38)), (27, (.var 27)),
    (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))]

/-- `wC1`'s leaf 4 to `rC1`. -/
def σC1_4 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31))]

theorem wC1_edges :
    (edgeOk2 σC1_1 (cC 1) (loC 1) 8 wC1.S1 dirtyAll &&
      callOk2 σC1_4 [(.rax, 44), (.rdx, 45)] [] (cC 1) (rC 1) 7 wC1.S4 dirtyAll [] []) = true := by
  heavy_decide

/-- `wR1`'s leaf 0 to `gC2`. -/
def σR1_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (38, (.load 6 4 4)), (42,
    (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64
    (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64
    (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44))
    (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64
    (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64
    (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (39,
    (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 4 4) (.lit 8))))]

/-- `wR1`'s leaf 2 to `cC2`. -/
def σR1_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (38, (.load 6 4 4)), (27,
    (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.bin .xor .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45)
    (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61)))
    (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR1_edges :
    (edgeOk2 σR1_0 (rC 1) (gC 2) 7 wR1.S0 dirtyAll &&
      edgeOk2 σR1_2 (rC 1) (cC 2) 7 wR1.S2 dirtyAll) = true := by
  heavy_decide

/-- `wLo1`'s leaf 0 to `gC2`. -/
def σLo1_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (38, (.load 6 4 4)), (42,
    (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (39, (.bin .add .W64 (.load 3 40 8)
    (.bin .mul .W64 (.load 6 4 4) (.lit 8))))]

/-- `wLo1`'s leaf 2 to `cC2`. -/
def σLo1_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (38, (.load 6 4 4)), (27,
    (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.loadx 7 0 (.bin .mul .W64
    (.var 50) (.lit 8)) 8)), (41, (.load 5 32 8))]

theorem wLo1_edges :
    (edgeOk2 σLo1_0 (loC 1) (gC 2) 7 wLo1.S0 dirtyAll &&
      edgeOk2 σLo1_2 (loC 1) (cC 2) 8 wLo1.S2 dirtyAll) = true := by
  heavy_decide

/-- `wG2`'s leaf 1 to `cC3`. -/
def σG2_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.load 7 0 8)), (40, (.load 5 8 8)), (41,
    (.load 5 32 8))]

/-- `wG2`'s leaf 2 to `gC3`. -/
def σG2_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (42, (.load 3 40 8)), (43,
    (.var 43)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)),
    (33, (.load 7 0 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 28) (.lit 8))))]

theorem wG2_edges :
    (edgeOk2 σG2_1 (gC 2) (cC 3) 7 wG2.S1 dirtyAll &&
      edgeOk2 σG2_2 (gC 2) (gC 3) 7 wG2.S2 dirtyAll) = true := by
  heavy_decide

/-- `wC2`'s leaf 1 to `loC2`. -/
def σC2_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (50, (.var 38)), (27, (.var 27)),
    (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32))]

/-- `wC2`'s leaf 4 to `rC2`. -/
def σC2_4 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32))]

theorem wC2_edges :
    (edgeOk2 σC2_1 (cC 2) (loC 2) 8 wC2.S1 dirtyAll &&
      callOk2 σC2_4 [(.rax, 44), (.rdx, 45)] [] (cC 2) (rC 2) 7 wC2.S4 dirtyAll [] []) = true := by
  heavy_decide

/-- `wR2`'s leaf 0 to `gC3`. -/
def σR2_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (42, (.load 3 40 8)), (43,
    (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32,
    (.var 32)), (33, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64
    (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64
    (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44))
    (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64
    (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64
    (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (39,
    (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 28) (.lit 8))))]

/-- `wR2`'s leaf 2 to `cC3`. -/
def σR2_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.bin .xor .W64 (.bin .xor .W64
    (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45)
    (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61)))
    (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR2_edges :
    (edgeOk2 σR2_0 (rC 2) (gC 3) 7 wR2.S0 dirtyAll &&
      edgeOk2 σR2_2 (rC 2) (cC 3) 7 wR2.S2 dirtyAll) = true := by
  heavy_decide

/-- `wLo2`'s leaf 0 to `gC3`. -/
def σLo2_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (42, (.load 3 40 8)), (43,
    (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32,
    (.var 32)), (33, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (39, (.bin .add .W64 (.load 3 40 8)
    (.bin .mul .W64 (.var 28) (.lit 8))))]

/-- `wLo2`'s leaf 2 to `cC3`. -/
def σLo2_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.loadx 7 0 (.bin .mul .W64 (.var 50)
    (.lit 8)) 8)), (41, (.load 5 32 8))]

theorem wLo2_edges :
    (edgeOk2 σLo2_0 (loC 2) (gC 3) 7 wLo2.S0 dirtyAll &&
      edgeOk2 σLo2_2 (loC 2) (cC 3) 8 wLo2.S2 dirtyAll) = true := by
  heavy_decide

/-- `wG3`'s leaf 1 to `cC4`. -/
def σG3_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.load 7 0 8)), (38, (.load 6 8 4)), (27,
    (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33)),
    (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG3`'s leaf 2 to `gC4`. -/
def σG3_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.load 7 0 8)), (38, (.load 6 8 4)), (42,
    (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.var 32)), (33, (.var 33)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 8 4)
    (.lit 8))))]

theorem wG3_edges :
    (edgeOk2 σG3_1 (gC 3) (cC 4) 7 wG3.S1 dirtyAll &&
      edgeOk2 σG3_2 (gC 3) (gC 4) 7 wG3.S2 dirtyAll) = true := by
  heavy_decide

/-- `wC3`'s leaf 1 to `loC3`. -/
def σC3_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (50, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33))]

/-- `wC3`'s leaf 4 to `rC3`. -/
def σC3_4 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (28, (.var 28)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33))]

theorem wC3_edges :
    (edgeOk2 σC3_1 (cC 3) (loC 3) 8 wC3.S1 dirtyAll &&
      callOk2 σC3_4 [(.rax, 44), (.rdx, 45)] [] (cC 3) (rC 3) 7 wC3.S4 dirtyAll [] []) = true := by
  heavy_decide

/-- `wR3`'s leaf 0 to `gC4`. -/
def σR3_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.bin .xor .W64 (.bin .xor .W64
    (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45)
    (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61)))
    (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 8 4)), (42,
    (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.var 32)), (33, (.var 33)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 8 4)
    (.lit 8))))]

/-- `wR3`'s leaf 2 to `cC4`. -/
def σR3_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.bin .xor .W64 (.bin .xor .W64
    (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45)
    (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61)))
    (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 8 4)), (27, (.var 27)),
    (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33)), (40,
    (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR3_edges :
    (edgeOk2 σR3_0 (rC 3) (gC 4) 7 wR3.S0 dirtyAll &&
      edgeOk2 σR3_2 (rC 3) (cC 4) 7 wR3.S2 dirtyAll) = true := by
  heavy_decide

/-- `wLo3`'s leaf 0 to `gC4`. -/
def σLo3_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.loadx 7 0 (.bin .mul .W64 (.var 50)
    (.lit 8)) 8)), (38, (.load 6 8 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33)), (39, (.bin .add .W64
    (.load 3 40 8) (.bin .mul .W64 (.load 6 8 4) (.lit 8))))]

/-- `wLo3`'s leaf 2 to `cC4`. -/
def σLo3_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.loadx 7 0 (.bin .mul .W64 (.var 50)
    (.lit 8)) 8)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.var 32)), (33, (.var 33)), (41, (.load 5 32 8))]

theorem wLo3_edges :
    (edgeOk2 σLo3_0 (loC 3) (gC 4) 7 wLo3.S0 dirtyAll &&
      edgeOk2 σLo3_2 (loC 3) (cC 4) 8 wLo3.S2 dirtyAll) = true := by
  heavy_decide

/-- `wG4`'s leaf 0 to `gC5`. -/
def σG4_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.load 7 0 8)), (38,
    (.load 6 12 4)), (42, (.load 3 40 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31,
    (.var 31)), (32, (.var 32)), (33, (.var 33)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 12 4)
    (.lit 8))))]

/-- `wG4`'s leaf 2 to `cC5`. -/
def σG4_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.load 7 0 8)), (38,
    (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32,
    (.var 32)), (33, (.var 33)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wG4_edges :
    (edgeOk2 σG4_0 (gC 4) (gC 5) 7 wG4.S0 dirtyAll &&
      edgeOk2 σG4_2 (gC 4) (cC 5) 7 wG4.S2 dirtyAll) = true := by
  heavy_decide

/-- `wC4`'s leaf 1 to `loC4`. -/
def σC4_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (50, (.var 38)), (27, (.var 27)),
    (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33))]

/-- `wC4`'s leaf 4 to `rC4`. -/
def σC4_4 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (27, (.var 27)), (36, (.var 36)),
    (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33))]

theorem wC4_edges :
    (edgeOk2 σC4_1 (cC 4) (loC 4) 8 wC4.S1 dirtyAll &&
      callOk2 σC4_4 [(.rax, 44), (.rdx, 45)] [] (cC 4) (rC 4) 7 wC4.S4 dirtyAll [] []) = true := by
  heavy_decide

/-- `wR4`'s leaf 0 to `gC5`. -/
def σR4_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.bin .xor .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45)
    (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61)))
    (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 12 4)), (42,
    (.load 3 40 8)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32,
    (.var 32)), (33, (.var 33)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 12 4) (.lit 8))))]

/-- `wR4`'s leaf 2 to `cC5`. -/
def σR4_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.bin .xor .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45)
    (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61)))
    (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60))
    (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64
    (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 12 4)), (27, (.var 27)),
    (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33)), (40,
    (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR4_edges :
    (edgeOk2 σR4_0 (rC 4) (gC 5) 7 wR4.S0 dirtyAll &&
      edgeOk2 σR4_2 (rC 4) (cC 5) 7 wR4.S2 dirtyAll) = true := by
  heavy_decide

/-- `wLo4`'s leaf 0 to `gC5`. -/
def σLo4_0 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.loadx 7 0 (.bin .mul .W64
    (.var 50) (.lit 8)) 8)), (38, (.load 6 12 4)), (42, (.load 3 40 8)), (27, (.var 27)), (36, (.var 36)), (29,
    (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33)), (39, (.bin .add .W64
    (.load 3 40 8) (.bin .mul .W64 (.load 6 12 4) (.lit 8))))]

/-- `wLo4`'s leaf 2 to `cC5`. -/
def σLo4_2 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.loadx 7 0 (.bin .mul .W64
    (.var 50) (.lit 8)) 8)), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)),
    (31, (.var 31)), (32, (.var 32)), (33, (.var 33)), (41, (.load 5 32 8))]

theorem wLo4_edges :
    (edgeOk2 σLo4_0 (loC 4) (gC 5) 7 wLo4.S0 dirtyAll &&
      edgeOk2 σLo4_2 (loC 4) (cC 5) 8 wLo4.S2 dirtyAll) = true := by
  heavy_decide

/-- `wG5`'s leaf 1 to `loopC`. -/
def σG5_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24,
    (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64
    (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64
    (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wG5_edges :
    (edgeOk2 σG5_1 (gC 5) loopC 6 wG5.S0 dirtyAll) = true := by
  heavy_decide

/-- `wC5`'s leaf 1 to `loC5`. -/
def σC5_1 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.var 35)), (50, (.var 38)),
    (27, (.var 27)), (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33,
    (.var 33))]

/-- `wC5`'s leaf 4 to `rC5`. -/
def σC5_4 : List (Nat × Sym) := [(90, (.var 90)), (26, (.var 26)), (34, (.var 34)), (35, (.var 35)), (27, (.var 27)),
    (36, (.var 36)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31)), (32, (.var 32)), (33, (.var 33))]

theorem wC5_edges :
    (edgeOk2 σC5_1 (cC 5) (loC 5) 8 wC5.S1 dirtyAll &&
      callOk2 σC5_4 [(.rax, 44), (.rdx, 45)] [] (cC 5) (rC 5) 7 wC5.S4 dirtyAll [] []) = true := by
  heavy_decide

/-- `wR5`'s leaf 1 to `loopC`. -/
def σR5_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24,
    (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64
    (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64
    (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wR5_edges :
    (edgeOk2 σR5_1 (rC 5) loopC 6 wR5.S0 dirtyAll) = true := by
  heavy_decide

/-- `wLo5`'s leaf 1 to `loopC`. -/
def σLo5_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24,
    (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64
    (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64
    (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wLo5_edges :
    (edgeOk2 σLo5_1 (loC 5) loopC 6 wLo5.S0 dirtyAll) = true := by
  heavy_decide

/-! ## The leaves' writes: in the frame region, none to the live slots, none to the buffer but at a row's end -/

/-- A leaf's writes lie in the frame region and miss the live slots, and the buffer when `buf` (`Shape.frameOk`). -/
abbrev frameOk (buf : Bool) (S : SState) : Bool := shape.frameOk buf S

/-- The end's RSP, past the guard. -/
theorem wHd_rsp : wHd.S0.reg .rsp = some (.ptr 0 8) := by heavy_decide

/-- The arguments of the sites' `clmul` calls: `TABLES[0][x mod 2^16]` and `TABLES[1][x / 2^16]`. -/
theorem wC_args :
    wC1.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx 1) (.lit 8)) 8) ∧
      wC1.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx 1) (.lit 8)) 8) ∧
    wC2.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx 2) (.lit 8)) 8) ∧
      wC2.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx 2) (.lit 8)) 8) ∧
    wC3.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx 3) (.lit 8)) 8) ∧
      wC3.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx 3) (.lit 8)) 8) ∧
    wC4.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx 4) (.lit 8)) 8) ∧
      wC4.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx 4) (.lit 8)) 8) ∧
    wC5.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx 5) (.lit 8)) 8) ∧
      wC5.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx 5) (.lit 8)) 8) := by
  heavy_decide

/-- Site 5's stores of the row: its eight values at `288 + 256 c + 8 j` in the frame region; RSP 8 into it. -/
theorem w5_stores :
    Block.storesOk wG5.S0.mem 0 288 (.var 26) (rowS (.load 7 0 8)) = true ∧
      Block.storesOk wR5.S0.mem 0 288 (.var 26) (rowS (Block.redS (.var 44) (.var 45))) = true ∧
      Block.storesOk wLo5.S0.mem 0 288 (.var 26) (rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)) = true ∧
      wG5.S0.reg .rsp = some (.ptr 0 8) ∧ wR5.S0.reg .rsp = some (.ptr 0 8) ∧ wLo5.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- RSP at the sites' `clmul` calls. -/
theorem wC_rsp :
    wC1.S4.reg .rsp = some (.ptr 0 0) ∧ wC2.S4.reg .rsp = some (.ptr 0 0) ∧ wC3.S4.reg .rsp = some (.ptr 0 0) ∧
      wC4.S4.reg .rsp = some (.ptr 0 0) ∧ wC5.S4.reg .rsp = some (.ptr 0 0) := by
  heavy_decide

theorem wHd_frame :
    (frameOk true wHd.S0 &&
      frameOk true wHd.S1 &&
      frameOk true wHd.S2) = true := by
  heavy_decide

theorem wLoop_frame :
    (frameOk true wLoop.S0 &&
      frameOk true wLoop.S1 &&
      frameOk true wLoop.S2) = true := by
  heavy_decide


theorem wRow_frame :
    (frameOk true wRow.S0 &&
      frameOk true wRow.S1) = true := by
  heavy_decide

theorem wRow_stops :
    wRow.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem wOp_frame :
    (frameOk true wOp.S0 &&
      frameOk true wOp.S1 &&
      frameOk true wOp.S2 &&
      frameOk true wOp.S3) = true := by
  heavy_decide

theorem wOp_stops :
    wOp.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem wG1_frame :
    (frameOk true wG1.S0 &&
      frameOk true wG1.S1 &&
      frameOk true wG1.S2) = true := by
  heavy_decide

theorem wC1_frame :
    (frameOk true wC1.S0 &&
      frameOk true wC1.S1 &&
      frameOk true wC1.S2 &&
      frameOk true wC1.S3 &&
      frameOk true wC1.S4) = true := by
  heavy_decide


theorem wR1_frame :
    (frameOk true wR1.S0 &&
      frameOk true wR1.S1 &&
      frameOk true wR1.S2) = true := by
  heavy_decide

theorem wLo1_frame :
    (frameOk true wLo1.S0 &&
      frameOk true wLo1.S1 &&
      frameOk true wLo1.S2) = true := by
  heavy_decide

theorem wG2_frame :
    (frameOk true wG2.S0 &&
      frameOk true wG2.S1 &&
      frameOk true wG2.S2) = true := by
  heavy_decide

theorem wC2_frame :
    (frameOk true wC2.S0 &&
      frameOk true wC2.S1 &&
      frameOk true wC2.S2 &&
      frameOk true wC2.S3 &&
      frameOk true wC2.S4) = true := by
  heavy_decide


theorem wR2_frame :
    (frameOk true wR2.S0 &&
      frameOk true wR2.S1 &&
      frameOk true wR2.S2) = true := by
  heavy_decide

theorem wLo2_frame :
    (frameOk true wLo2.S0 &&
      frameOk true wLo2.S1 &&
      frameOk true wLo2.S2) = true := by
  heavy_decide

theorem wG3_frame :
    (frameOk true wG3.S0 &&
      frameOk true wG3.S1 &&
      frameOk true wG3.S2) = true := by
  heavy_decide

theorem wC3_frame :
    (frameOk true wC3.S0 &&
      frameOk true wC3.S1 &&
      frameOk true wC3.S2 &&
      frameOk true wC3.S3 &&
      frameOk true wC3.S4) = true := by
  heavy_decide


theorem wR3_frame :
    (frameOk true wR3.S0 &&
      frameOk true wR3.S1 &&
      frameOk true wR3.S2) = true := by
  heavy_decide

theorem wLo3_frame :
    (frameOk true wLo3.S0 &&
      frameOk true wLo3.S1 &&
      frameOk true wLo3.S2) = true := by
  heavy_decide

theorem wG4_frame :
    (frameOk true wG4.S0 &&
      frameOk true wG4.S1 &&
      frameOk true wG4.S2) = true := by
  heavy_decide

theorem wC4_frame :
    (frameOk true wC4.S0 &&
      frameOk true wC4.S1 &&
      frameOk true wC4.S2 &&
      frameOk true wC4.S3 &&
      frameOk true wC4.S4) = true := by
  heavy_decide


theorem wR4_frame :
    (frameOk true wR4.S0 &&
      frameOk true wR4.S1 &&
      frameOk true wR4.S2) = true := by
  heavy_decide

theorem wLo4_frame :
    (frameOk true wLo4.S0 &&
      frameOk true wLo4.S1 &&
      frameOk true wLo4.S2) = true := by
  heavy_decide

theorem wG5_frame :
    (frameOk false wG5.S0) = true := by
  heavy_decide

theorem wC5_frame :
    (frameOk true wC5.S0 &&
      frameOk true wC5.S1 &&
      frameOk true wC5.S2 &&
      frameOk true wC5.S3 &&
      frameOk true wC5.S4) = true := by
  heavy_decide


theorem wR5_frame :
    (frameOk false wR5.S0) = true := by
  heavy_decide

theorem wLo5_frame :
    (frameOk false wLo5.S0) = true := by
  heavy_decide

end

end ProverAsm.Layout.FillJob.Block.Set
