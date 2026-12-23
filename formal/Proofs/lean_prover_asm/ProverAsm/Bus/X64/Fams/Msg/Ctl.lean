module

public import ProverAsm.Bus.X64.Fams.Msg.Cuts
public import ProverAsm.Bus.X64.Fams.Search
public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Rms.Runs
public import ProverAsm.Bus.X64.Rms.Blocks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Cuts
public meta import ProverAsm.Bus.X64.Fams.Search
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import ProverAsm.Bus.X64.Rms.Runs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the message part's walks outside the pair's body

From `ms` through the second search (`wMs`, `wP2`, `wF2`) and the setup (`wE2`); the runs' loop (`w427`,
`w440`); the blocks' head (`w459`); the pairs' loop's head and its bounds checks (`w994`, `w1004`). Each
leaf at a cut, its edge checked, its `σ` `Rms.σE`'s: each region new at the target its base the value
its pointer has in the leaf, then the ghosts from 34 on.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE lkAll keeps totG run0)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wMs := run code jumpTargets [p2.i, f2.i, e2.i] ms.i ms.S
sym_walk wP2 := run code jumpTargets [p2.i, f2.i] p2.i p2.S
sym_walk wF2 := run code jumpTargets [e2.i] f2.i f2.S
sym_walk wE2 := run code jumpTargets [r427.i, f1243.i] e2.i e2.S
sym_walk w427 := run code jumpTargets [r427.i, q440.i, k459.i, f1243.i] r427.i r427.S
sym_walk w440 := run code jumpTargets [r427.i, k459.i, f1243.i] q440.i q440.S
sym_walk w459 := run code jumpTargets [h994.i, e1034.i] k459.i k459.S
sym_walk w994 := run code jumpTargets [k1004.i, p1315.i, p1352.i] h994.i h994.S
sym_walk w1004 := run code jumpTargets [b501s.i, b501o.i, p1322.i] k1004.i k1004.S

public section

theorem eMs_0 : edgeOk2 (σE wMs.S0 e2 17 34) ms e2 17 wMs.S0 limM = true := by
  decide +kernel

theorem eMs_1 : edgeOk2 (σE wMs.S1 p2 17 34) ms p2 17 wMs.S1 limM = true := by
  decide +kernel

theorem eMs_2 : edgeOk2 (σE wMs.S2 f2 17 34) ms f2 17 wMs.S2 limM = true := by
  decide +kernel

theorem eP2_0 : edgeOk2 (σE wP2.S0 p2 17 34) p2 p2 17 wP2.S0 limM = true := by
  decide +kernel

theorem eP2_1 : edgeOk2 (σE wP2.S1 f2 17 34) p2 f2 17 wP2.S1 limM = true := by
  decide +kernel

theorem eF2_0 : edgeOk2 (σE wF2.S0 e2 17 34) f2 e2 17 wF2.S0 limM = true := by
  decide +kernel

theorem eE2_0 : edgeOk2 (σE wE2.S0 f1243 17 34) e2 f1243 17 wE2.S0 limM = true := by
  decide +kernel

theorem eE2_1 : edgeOk2 (σE wE2.S1 r427 17 34) e2 r427 17 wE2.S1 limM = true := by
  decide +kernel

theorem e427_0 : edgeOk2 (σE w427.S0 f1243 17 34) r427 f1243 17 w427.S0 limM = true := by
  decide +kernel

theorem e427_1 : edgeOk2 (σE w427.S0 r427 17 34) r427 r427 17 w427.S0 limM = true := by
  decide +kernel

theorem e427_2 : edgeOk2 (σE w427.S1 k459 17 34) r427 k459 17 w427.S1 limM = true := by
  decide +kernel

theorem e427_3 : edgeOk2 (σE w427.S2 q440 17 34) r427 q440 17 w427.S2 limM = true := by
  decide +kernel

theorem e440_0 : edgeOk2 (σE w440.S0 f1243 17 34) q440 f1243 17 w440.S0 limM = true := by
  decide +kernel

theorem e440_1 : edgeOk2 (σE w440.S0 r427 17 34) q440 r427 17 w440.S0 limM = true := by
  decide +kernel

theorem e440_2 : edgeOk2 (σE w440.S1 f1243 17 34) q440 f1243 17 w440.S1 limM = true := by
  decide +kernel

theorem e440_3 : edgeOk2 (σE w440.S1 r427 17 34) q440 r427 17 w440.S1 limM = true := by
  decide +kernel

theorem e440_4 : edgeOk2 (σE w440.S2 k459 17 34) q440 k459 17 w440.S2 limM = true := by
  decide +kernel

theorem e459_0 : edgeOk2 (σE w459.S0 e1034 17 34) k459 e1034 17 w459.S0 limM = true := by
  decide +kernel

theorem e459_1 : edgeOk2 (σE w459.S1 h994 17 34) k459 h994 17 w459.S1 limM = true := by
  decide +kernel

theorem e994_0 : edgeOk2 (σE w994.S0 p1352 17 34) h994 p1352 17 w994.S0 limM = true := by
  decide +kernel

theorem e994_1 : edgeOk2 (σE w994.S1 p1315 17 34) h994 p1315 17 w994.S1 limM = true := by
  decide +kernel

theorem e994_2 : edgeOk2 (σE w994.S1 k1004 17 34) h994 k1004 17 w994.S1 limM = true := by
  decide +kernel

theorem e1004_0 : edgeOk2 (σE w1004.S0 b501o 18 34) k1004 b501o 18 w1004.S0 limM = true := by
  decide +kernel

theorem e1004_1 : edgeOk2 (σE w1004.S1 p1322 17 34) k1004 p1322 17 w1004.S1 limM = true := by
  decide +kernel

theorem e1004_2 : edgeOk2 (σE w1004.S2 b501s 18 34) k1004 b501s 18 w1004.S2 limM = true := by
  decide +kernel

/-! ## The second search's edges' values

As the first search's (`Fams.Search`): the identity pairs' runs' `Vec` header region 14, the key
`first`. -/

@[expose] def σMs0 : List (Nat × Sym) := [(62, ptrS 14), (61, lenS 14), (36, lenS 14), (60, .var 60)]
@[expose] def σMs1 : List (Nat × Sym) :=
  [(39, .bin .add .W64 (ptrS 14) (shl4S (halfS (lenS 14)))), (62, ptrS 14), (61, lenS 14), (34, .lit 0),
    (35, halfS (lenS 14)), (36, halfS (lenS 14)), (37, lenS 14), (38, shl4S (halfS (lenS 14))), (60, .var 60)]
@[expose] def σMs2 : List (Nat × Sym) :=
  [(39, .bin .add .W64 (ptrS 14) (.lit 0)), (62, ptrS 14), (61, lenS 14), (36, .lit 0), (38, .lit 0), (60, .var 60)]
@[expose] def σP2a : List (Nat × Sym) :=
  [(39, .bin .add .W64 (.var 62) (shl4S (midS first))), (62, .var 62), (61, .var 61), (34, baseS first),
    (35, halfS szS), (36, midS first), (37, szS), (38, shl4S (midS first)), (60, .var 60)]
@[expose] def σP2b : List (Nat × Sym) :=
  [(39, .bin .add .W64 (.var 62) (shl4S (baseS first))), (62, .var 62), (61, .var 61), (36, baseS first),
    (38, shl4S (baseS first)), (60, .var 60)]
@[expose] def σF2a : List (Nat × Sym) := [(62, .var 62), (61, .var 61), (36, finS first), (60, .var 60)]

theorem σMs_0 : σE wMs.S0 e2 17 34 = σMs0 := by decide +kernel
theorem σMs_1 : σE wMs.S1 p2 17 34 = σMs1 := by decide +kernel
theorem σMs_2 : σE wMs.S2 f2 17 34 = σMs2 := by decide +kernel
theorem σP2_0 : σE wP2.S0 p2 17 34 = σP2a := by decide +kernel
theorem σP2_1 : σE wP2.S1 f2 17 34 = σP2b := by decide +kernel
theorem σF2_0 : σE wF2.S0 e2 17 34 = σF2a := by decide +kernel

/-! ## The setup's edges' values -/


/-- The `SplitEq`'s low bits, masked as the code shifts by them. -/
@[expose] def lbF : Sym := .bin .and .W32 (.load 16 0 8) (.lit 63)

/-- The stage less `3072 · index` (`192 · first`), as the code computes it. -/
@[expose] def stgS : Sym :=
  .bin .add .W64 (.lit 712) (.bin .add .W64 (.ptr 7 0) (.un .neg .W64 (.bin .add .W64
    (.bin .shl .W64 (.var 3) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.var 3) (.lit 10)) (.lit 2)))))

/-- The setup's words: the runs' cursor, flag and position, the runs' end, the `SplitEq`'s, the
stage's, `-8 · first`. -/
@[expose] def setL : List (Nat × Sym) :=
  [(101, .lit 0), (100, .bin .add .W64 (.var 62) (shl4S (.var 36))), (102, first),
    (56, .bin .add .W64 (.var 62) (shl4S (.var 61))), (57, .load 15 40 8), (51, .load 15 16 8), (39, stgS),
    (40, .load 15 32 8), (41, lbF), (46, .load 15 8 8), (47, .bin .shl .W64 (.lit 18446744073709551615) lbF),
    (53, .un .neg .W64 (.bin .shl .W64 (.var 3) (.lit 7)))]

theorem tE2_427 : lkAll (σE wE2.S1 r427 17 34) (setL ++ (List.range 12).map fun j => (120 + j, .lit 0)) &&
    keeps (σE wE2.S1 r427 17 34) [22, 32, 33, 60] = true := by
  decide +kernel

theorem dE2_427 : (List.range 14).all (fun j => (σE wE2.S1 r427 17 34).lookup (18 + j) == none) = true := by
  decide +kernel

theorem cE2_427 : (e2.dirty ++ limM).all (covered (σE wE2.S1 r427 17 34) [] e2 r427) = true := by
  decide +kernel

theorem tE2_1243 : lkAll (σE wE2.S0 f1243 17 34) ((106, .load 2 56 8) :: (List.range 12).map fun j => (120 + j, .lit 0)) &&
    keeps (σE wE2.S0 f1243 17 34) [22, 32, 33, 60] = true := by
  decide +kernel

theorem dE2_1243 : (List.range 14).all (fun j => (σE wE2.S0 f1243 17 34).lookup (18 + j) == none) = true := by
  decide +kernel

theorem cE2_1243 : (e2.dirty ++ limM).all (covered (σE wE2.S0 f1243 17 34) [] e2 f1243) = true := by
  decide +kernel

/-! ## The runs' loop's edges' values -/

/-- The loops' words' ghosts (`LF`), and the task's. -/
@[expose] def lfG : List Nat := [22, 32, 33, 60, 56, 57, 51, 40, 41, 46, 47, 39, 53]

/-- What `fstep` reads of an edge's `σ`: the ghosts 18 to 31 kept, the dirty ranges covered. -/
@[expose] def fOk (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  (List.range 14).all (fun j => σ.lookup (18 + j) == none) && (A.dirty ++ limM).all (covered σ [] A B)

theorem fOk.ok {σ : List (Nat × Sym)} {A B : Cut2} (h : fOk σ A B = true) :
    (List.range 14).all (fun j => σ.lookup (18 + j) == none) = true ∧
      (A.dirty ++ limM).all (covered σ [] A B) = true := Eq.mp (Bool.and_eq_true _ _) h

theorem t427_f : lkAll (σE w427.S0 f1243 17 34) [(106, .load 2 56 8)] && keeps (σE w427.S0 f1243 17 34) (lfG ++ totG) &&
    fOk (σE w427.S0 f1243 17 34) r427 f1243 = true := by decide +kernel

theorem t427_k : lkAll (σE w427.S1 k459 17 34) ([(54, .var 102), (42, .var 32), (37, .var 100),
    (38, ProverAsm.Bus.X64.Rms.peekS 56), (43, .var 101), (48, ProverAsm.Bus.X64.Rms.doneS 56)] ++ run0) &&
    keeps (σE w427.S1 k459 17 34) (lfG ++ totG) && fOk (σE w427.S1 k459 17 34) r427 k459 = true := by decide +kernel

theorem t427_q : lkAll (σE w427.S2 q440 17 34) [(104, ProverAsm.Bus.X64.Rms.peekS 56),
    (48, ProverAsm.Bus.X64.Rms.doneS 56), (43, .var 101)] &&
    keeps (σE w427.S2 q440 17 34) ([100, 102] ++ lfG ++ totG) && fOk (σE w427.S2 q440 17 34) r427 q440 = true := by
  decide +kernel

theorem t440_f : lkAll (σE w440.S0 f1243 17 34) [(106, .load 2 56 8)] && keeps (σE w440.S0 f1243 17 34) (lfG ++ totG) &&
    fOk (σE w440.S0 f1243 17 34) q440 f1243 = true := by decide +kernel

theorem t440_r : lkAll (σE w440.S0 r427 17 34) [(101, .lit 0), (103, .ptr 17 0),
    (100, ProverAsm.Bus.X64.Rms.advS (.var 43) (.var 48) (.var 100)),
    (102, ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 8 8))] && keeps (σE w440.S0 r427 17 34) (lfG ++ totG) &&
    fOk (σE w440.S0 r427 17 34) q440 r427 = true := by decide +kernel

theorem t440_k : lkAll (σE w440.S2 k459 17 34) ([(54, .var 102), (42, ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 0 8)),
    (37, .var 100), (38, .ptr 17 0)] ++ run0) &&
    keeps (σE w440.S2 k459 17 34) ([43, 48] ++ lfG ++ totG) && fOk (σE w440.S2 k459 17 34) q440 k459 = true := by
  decide +kernel


/-! ## The blocks' loop's edges' values -/

/-- The block of the pair in R13 (ghost 54), the next block's start, the block's end, as the code
computes them. -/
@[expose] def blk4 : Sym := .bin .shr .W64 (.var 54) (.var 41)
@[expose] def next4 : Sym := .bin .shl .W64 (.bin .add .W64 blk4 (.lit 1)) (.var 41)
@[expose] def bend4 : Sym := ProverAsm.Bus.X64.Rms.minS next4 (.var 42)

/-- The run's words the blocks' loop keeps: the cursor, the run, its end, the flag, the done byte. -/
@[expose] def runKG : List Nat := [37, 38, 42, 43, 48]

/-- The block's words: its end, the next block's start, the block. -/
@[expose] def blkKG : List Nat := [52, 44, 45]

/-- The pair's words: the pair, `8 (pair - first)`, `2 pair + 1`, its row in the stage. -/
@[expose] def pairKG : List Nat := [54, 61, 62, 63]

theorem t459_h : lkAll (σE w459.S1 h994 17 34) [(54, .var 54),
      (61, .bin .add .W64 (.var 53) (.bin .mul .W64 (.var 54) (.lit 8))),
      (62, .bin .add .W64 (.bin .mul .W64 (.var 54) (.lit 2)) (.lit 1)),
      (63, .bin .add .W64 (.var 39) (.bin .shl .W64 (.bin .add .W64 (.var 54) (.bin .mul .W64 (.var 54) (.lit 2)))
        (.lit 6))), (52, bend4), (44, next4), (45, blk4)] &&
    lkAll (σE w459.S1 h994 17 34) (ProverAsm.Bus.X64.Rms.accG.map fun j => (j, .lit 0)) &&
    keeps (σE w459.S1 h994 17 34) (lfG ++ totG ++ ProverAsm.Bus.X64.Rms.runG ++ runKG) &&
    fOk (σE w459.S1 h994 17 34) k459 h994 = true := by decide +kernel

theorem t994_k : lkAll (σE w994.S1 k1004 17 34) [(108, loAt)] &&
    keeps (σE w994.S1 k1004 17 34) (pairKG ++ blkKG ++ ProverAsm.Bus.X64.Rms.accG ++ lfG ++ totG ++
      ProverAsm.Bus.X64.Rms.runG ++ runKG) &&
    fOk (σE w994.S1 k1004 17 34) h994 k1004 = true := by decide +kernel

theorem f994_p : fOk (σE w994.S0 p1352 17 34) h994 p1352 = true := by decide +kernel

theorem t1004_s : lkAll (σE w1004.S2 b501s 18 34) [(109, .var 63),
      (111, .load 17 0 8), (112, .load 17 8 8), (113, .load 17 16 8)] &&
    lkAll (σE w1004.S2 b501s 18 34) [(110, .bin .add .W64 (.var 63) (.lit 96))] &&
    keeps (σE w1004.S2 b501s 18 34) ([108] ++ pairKG ++ blkKG ++ ProverAsm.Bus.X64.Rms.accG ++ lfG ++ totG ++
      ProverAsm.Bus.X64.Rms.runG ++ runKG) &&
    fOk (σE w1004.S2 b501s 18 34) k1004 b501s = true := by decide +kernel

theorem t1004_o : lkAll (σE w1004.S0 b501o 18 34) [(109, .var 63),
      (111, .load 17 0 8), (112, .load 17 8 8), (113, .load 17 16 8)] &&
    keeps (σE w1004.S0 b501o 18 34) ([108] ++ pairKG ++ blkKG ++ ProverAsm.Bus.X64.Rms.accG ++ lfG ++ totG ++
      ProverAsm.Bus.X64.Rms.runG ++ runKG) &&
    fOk (σE w1004.S0 b501o 18 34) k1004 b501o = true := by decide +kernel

end

end ProverAsm.Bus.X64.Fams
