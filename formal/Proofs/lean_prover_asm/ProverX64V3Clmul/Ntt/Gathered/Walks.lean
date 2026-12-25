module

public import ProverX64V3Clmul.Ntt.Gathered.Kit
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Ntt.Gathered.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s task closure: the walks between the cuts of the passes

Each walk from a cut (`Gathered.Cuts`) to the next cuts, calls and divisions, checked by the kernel, and each leaf's
edge to the cut it reaches (`edgeB`, a call's `callB`) under the ghosts' values `σ…`. The walks go on after a division
from `afterDiv` with the ghosts `90` to `93` its quotient and remainder (`…a`: `32` bits, `…b`: `64` bits; the drains'
second division `…a0`, `…a1`, `…b0`, `…b1`). The leaves no run reaches (the panics, the loops of an empty chunk) have no
edge. The arguments of the calls are stated here, where the kernel checks them on the walk's own state.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.RunClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A drain's check: the low bits of a length and of a buffer's address. -/
def alS (n a : Nat) : Sym :=
  .bin .or .W64 (.bin .and .W32 (.un .trunc .W32 (.var n)) (.lit 7)) (.bin .and .W32 (.var a) (.lit 56))

/-- A length's whole lines. -/
def shS (n : Nat) : Sym := .bin .shr .W64 (.var n) (.lit 3)

/-- The drains' checks at the setup. -/
def σchk : List (Nat × Sym) := [(35, alS 30 33), (36, shS 30), (37, alS 31 32), (38, shS 31)]

/-- A group's first row in the window: residue `t` of block `b` of `B` rows, the window's from `F`. -/
def rowV (t B b F : Sym) : Sym := .bin .sub .W64 (.bin .add .W64 t (.bin .mul .W64 B b)) F

/-- An address `n` words into the window. -/
def wS (w n : Sym) : Sym := .bin .add .W64 w (.bin .mul .W64 n (.lit 8))

/-- The rows' stride in bytes. -/
def stS (s n : Sym) : Sym := .bin .shl .W64 (.bin .mul .W64 s n) (.lit 3)

/-- One less, as `decq` leaves it. -/
def prS (j : Nat) : Sym := .bin .sub .W64 (.var j) (.lit 1)

/-- One less, as `leaq -1` leaves it. -/
def prA (s : Sym) : Sym := .bin .add .W64 s (.lit 18446744073709551615)

/-- One more. -/
def suS (j : Nat) : Sym := .bin .add .W64 (.var j) (.lit 1)

def σ102u : List (Nat × Sym) := (40, .var 4) :: σchk
def σ102s : List (Nat × Sym) := σchk ++ [(70, .lit 0), (71, .bin .shr .W64 (.load 4 96 8) (.lit 3)), (72, .lit 0)]
def σ160 : List (Nat × Sym) := [(40, suS 40)]
def σ461 : List (Nat × Sym) :=
  [(45, .load 6 16 8), (46, .load 6 24 8), (49, .bin .mul .W64 (.load 4 104 8) (.load 4 128 8))]
def σblk : List (Nat × Sym) := [(41, prA (.load 4 120 8)), (42, .load 4 112 8), (43, .load 4 120 8)]
def σnext : List (Nat × Sym) := [(41, prS 41)]

/-- The replicas' gather. -/
def σ196 : List (Nat × Sym) :=
  [(44, .load 4 128 8), (45, .load 6 16 8), (46, .load 6 24 8), (47, .load 4 96 8),
    (48, stS (.load 4 136 8) (.load 4 96 8)), (50, .bin .sub .W64 (.var 30) (.var 91)), (51, .var 33),
    (52, wS (.load 7 0 8) (.bin .mul .W64 (rowV (.var 40) (.load 4 128 8) (.var 41) (.load 6 24 8)) (.load 6 16 8)))]

/-- The in-place gather. -/
def σ461g : List (Nat × Sym) :=
  [(47, .load 4 96 8), (48, stS (.load 4 136 8) (.load 4 96 8)), (50, .bin .sub .W64 (.var 31) (.var 91)),
    (51, .var 32),
    (52, wS (.load 7 0 8) (.bin .mul .W64 (.var 45) (.bin .sub .W64 (.bin .add .W64 (.var 40) (.var 49)) (.var 46))))]

/-- The replicas' `run_layers`. -/
def σ262 : List (Nat × Sym) := [(43, prS 43)]

/-- The in-place `run_layers`. -/
def σ528 : List (Nat × Sym) :=
  [(43, prS 43), (44, .load 4 128 8), (45, .load 6 16 8), (46, .load 6 24 8), (47, .load 4 96 8), (53, .load 7 0 8),
    (54, .load 4 136 8), (55, .bin .mul .W64 (rowV (.var 40) (.load 4 128 8) (prS 43) (.load 6 24 8)) (.load 6 16 8))]

/-- A plain drain's ghosts: the words left, the buffer, the window's row. -/
def σpl (tot a : Nat) (dst st : Sym) : List (Nat × Sym) :=
  [(60, .bin .sub .W64 (.var tot) (.var 91)), (61, .load 4 144 8), (62, dst), (64, .var a), (65, st),
    (66, .load 4 176 8), (67, .bin .shl .W64 (.load 4 184 8) (.lit 3)),
    (68, .bin .sub .W64 (.load 4 144 8) (.var 93))]

/-- A streamed drain's ghosts: the lines left, the buffer, the window's row, the rows' stride. -/
def σstr (tot a : Nat) (dst st : Sym) : List (Nat × Sym) :=
  [(60, .bin .sub .W64 (.var tot) (.var 91)), (61, .bin .shr .W64 (.load 4 144 8) (.lit 3)), (62, dst), (63, .lit 0),
    (64, .var a), (65, st)]

/-- The group's address of an unstaged plain drain. -/
def dstU : Sym := wS (.var 53) (.bin .mul .W64 (.var 45) (rowV (.var 40) (.var 44) (.var 41) (.var 46)))

/-- The group's address of a staged plain drain. -/
def dstS : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 72) (.var 53))
    (.bin .mul .W64 (.bin .mul .W64 (.var 45) (rowV (.var 75) (.var 44) (.var 41) (.var 46))) (.lit 8))

/-- The group's address of a streamed drain that kept its first word. -/
def dstW : Sym := wS (.var 53) (.var 55)

def σ281p : List (Nat × Sym) := σpl 30 33 dstU (stS (.var 47) (.var 54))
def σ281s : List (Nat × Sym) :=
  σstr 36 33 (wS (.var 53) (.bin .mul .W64 (rowV (.var 40) (.var 44) (.var 43) (.var 46)) (.var 45)))
    (.bin .mul .W64 (.var 47) (.var 54))
def σ565p : List (Nat × Sym) := σpl 31 32 dstU (stS (.var 54) (.var 47))
def σ565s : List (Nat × Sym) := σstr 38 32 dstW (.bin .mul .W64 (.var 54) (.var 47))
def σ610p : List (Nat × Sym) := σpl 30 33 dstU (stS (.var 54) (.var 47))
def σ610s : List (Nat × Sym) := σstr 36 33 dstW (.bin .mul .W64 (.var 54) (.var 47))
def σ1178p : List (Nat × Sym) := σpl 30 33 dstS (stS (.var 54) (.var 47))
def σ1178s : List (Nat × Sym) := σstr 36 33 dstW (.bin .mul .W64 (.var 54) (.var 47))
def σ1203p : List (Nat × Sym) := σpl 31 32 dstS (stS (.var 54) (.var 47))
def σ1203s : List (Nat × Sym) := σstr 38 32 dstW (.bin .mul .W64 (.var 54) (.var 47))

def σ941 : List (Nat × Sym) := [(77, suS 70), (74, .var 4)]
def σ956 : List (Nat × Sym) := [(75, .bin .mul .W64 (.load 4 152 8) (.var 74))]
def σ951 : List (Nat × Sym) := [(74, suS 74)]
def σ935 : List (Nat × Sym) := [(70, .var 77), (72, .bin .add .W64 (.lit 64) (.var 72))]

/-- A staged block. -/
def σ982 : List (Nat × Sym) :=
  [(43, prS 43), (44, .load 4 128 8), (45, .load 6 16 8), (46, .load 6 24 8), (47, .load 4 96 8), (53, .load 7 0 8),
    (54, .load 4 136 8), (55, .bin .add .W64 (.bin .mul .W64 (.var 70) (.lit 8))
      (.bin .mul .W64 (rowV (.var 75) (.load 4 128 8) (prS 43) (.load 6 24 8)) (.load 6 16 8)))]

/-- The first staged block. -/
def σ982f : List (Nat × Sym) :=
  σ982 ++ [(76, .load 4 144 8), (78, .load 4 80 8), (79, .load 4 80 8),
    (80, .bin .add .W64 (.load 4 80 8) (.load 4 88 8))]

/-- **A call of `run_layers`**: its arguments: the table (ghost `26`), the buffer, its words, the source, the block. -/
def rlB (S : SState) (a n b : Sym) (src : Option (Sym × Sym)) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.var 26) && S.reg .rsi == some a && S.reg .rdx == some n &&
    (match src with
      | none => S.reg .rcx == some (.lit 0)
      | some (p, m) => S.reg .rcx == some p && S.reg .r8 == some m) &&
    S.reg .r9 == some (.bin .add .W64 (.load 4 80 8) (.load 4 88 8)) && wordB S 8 (.load 4 144 8) &&
    wordB S 16 (.load 4 80 8) && wordB S 24 (.load 4 80 8) && wordB S 32 b && wordB S 40 (.lit 0)


sym_walk w102 := run code jt cuts c102.i c102.S

theorem w102_u : edgeB σ102u c102 c166 166 w102.S1 = true := by decide +kernel

theorem w102_s : edgeB σ102s c102 c941 941 w102.S4 = true := by decide +kernel

sym_walk w160 := run code jt cuts c160.i c160.S

theorem w160_e : edgeB σ160 c160 c166 166 w160.S0 = true := by decide +kernel

theorem w160_x : edgeB [] c160 c1516 1516 w160.S0 = true := by decide +kernel

sym_walk w166 := run code jt cuts c166.i c166.S

theorem w166_r : edgeB [] c166 c178 178 w166.S0 = true := by decide +kernel

theorem w166_i : edgeB σ461 c166 c461 461 w166.S0 = true := by decide +kernel

sym_walk w178 := run code jt cuts c178.i c178.S

theorem w178_e : edgeB σblk c178 c196 196 w178.S1 = true := by decide +kernel

sym_walk w189 := run code jt cuts c189.i c189.S

theorem w189_e : edgeB σnext c189 c196 196 w189.S0 = true := by decide +kernel

theorem w189_x : edgeB [] c189 c160 160 w189.S0 = true := by decide +kernel

sym_walk w196 := run code jt cuts c196.i c196.S

sym_walk w196a := run code jt cuts 229 (afterDiv 90 91 w196.S1)

theorem w196a_e : edgeB σ196 c196 c245 245 w196a.S1 = true := by decide +kernel

sym_walk w196b := run code jt cuts 219 (afterDiv 90 91 w196.S2)

theorem w196b_e : edgeB σ196 c196 c245 245 w196b.S0 = true := by decide +kernel

sym_walk w262 := run code jt cuts c262.i c262.S

theorem w262_c : callB σ262 c262 c281 281 w262.S0 = true := by decide +kernel

theorem w262_a : rlB w262.S0 (.var 33) (.var 30) (prS 43) none = true := by decide +kernel

sym_walk w281 := run code jt cuts c281.i c281.S

sym_walk w281a := run code jt cuts 326 (afterDiv 90 91 w281.S1)

sym_walk w281a0 := run code jt cuts 398 (afterDiv 92 93 w281a.S2)

theorem w281a0_e : edgeB σ281p c281 c431 431 w281a0.S0 = true := by decide +kernel

sym_walk w281a1 := run code jt cuts 342 (afterDiv 92 93 w281a.S3)

theorem w281a1_e : edgeB σ281p c281 c431 431 w281a1.S0 = true := by decide +kernel

sym_walk w281b := run code jt cuts 317 (afterDiv 90 91 w281.S2)

sym_walk w281b0 := run code jt cuts 398 (afterDiv 92 93 w281b.S2)

theorem w281b0_e : edgeB σ281p c281 c431 431 w281b0.S0 = true := by decide +kernel

sym_walk w281b1 := run code jt cuts 342 (afterDiv 92 93 w281b.S3)

theorem w281b1_e : edgeB σ281p c281 c431 431 w281b1.S0 = true := by decide +kernel

sym_walk w281s := run code jt cuts 347 (afterDiv 90 91 w281.S5)

theorem w281s_e : edgeB σ281s c281 c364 364 w281s.S1 = true := by decide +kernel

sym_walk w281t := run code jt cuts 299 (afterDiv 90 91 w281.S6)

theorem w281t_e : edgeB σ281s c281 c364 364 w281t.S1 = true := by decide +kernel

sym_walk w461 := run code jt cuts c461.i c461.S

sym_walk w461a := run code jt cuts 482 (afterDiv 90 91 w461.S1)

theorem w461a_e : edgeB σ461g c461 c497 497 w461a.S1 = true := by decide +kernel

sym_walk w461b := run code jt cuts 477 (afterDiv 90 91 w461.S2)

theorem w461b_e : edgeB σ461g c461 c497 497 w461b.S1 = true := by decide +kernel

sym_walk w511 := run code jt cuts c511.i c511.S

theorem w511_e : edgeB σblk c511 c528 528 w511.S1 = true := by decide +kernel

sym_walk w522 := run code jt cuts c522.i c522.S

theorem w522_e : edgeB σnext c522 c528 528 w522.S0 = true := by decide +kernel

theorem w522_x : edgeB [] c522 c160 160 w522.S0 = true := by decide +kernel

-- The head's two calls return to different places: the walk of the second starts at its own directive.
sym_walk w528 := run code jt (590 :: cuts) c528.i c528.S

theorem w528_r : stFree none c528.S = true ∧ stFree none w528.S0 = true := by decide +kernel

sym_walk w528b := run code jt cuts 590 w528.S0

theorem w528_o : callB σ528 c528o c610 610 w528b.S0 = true := by decide +kernel

theorem w528_f : callB σ528 c528 c565 565 w528.S1 = true := by decide +kernel

theorem w528_oa : rlB w528b.S0 (.var 33) (.var 30) (prS 43) (some (.var 32, .var 31)) = true := by decide +kernel

theorem w528_fa : rlB w528.S1 (.var 32) (.var 31) (prS 43) none = true := by decide +kernel

sym_walk w565 := run code jt cuts c565.i c565.S

sym_walk w565a := run code jt cuts 676 (afterDiv 90 91 w565.S1)

sym_walk w565a0 := run code jt cuts 810 (afterDiv 92 93 w565a.S2)

theorem w565a0_e : edgeB σ565p c565 c841 841 w565a0.S0 = true := by decide +kernel

sym_walk w565a1 := run code jt cuts 692 (afterDiv 92 93 w565a.S3)

theorem w565a1_e : edgeB σ565p c565 c841 841 w565a1.S0 = true := by decide +kernel

sym_walk w565b := run code jt cuts 648 (afterDiv 90 91 w565.S2)

sym_walk w565b0 := run code jt cuts 810 (afterDiv 92 93 w565b.S2)

theorem w565b0_e : edgeB σ565p c565 c841 841 w565b0.S0 = true := by decide +kernel

sym_walk w565b1 := run code jt cuts 692 (afterDiv 92 93 w565b.S3)

theorem w565b1_e : edgeB σ565p c565 c841 841 w565b1.S0 = true := by decide +kernel

sym_walk w565s := run code jt cuts 718 (afterDiv 90 91 w565.S5)

theorem w565s_e : edgeB σ565s c565 c730 730 w565s.S1 = true := by decide +kernel

sym_walk w565t := run code jt cuts 584 (afterDiv 90 91 w565.S6)

theorem w565t_e : edgeB σ565s c565 c730 730 w565t.S1 = true := by decide +kernel

sym_walk w610 := run code jt cuts c610.i c610.S

sym_walk w610a := run code jt cuts 697 (afterDiv 90 91 w610.S1)

sym_walk w610a0 := run code jt cuts 874 (afterDiv 92 93 w610a.S2)

theorem w610a0_e : edgeB σ610p c610 c905 905 w610a0.S0 = true := by decide +kernel

sym_walk w610a1 := run code jt cuts 713 (afterDiv 92 93 w610a.S3)

theorem w610a1_e : edgeB σ610p c610 c905 905 w610a1.S0 = true := by decide +kernel

sym_walk w610b := run code jt cuts 667 (afterDiv 90 91 w610.S2)

sym_walk w610b0 := run code jt cuts 874 (afterDiv 92 93 w610b.S2)

theorem w610b0_e : edgeB σ610p c610 c905 905 w610b0.S0 = true := by decide +kernel

sym_walk w610b1 := run code jt cuts 713 (afterDiv 92 93 w610b.S3)

theorem w610b1_e : edgeB σ610p c610 c905 905 w610b1.S0 = true := by decide +kernel

sym_walk w610s := run code jt cuts 764 (afterDiv 90 91 w610.S5)

theorem w610s_e : edgeB σ610s c610 c776 776 w610s.S1 = true := by decide +kernel

sym_walk w610t := run code jt cuts 629 (afterDiv 90 91 w610.S6)

theorem w610t_e : edgeB σ610s c610 c776 776 w610t.S1 = true := by decide +kernel

sym_walk w935 := run code jt cuts c935.i c935.S

theorem w935_e : edgeB σ935 c935 c941 941 w935.S0 = true := by decide +kernel

theorem w935_x : edgeB [] c935 c1516 1516 w935.S0 = true := by decide +kernel

sym_walk w941 := run code jt cuts c941.i c941.S

theorem w941_e : edgeB σ941 c941 c956 956 w941.S0 = true := by decide +kernel

sym_walk w951 := run code jt cuts c951.i c951.S

theorem w951_e : edgeB σ951 c951 c956 956 w951.S0 = true := by decide +kernel

theorem w951_x : edgeB [] c951 c935 935 w951.S0 = true := by decide +kernel

sym_walk w956 := run code jt cuts c956.i c956.S

theorem w956_c : callB σ956 c956 c967 967 w956.S0 = true := by decide +kernel

/-- `Stage::fill`'s arguments: the stage (`staging`, in the pass), the buffer, its words, the residue, the octet. -/
theorem w956_a : (w956.S0.reg .rsp == some (.ptr 0 48) &&
    w956.S0.reg .rdi == some (.bin .add .W64 (.var 20) (.lit 32)) &&
    w956.S0.reg .rsi == some (.var 32) && w956.S0.reg .rdx == some (.var 31) &&
    w956.S0.reg .rcx == some (.bin .mul .W64 (.load 4 152 8) (.var 74)) && w956.S0.reg .r8 == some (.var 70)) =
    true := by
  decide +kernel

sym_walk w967 := run code jt cuts c967.i c967.S

theorem w967_e : edgeB σblk c967 c982 982 w967.S1 = true := by decide +kernel

sym_walk w976 := run code jt cuts c976.i c976.S

theorem w976_e : edgeB σnext c976 c982 982 w976.S0 = true := by decide +kernel

theorem w976_x : edgeB [] c976 c951 951 w976.S0 = true := by decide +kernel

sym_walk w982 := run code jt cuts c982.i c982.S

theorem w982_o : callB σ982 c982 c1178 1178 w982.S0 = true := by decide +kernel

theorem w982_oa : rlB w982.S0 (.var 33) (.var 30) (prS 43) (some (.var 32, .var 31)) = true := by decide +kernel

theorem w982_z : edgeB σ982f c982 c1203 1203 w982.S1 = true := by decide +kernel

theorem w982_f : edgeB σ982f c982 c1029 1029 w982.S2 = true := by decide +kernel

sym_walk w1178 := run code jt cuts c1178.i c1178.S

sym_walk w1178a := run code jt cuts 1267 (afterDiv 90 91 w1178.S1)

sym_walk w1178a0 := run code jt cuts 1396 (afterDiv 92 93 w1178a.S2)

theorem w1178a0_e : edgeB σ1178p c1178 c1427 1427 w1178a0.S0 = true := by decide +kernel

sym_walk w1178a1 := run code jt cuts 1282 (afterDiv 92 93 w1178a.S3)

theorem w1178a1_e : edgeB σ1178p c1178 c1427 1427 w1178a1.S0 = true := by decide +kernel

sym_walk w1178b := run code jt cuts 1238 (afterDiv 90 91 w1178.S2)

sym_walk w1178b0 := run code jt cuts 1396 (afterDiv 92 93 w1178b.S2)

theorem w1178b0_e : edgeB σ1178p c1178 c1427 1427 w1178b0.S0 = true := by decide +kernel

sym_walk w1178b1 := run code jt cuts 1282 (afterDiv 92 93 w1178b.S3)

theorem w1178b1_e : edgeB σ1178p c1178 c1427 1427 w1178b1.S0 = true := by decide +kernel

sym_walk w1178s := run code jt cuts 1307 (afterDiv 90 91 w1178.S5)

theorem w1178s_e : edgeB σ1178s c1178 c1319 1319 w1178s.S1 = true := by decide +kernel

sym_walk w1178t := run code jt cuts 1197 (afterDiv 90 91 w1178.S6)

theorem w1178t_e : edgeB σ1178s c1178 c1319 1319 w1178t.S1 = true := by decide +kernel

sym_walk w1203 := run code jt cuts c1203.i c1203.S

sym_walk w1203a := run code jt cuts 1287 (afterDiv 90 91 w1203.S1)

sym_walk w1203a0 := run code jt cuts 1459 (afterDiv 92 93 w1203a.S2)

theorem w1203a0_e : edgeB σ1203p c1203 c1488 1488 w1203a0.S0 = true := by decide +kernel

sym_walk w1203a1 := run code jt cuts 1302 (afterDiv 92 93 w1203a.S3)

theorem w1203a1_e : edgeB σ1203p c1203 c1488 1488 w1203a1.S0 = true := by decide +kernel

sym_walk w1203b := run code jt cuts 1258 (afterDiv 90 91 w1203.S2)

sym_walk w1203b0 := run code jt cuts 1459 (afterDiv 92 93 w1203b.S2)

theorem w1203b0_e : edgeB σ1203p c1203 c1488 1488 w1203b0.S0 = true := by decide +kernel

sym_walk w1203b1 := run code jt cuts 1302 (afterDiv 92 93 w1203b.S3)

theorem w1203b1_e : edgeB σ1203p c1203 c1488 1488 w1203b1.S0 = true := by decide +kernel

sym_walk w1203s := run code jt cuts 1352 (afterDiv 90 91 w1203.S5)

theorem w1203s_e : edgeB σ1203s c1203 c1365 1365 w1203s.S1 = true := by decide +kernel

sym_walk w1203t := run code jt cuts 1223 (afterDiv 90 91 w1203.S6)

theorem w1203t_e : edgeB σ1203s c1203 c1365 1365 w1203t.S1 = true := by decide +kernel

end

end ProverX64V3Clmul.Ntt.Gathered
