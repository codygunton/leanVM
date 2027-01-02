module

public import ProverAsm.Bus.X64.Balance.Samples
public import ProverAsm.Bus.X64.Balance.Edge
public import ProverAsm.Bus.X64.Balance.MaxTree
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Samples
public meta import ProverAsm.Bus.X64.Balance.MaxTree
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import ProverAsm.Bus.X64.Balance.Malloc
public meta import ProverAsm.Bus.X64.Balance.Malloc
public meta import ProverAsm.Bus.X64.Balance.Tuples
public meta import ProverAsm.Bus.X64.Balance.Layouts

/-!
# `leaf::prove_balance`: `check_bus_shape` (84 to 431)

`assert_eq!(push.mu, pull.mu); assert!(count.mu <= push.mu)` (84 to 88, the panics at 1288 and 1305), then the widest
block's coordinates over the push and the pull blocks (`coords.len()`, the word at 16 of a 40-byte `Block`), each side
by a loop of sixteen lanes, one of four and a scalar one, and `widest <= 16` (430, the panic at 1301).

The cuts: `c93` with the push blocks (`n ≥ 1`, R12, ghost 4), its first block's 40 bytes region 9; `c107`, the push
side empty, with the pull blocks' first (R15, ghost 2); `cV l`, `cF l`, `cS1 l` the heads of side `l`'s three loops
(136, 225, 256 for the push side, 301, 390, 421 for the pull side), the blocks the iteration reads region 9 (608, 128
and 8 bytes); `c271` before the pull side's loops (RCX its first block's address, RDX its end); `c429` before the check.
Each carries the constants `.LCPI332_0` (8 bytes, region 7) and `.LCPI332_1` (16 bytes, region 8), both `2^63` a word,
which the vector loops read: regions with the label as an alias (ghosts 131, 132), born at `c93` and `c107`.

Ghosts: 78 `40 n` (R9), 133 region 9's base, 134 to 137 the loops' counters, 138 the widest so far (RSI), 139 the pull
side's first block's address (RCX), 140 to 155 the vector registers' lanes.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- The regions: the frame's, `.LCPI332_0` (7, ghost 131), `.LCPI332_1` (8, ghost 132). -/
def rsL : List (Nat × Nat) := rsF ++ [(131, 8), (132, 16)]

/-- The constants' regions at their labels. -/
def aliL : List (Sym × Nat × Int) := [(.label ".LCPI332_0", 7, 0), (.label ".LCPI332_1", 8, 0)]

/-- The words the cuts keep: `cL 2`'s. -/
def shW : List Write := baseW ++ entryW ++ [blkW] ++ laysW 2

/-- The registers the cuts keep: the push blocks (R12), the tuples' count (R13), the push layout's `μ` (R14), the pull
blocks and their count (R15, RBP), `40 n` (R9). -/
def keepR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r9, .var 78), (.r12, .var 4), (.r13, .var 40), (.r14, .var 45), (.r15, .var 2), (.rbp, .var 8)]

/-- A cut of `check_bus_shape` at `i`: the constants, region 9 `win` (its base ghost and size), more registers,
vector registers and aliases. -/
def shCut (i : Nat) (win : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym) := [])
    (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := rsL ++ win
  regs := keepR ++ regs
  vregs := vregs
  words := shW
  dirty := dirtyE
  bounds := [alignFact 8 16]
  aliases := aliL ++ al
  labels := labsF
  ro := roF ++ [7, 8, 9]

/-- **The push blocks** (93): RBX their count (ghost 3); their first block's 40 bytes region 9. -/
def c93 : Cut2 := shCut 93 [(4, 40)] [(.rbx, .var 3)] (al := [(.var 4, 9, 0)])

/-- **No push blocks, the pull blocks** (107): their first block's 40 bytes region 9. -/
def c107 : Cut2 := shCut 107 [(2, 40)] [] (al := [(.var 2, 9, 0)])

/-- Four lanes of ghosts from `j`. -/
def lanes (j : Nat) : List Sym := [.var j, .var (j + 1), .var (j + 2), .var (j + 3)]

/-- The sixteen lanes' widest so far (YMM1 to YMM4) and the sign flip (YMM0). -/
def vV : List (RegMm × List Sym) := [(.mm0, lanes 156), (.mm1, lanes 140), (.mm2, lanes 144), (.mm3, lanes 148),
    (.mm4, lanes 152)]

/-- The four lanes' widest so far (YMM0) and the sign flip (YMM1). -/
def vF : List (RegMm × List Sym) := [(.mm0, lanes 140), (.mm1, lanes 156)]

/-- **The sixteen lanes' loop** of side `l` (136, 301): RSI 600 bytes into the sixteen blocks' coordinate counts; the
counter (ghost 134, RDI or R8), its end (135, RDX or RDI), the blocks the loop leaves (136, RCX or RDX), their count
(137, RAX); the pull side's first block (139, RCX). -/
def cV (l : Nat) : Cut2 :=
  if l = 0 then
    shCut 136 [(133, 608)] [(.rsi, .var 160), (.rdi, .var 134), (.rdx, .var 135), (.rcx, .var 136), (.rax, .var 137)] vV
      [(.var 160, 9, 600)]
  else
    shCut 301 [(133, 608)]
      [(.rsi, .var 160), (.r8, .var 134), (.rdi, .var 135), (.rdx, .var 136), (.rax, .var 137), (.rcx, .var 139)] vV
      [(.var 160, 9, 600)]

/-- **The four lanes' loop** of side `l` (225, 390): RSI 120 bytes into the four blocks' coordinate counts; the counter
(134, RDX or RDI, negative), the blocks the loop leaves (136), their count (137); the pull side's first block (139). -/
def cF (l : Nat) : Cut2 :=
  if l = 0 then
    shCut 225 [(133, 128)] [(.rsi, .var 160), (.rdx, .var 134), (.rcx, .var 136), (.rax, .var 137)] vF
      [(.var 160, 9, 120)]
  else
    shCut 390 [(133, 128)] [(.rsi, .var 160), (.rdi, .var 134), (.rdx, .var 136), (.rax, .var 137), (.rcx, .var 139)] vF
      [(.var 160, 9, 120)]

/-- **The scalar loop** of side `l` (256, 421): RCX the block's coordinate count, RAX the blocks left (134), RSI the
widest so far (138). -/
def cS1 (l : Nat) : Cut2 :=
  shCut (if l = 0 then 256 else 421) [(133, 8)] [(.rcx, .ptr 9 0), (.rax, .var 134), (.rsi, .var 138)]

/-- **Before the pull side's loops** (271): RCX the first block's address (139), RDX the end (135), RSI the widest so
far (138). -/
def c271 : Cut2 := shCut 271 [] [(.rcx, .var 139), (.rdx, .var 135), (.rsi, .var 138)]

/-- **Before `widest <= 16`** (429): RSI the widest (138). -/
def c429 : Cut2 where
  i := 429
  rs := rsF
  regs := keepR ++ [(.rsi, .var 138)]
  words := shW
  dirty := dirtyE
  labels := labsF
  ro := roF

/-- The cuts of `check_bus_shape`'s walks. -/
def cutsSh : List Nat := cutsS ++ [93, 107, 271, 429]

sym_walk wL2 := run code jumpTargets cutsSh (cL 2).i (cL 2).S
sym_walk w93 := run code jumpTargets cutsSh c93.i c93.S
sym_walk w107 := run code jumpTargets cutsSh c107.i c107.S
sym_walk wV0 := run code jumpTargets cutsSh (cV 0).i (cV 0).S
sym_walk wF0 := run code jumpTargets cutsSh (cF 0).i (cF 0).S
sym_walk wSc0 := run code jumpTargets cutsSh (cS1 0).i (cS1 0).S
sym_walk w271 := run code jumpTargets cutsSh c271.i c271.S
sym_walk wV1 := run code jumpTargets cutsSh (cV 1).i (cV 1).S
sym_walk wF1 := run code jumpTargets cutsSh (cF 1).i (cF 1).S
sym_walk wSc1 := run code jumpTargets cutsSh (cS1 1).i (cS1 1).S
sym_walk w429 := run code jumpTargets cutsSh c429.i c429.S

/-- `c432` without the ground's tag, which no walk of `check_bus_shape` reads. -/
def c432n : Cut2 := { c432 with words := baseW ++ entryW ++ [blkW] ++ laysW 2 }

/-! ## The ghosts the edges give -/

/-- `x + y`, `x - y`, `x * y` of 64 bits. -/
def addS (x y : Sym) : Sym := .bin .add .W64 x y
def subS (x y : Sym) : Sym := .bin .sub .W64 x y
def mulS (x y : Sym) : Sym := .bin .mul .W64 x y

/-- `x / 40`, a multiply-high by `⌈2^69 / 40⌉` and a shift by 5. -/
def div40S (x : Sym) : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 14757395258967641293) x) (.lit 5)

/-- `remOf (2^k) x` (`and $(2^k - 1)` of the low 32 bits, `cmovne` over `2^k`). -/
def remKS (m : Nat) (x : Sym) : Sym :=
  .ite (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit (m - 1))) (.lit 0)).not
    (.bin .and .W32 (.un .trunc .W32 x) (.lit (m - 1))) (.lit m)

/-- `40 x` (`lea (x, x, 4)`, then `· 8`). -/
def mul40S (x : Sym) : Sym := mulS (addS x (mulS x (.lit 4))) (.lit 8)

/-- R9, `40 n` of the push blocks (`lea (, rbx, 8)`, `lea (rax, rax, 4)`). -/
def r9S : Sym := addS (mulS (.var 3) (.lit 8)) (mulS (mulS (.var 3) (.lit 8)) (.lit 4))

/-- The pull blocks' end. -/
def endS : Sym := addS (.var 2) (mul40S (.var 8))

/-- The push side's blocks after its first, `(40 n - 40) / 40`. -/
def k0S : Sym := div40S (addS (.var 78) (.lit 18446744073709551576))

/-- The pull side's blocks from RCX, `(RDX - RCX) / 40`. -/
def k1S : Sym := div40S (subS (.var 135) (.var 139))

/-- Side `l`'s first block a loop reads: R12 (ghost 4) for the push side, RCX (ghost 139) for the pull side. -/
def stS (l : Nat) : Sym := if l = 0 then .var 4 else .var 139

/-- Side `l`'s blocks the loops read: `k0S`, `k1S`. -/
def kS (l : Nat) : Sym := if l = 0 then k0S else k1S

/-- The offset of the first block's coordinate count from `stS l`: block 1's for the push side (56), block 0's for
the pull side (16). -/
def oS (l : Nat) : Nat := if l = 0 then 56 else 16

/-- Into side `l`'s sixteen lanes' loop. -/
def gsV (l : Nat) : List (Nat × Sym) :=
  [(133, subS (addS (stS l) (.lit (oS l + 600))) (.lit 600)), (134, kS l), (135, remKS 16 (kS l)),
    (136, subS (kS l) (remKS 16 (kS l))), (137, kS l)]

/-- Into side `l`'s four lanes' loop. -/
def gsF (l : Nat) : List (Nat × Sym) :=
  [(133, subS (addS (.lit (oS l + 120)) (stS l)) (.lit 120)), (134, subS (remKS 4 (kS l)) (kS l)),
    (136, subS (kS l) (remKS 4 (kS l))), (137, kS l)]

/-- Into side `l`'s scalar loop. -/
def gsS (l : Nat) : List (Nat × Sym) := [(133, addS (.lit (oS l)) (stS l)), (134, kS l)]

/-- Round the sixteen lanes' loop. -/
def gsVV : List (Nat × Sym) :=
  [(133, subS (addS (.lit 640) (.var 160)) (.lit 600)), (134, addS (.lit 18446744073709551600) (.var 134))]

/-- From the sixteen lanes' loop to the scalar loop. -/
def gsVS (l : Nat) : List (Nat × Sym) :=
  [(133, addS (.lit (oS l)) (addS (stS l) (mul40S (.var 136)))), (134, subS (.var 137) (.var 136))]

/-- From the sixteen lanes' loop to the four lanes' loop. -/
def gsVF (l : Nat) : List (Nat × Sym) :=
  [(133, subS (addS (.lit (oS l + 120)) (addS (stS l) (mul40S (.var 136)))) (.lit 120)),
    (134, subS (addS (.var 136) (remKS 4 (.var 137))) (.var 137)), (136, subS (.var 137) (remKS 4 (.var 137)))]

/-- Round the four lanes' loop. -/
def gsFF : List (Nat × Sym) := [(133, subS (addS (.lit 160) (.var 160)) (.lit 120)), (134, addS (.lit 4) (.var 134))]

/-- Round the scalar loop. -/
def gsSS : List (Nat × Sym) := [(133, .ptr 9 40), (134, subS (.var 134) (.lit 1))]

/-- The ghosts `js` kept. -/
def kept (js : List Nat) : List (Nat × Sym) := js.map fun j => (j, .var j)

/-- The pull side's first block (ghost 139) kept. -/
def k139 : List (Nat × Sym) := kept [139]

/-- Into the pull side, its first block at `x`. -/
def gsP (x : Sym) : List (Nat × Sym) := [(135, endS), (139, x)]

/-! ## The walks' leaves -/

/-- `σ` keeps the ghosts below 78, which the layouts' facts read. -/
def keeps78 (σ : List (Nat × Sym)) : Bool := (List.range 78).all fun j => sv σ j == .var j

/-- The ghosts holding the widest so far at cut `i`: the sixteen lanes (136, 301), the four (225, 390), RSI (the
scalar loops, 271 and 429); none before the loops and after the check. -/
def jOf (i : Nat) : List Nat :=
  if i = 136 ∨ i = 301 then List.range' 140 16
  else if i = 225 ∨ i = 390 then List.range' 140 4
  else if i = 256 ∨ i = 421 ∨ i = 271 ∨ i = 429 then [138]
  else []

/-- The cuts of the vector loops, where ghosts 156 to 159 hold the sign flips. -/
def flOf (i : Nat) : Bool := i == 136 || i == 225 || i == 301 || i == 390

/-- A leaf of a maximum after an edge from `A`: one of `A`'s maxima, a count at an offset of `os` of region 9, or a number
of at most 16. -/
def leafLe (A : Cut2) (os : List Nat) : Sym → Bool
  | .var j => (jOf A.i).contains j
  | .load 9 o 8 => os.contains o
  | .lit n => Nat.ble n 16
  | _ => false

/-- The widest crosses an edge from `A` to `B` under `σ`: each of `A`'s maxima, and the count at `o` of region 9 for
each `o` of `os`, is a leaf of one of `B`'s (through blends when `A`'s a vector loop's), and `B`'s have no other leaves
but numbers of at most 16, and ghost 78 (R9) is kept; at a vector loop's cut, each sign flip is `A`'s (a vector loop's) or `.LCPI332_0`'s word. -/
def maxOk (A B : Cut2) (σ : List (Nat × Sym)) (os : List Nat) : Bool :=
  ((jOf B.i).isEmpty ||
    (jOf A.i).all (fun j => (jOf B.i).any fun j' => (maxLeaves (flOf A.i) 16 (sv σ j')).contains (.var j)) &&
      (os.all fun o => (jOf B.i).any fun j' => (maxLeaves (flOf A.i) 16 (sv σ j')).contains (.load 9 o 8)) &&
      ((jOf B.i).all fun j' => (maxLeaves (flOf A.i) 16 (sv σ j')).all (leafLe A os)) &&
      sv σ 78 == .var 78) &&
    (!flOf B.i || flips.all fun c => sv σ c == .var c && flOf A.i || sv σ c == .load 7 0 8)

/-- The cuts that carry the constants `.LCPI332_0` and `.LCPI332_1` (regions 7 and 8). -/
def tabOf (i : Nat) : Bool := [93, 107, 136, 225, 256, 271, 301, 390, 421].contains i

/-- At a cut with the constants, their ghosts (131, 132) are their labels, or `A`'s when `A` carries them. -/
def labOk (A B : Cut2) (σ : List (Nat × Sym)) : Bool :=
  !tabOf B.i || [(131, ".LCPI332_0"), (132, ".LCPI332_1")].all fun q =>
    sv σ q.1 == .label q.2 || tabOf A.i && sv σ q.1 == .var q.1

/-- A window's alias (ghost 160, `o` bytes into region 9): its base (ghost 133) is ghost 160 less `o`. -/
def winOk (B : Cut2) (σ : List (Nat × Sym)) : Bool :=
  B.aliases.all fun q => match q with
    | (.var 160, 9, o) => sv σ 133 == subS (sv σ 160) (.lit o.toNat)
    | _ => true

/-- An edge leaf of a walk from `A` to `B`, `B`'s regions from `p` new, that writes nothing, keeps the ghosts below
78, gives the ghosts `gs`, carries the widest (`maxOk`, with the counts at `os`), the constants' ghosts (`labOk`)
and the window's alias (`winOk`). -/
def edgeSh (A B : Cut2) (p : Nat) (gs : List (Nat × Sym)) (os : List Nat) (lf : Leaf) : Bool :=
  leafOk A (.edge B p none (some [])) lf && keeps78 (sigmaOf A B lf.S) &&
    gs.all (fun q => sv (sigmaOf A B lf.S) q.1 == q.2) && maxOk A B (sigmaOf A B lf.S) os &&
    labOk A B (sigmaOf A B lf.S) && winOk B (sigmaOf A B lf.S)

/-- The leaves `lv` of a walk from `A`, one by one: an edge (`edgeSh`) or a panic (`none`). -/
def walkSh (A : Cut2) (es : List (Option (Cut2 × Nat × List (Nat × Sym) × List Nat))) (lv : List Leaf) : Bool :=
  es.length == lv.length && (es.zip lv).all fun q => match q.1 with
    | some (B, p, gs, os) => edgeSh A B p gs os q.2
    | none => leafOk A .stop q.2

/-- The counts a sixteen lanes' round reads, a four lanes', a scalar's; a block's first. -/
def os16 : List Nat := (List.range 16).map (40 * ·)
def os4 : List Nat := (List.range 4).map (40 * ·)

theorem wL2_ok : (run code jumpTargets cutsSh (cL 2).i (cL 2).S).all (walkSh (cL 2)
    [none, none, some (c432n, 7, [], []), some (c107, 7, [(78, r9S)], []), some (c93, 7, [(78, r9S)], [])]) = true := by
  rw [wL2]; decide +kernel

theorem w93_ok : (run code jumpTargets cutsSh c93.i c93.S).all (walkSh c93
    [some (c429, 7, [], [16]), some (c271, 7, gsP (.var 2), [16]), some (cV 0, 9, gsV 0, [16]), some (cF 0, 9, gsF 0,
    [16]),
      some (cS1 0, 9, gsS 0, [16])]) = true := by
  rw [w93]; decide +kernel

theorem w107_ok : (run code jumpTargets cutsSh c107.i c107.S).all (walkSh c107
    [some (c271, 7, gsP (addS (.var 2) (.lit 40)), [16]), some (c429, 7, [], [16])]) = true := by
  rw [w107]; decide +kernel

theorem wV0_ok : (run code jumpTargets cutsSh (cV 0).i (cV 0).S).all (walkSh (cV 0)
    [some (cV 0, 9, gsVV ++ kept [135, 136, 137], os16), some (cS1 0, 9, gsVS 0, os16),
      some (cF 0, 9, gsVF 0 ++ kept [137], os16)]) = true := by
  rw [wV0]; decide +kernel

theorem wF0_ok : (run code jumpTargets cutsSh (cF 0).i (cF 0).S).all (walkSh (cF 0)
    [some (cF 0, 9, gsFF ++ kept [136, 137], os4), some (cS1 0, 9, gsVS 0, os4)]) = true := by
  rw [wF0]; decide +kernel

theorem wSc0_ok : (run code jumpTargets cutsSh (cS1 0).i (cS1 0).S).all (walkSh (cS1 0)
    [some (cS1 0, 9, gsSS, [0]), some (c429, 7, [], [0]), some (c271, 7, gsP (.var 2), [0])]) = true := by
  rw [wSc0]; decide +kernel

theorem w271_ok : (run code jumpTargets cutsSh c271.i c271.S).all (walkSh c271
    [some (cV 1, 9, gsV 1 ++ k139, []), some (cF 1, 9, gsF 1 ++ k139, []), some (cS1 1, 9, gsS 1 ++ k139, [])]) =
    true := by
  rw [w271]; decide +kernel

theorem wV1_ok : (run code jumpTargets cutsSh (cV 1).i (cV 1).S).all (walkSh (cV 1)
    [some (cV 1, 9, gsVV ++ kept [135, 136, 137] ++ k139, os16), some (cS1 1, 9, gsVS 1 ++ k139, os16),
      some (cF 1, 9, gsVF 1 ++ kept [137] ++ k139, os16)]) = true := by
  rw [wV1]; decide +kernel

theorem wF1_ok : (run code jumpTargets cutsSh (cF 1).i (cF 1).S).all (walkSh (cF 1)
    [some (cF 1, 9, gsFF ++ kept [136, 137] ++ k139, os4), some (cS1 1, 9, gsVS 1 ++ k139, os4)]) = true := by
  rw [wF1]; decide +kernel

theorem wSc1_ok : (run code jumpTargets cutsSh (cS1 1).i (cS1 1).S).all (walkSh (cS1 1)
    [some (cS1 1, 9, gsSS, [0]), some (c429, 7, [], [0])]) = true := by
  rw [wSc1]; decide +kernel

theorem w429_ok : (run code jumpTargets cutsSh c429.i c429.S).all (walkSh c429 [none, some (c432n, 7, [(78, .var 78)], [])]) =
    true := by
  rw [w429]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
