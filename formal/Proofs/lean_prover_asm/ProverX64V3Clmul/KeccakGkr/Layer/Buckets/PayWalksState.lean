module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Mem
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Mem
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm

/-!
# The payloads' loop, run by the symbolic executor (x86-64): what its walks start from

The definitions and facts of `PayWalks` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverX64V3Clmul.KeccakGkr.Skip.Stage (andL orL xorL shlW shrW lkS c15L m00ffL mff00L)

@[expose] public section

/-- `jumpTable code` up to the panics, written out: the walks' jump hints. -/
def jumps : List (Nat × Nat) :=
  [(28, 1956), (35, 39), (37, 75), (38, 1869), (44, 1970), (50, 1974), (61, 1979), (74, 1869), (93, 1966), (101, 109), (107, 116), (108, 1961),
   (115, 1961), (134, 139), (138, 489), (155, 1879), (156, 1885), (257, 151), (264, 136), (271, 1904), (482, 1897), (486, 268), (487, 136),
   (492, 128), (501, 1327), (512, 1327), (547, 560), (559, 630), (572, 597), (596, 548), (602, 1892), (604, 1892), (612, 574), (628, 616),
   (629, 574), (1320, 530), (1326, 519), (1334, 1985), (1350, 1492), (1491, 1804), (1689, 1694), (1696, 1715), (1698, 1691), (1700, 1923),
   (1702, 1921), (1713, 1691), (1718, 1735), (1737, 1746), (1739, 1732), (1741, 1931), (1743, 1720), (1744, 1929), (1749, 1754), (1756, 1775),
   (1758, 1751), (1760, 1939), (1762, 1937), (1774, 1751), (1778, 1795), (1797, 1352), (1799, 1792), (1801, 1780), (1802, 1945), (1808, 1909),
   (1810, 1915), (1817, 1951), (1859, 1814), (1862, 1343), (1868, 84)]

/-- A sum of words, as the executor writes it. -/
def adS (a b : Sym) : Sym := .bin .add .W64 a b

/-- Position `x` of the slice: `rbx + r15 + 64 x`. -/
def posS (x : Nat) : Sym := if x = 0 then adS (.reg .rbx) (.reg .r15) else adS (adS (.reg .rbx) (.reg .r15)) (.lit (64 * x))

/-- At `139`: the frame, the offsets `64`, `128`, `192`, `256`. -/
def posT : Tp where
  f0 := frB
  ns := [0]

/-- At the loops' heads and ends: the frame's first bytes. -/
def smT : Tp where
  f0 := 80

/-- At `151`, RCX at the position, RAX at the output's word: region `1` the position, `2` its words in the block, `3` the output, `4` the frame's masks. -/
def embT : Tp where
  f0 := 32
  sz := [8, 64, 128, 64]
  ro := [2]
  ns := [25, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15]
  aliases := [(.reg .rcx, 1, 0), (adS (.reg .r13) (.bin .mul .W64 (.bin .shl .W64 (.load 1 0 8) (.lit 3)) (.lit 8)), 2, 0),
    (adS (.ptr 0 0) (.bin .mul .W64 (.reg .rax) (.lit 8)), 3, -7536)] ++ (List.range 8).map fun j ↦ (Sym.ptr 0 (7584 + 8 * j : Nat), 4, ((8 * j : Nat) : Int))
  bounds := [alignFact 4 32]
  kw := (List.range 4).flatMap fun j ↦ [(4, 8 * j, 0xff00ff00ff00ff00), (4, 32 + 8 * j, 0x00ff00ff00ff00ff)]

/-- At `268`, `RAX = 128 x`: the frame up to the embeddings, the position's payload, the constants. -/
def prodT (x : Nat) : Tp where
  f0 := 1920
  sz := [192]
  ns := [16, 17, 18, 19]
  regs := [(.rax, .lit (128 * x)), (.rsi, .lit x)]
  aliases := [(adS (.reg .r12) (.bin .shl .W64 (adS (.load 0 (1048 + 8 * x) 8) (.bin .mul .W64 (.load 0 (1048 + 8 * x) 8) (.lit 2))) (.lit 6)), 1, 0)]
  bounds := [alignFact 1 16]

end

set_option Elab.async false

@[expose] public section

/-- Words `0` to `3` (`h = 0`) or `4` to `7` of region `r`. -/
def loadA (r h : Nat) : List Sym := mkLanes 4 fun t ↦ .load r (32 * h + 8 * t) 8

/-- `embHalfS`, its operands in the order of this code's `vpand`. -/
def embHalfP (A : List Sym) : List Sym × List Sym :=
  let n0 := andL c15L A
  let n1 := andL c15L (shrW 4 A)
  let lk := lkS n0 n1
  let low := orL (xorL (andL mff00L (lk 1 1)) (shlW 8 (lk 1 0)))
    (xorL (andL m00ffL (lk 0 0)) (shrW 8 (lk 0 1)))
  let high := xorL (shrW 8 (lk 2 1)) (andL m00ffL (lk 2 0))
  ((unpackLanes false .W16 4 low high).getD [], (unpackLanes true .W16 4 low high).getD [])

/-- **The word `t < 16` of a position's packs**, the position's words in region `r`: two packs, lane `t` of the eight registers that `embed` leaves. -/
def packS (r t : Nat) : Sym :=
  let fs := embHalfP (loadA r (t / 8))
  vlaneAt (if t / 2 % 2 = 0 then fs.1 else fs.2) (2 * (t / 2 % 4 / 2) + t % 2)

/-- Pack `q` of the words `w`, zero-extended. -/
def pkS (w : Nat → Sym) (q : Nat) : Sym := if q % 2 = 0 then .un .trunc .W32 (w (q / 2)) else .bin .shr .W64 (w (q / 2)) (.lit 32)

/-- Product `q` of the packs at the frame offsets `a`, `b`, `c`. -/
def prodS (a b c q : Nat) : Sym :=
  .bin .xor .W64 (.bin .clmul .W64 (pkS (fun t ↦ .load 0 (b + 8 * t) 8) q) (pkS (fun t ↦ .load 0 (c + 8 * t) 8) q))
    (.bin .clmul .W64 (pkS (fun t ↦ .bin .xor .W64 (.load 0 (c + 8 * t) 8) (.load 0 (a + 8 * t) 8)) q) (.lit 0xb1b9b1))

/-- The two products of word `i` of a payload, the shift to the right of the first and the shift to the left of the second. -/
def packOf (i : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let k := 4 * (i / 3)
  if i % 3 = 0 then ((k, 0), (k + 1, 48)) else if i % 3 = 1 then ((k + 1, 16), (k + 2, 32)) else ((k + 2, 32), (k + 3, 16))

/-- The value `s` is `p₁ >> n₁ | p₂ << n₂`, `p q` the products. -/
def isPack (p : Nat → Sym) (i : Nat) (s : Sym) : Bool :=
  let ((q1, n1), (q2, n2)) := packOf i
  match s with
  | .bin .or .W64 (.bin .shr .W64 a (.lit n)) (.bin .shl .W64 b (.lit n')) =>
    n == n1 && n' == n2 && XorForm.check a (p q1) && XorForm.check b (p q2)
  | .bin .or .W64 a (.bin .shl .W64 b (.lit n')) => n1 == 0 && n' == n2 && XorForm.check a (p q1) && XorForm.check b (p q2)
  | _ => false

/-- The embeddings' offsets in the frame, for the products at `x`. -/
def eO (x j : Nat) : Nat := 1280 + 128 * ((x + j) % 5)

end

public section

/-- What a walk's conditions say of the position and of R14. -/
@[expose] def prC (x : Nat) : List (SBool × Bool) :=
  [((SBool.cmp .eq .W64 (.reg .r14) (.lit 1)).not, false), ((SBool.cmp .ult .W64 (.load 0 (1048 + 8 * x) 8) (.lit 1600)).not, false)]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
