module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Mem
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Mem
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The payloads' loop, run by the symbolic executor (x86-64)

An iteration of the loop over the slices (`.LProverPartClosure1_16`, directive `139`) packs the products of five positions.

- `wPos` (`139 → 151`): the five positions, at `RSP + 1048`.
- `wEmb` (`151 → 151`, `262`): a position's words embedded, `128` bytes from `RSP + 7648`. `emb_sym`: they are `packS`, the words that `embHalfP` builds.
- `wPr0` to `wPr4` (`268 → 268`, `136`): a position's products, four packs to three words, into its payload. `prod_sym`: word `i` is made of the products that `partPack` says.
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

sym_walk wTst := runZ code jumps [268, 136] 0 263 smT.tpl.S
sym_walk wNxt := runZ code jumps [139, 489] 0 136 smT.tpl.S
sym_walk wRow := runZ code jumps [139] 0 128 smT.tpl.S
sym_walk wEnd := runZ code jumps [128, 493] 0 489 smT.tpl.S

sym_walk wPos := runZ code jumps [151] 0 139 posT.tpl.S
sym_walk_shared wEmb := runZ code jumps [1879, 1885, 151, 262] 0 151 embT.tpl.S

sym_walk wPr0 := runZ code jumps [1904, 1897, 268, 136] 40 268 (prodT 0).tpl.S
sym_walk wPr1 := runZ code jumps [1904, 1897, 268, 136] 40 268 (prodT 1).tpl.S
sym_walk wPr2 := runZ code jumps [1904, 1897, 268, 136] 40 268 (prodT 2).tpl.S
sym_walk wPr3 := runZ code jumps [1904, 1897, 268, 136] 40 268 (prodT 3).tpl.S
sym_walk wPr4 := runZ code jumps [1904, 1897, 268, 136] 40 268 (prodT 4).tpl.S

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

theorem emb_sym : ∀ t < 16, loadSym wEmb.S1.mem 3 (8 * t) 8 = packS 2 t ∧ loadSym wEmb.S2.mem 3 (8 * t) 8 = packS 2 t := by decide +kernel

theorem emb_pos : ∀ x < 5, loadSym wPos.S0.mem 0 (1048 + 8 * x) 8 = posS x := by heavy_decide

/-- What the walks leave in the registers, and where they write. -/
theorem pos_regs : wPos.S0.reg .rsp = some (.ptr 0 0) ∧ wPos.S0.reg .rax = some (.lit 14) ∧ wPos.S0.reg .rcx = some (.ptr 0 1048) ∧
    wPos.S0.reg .r15 = some (adS (.reg .r15) (.lit 1)) ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], wPos.S0.reg r = some (.reg r)) ∧
    writesWithin wPos.S0 [(0, 1048, 1088)] = true := by heavy_decide

theorem emb_regs : (∀ S ∈ [wEmb.S1, wEmb.S2], S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rax = some (adS (.lit 16) (.reg .rax)) ∧ S.reg .rcx = some (adS (.lit 8) (.reg .rcx)) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], S.reg r = some (.reg r)) ∧ writesWithin S [(3, 0, 128)] = true) ∧
    wEmb.S2.reg .rdi = some (.ptr 0 1280) ∧ wEmb.S2.reg .rsi = some (.ptr 0 7648) ∧ wEmb.S2.reg .rdx = some (.lit 640) := by decide +kernel

/-- The small walks of the loops' heads and ends. -/
theorem sm_regs : (∀ r ∈ allRegs, r ≠ .rsp → r ≠ .rax → r ≠ .rsi → wTst.S1.reg r = some (.reg r)) ∧ wTst.S1.reg .rsp = some (.ptr 0 0) ∧
    wTst.S1.reg .rax = some (.lit 0) ∧ wTst.S1.reg .rsi = some (.lit 0) ∧ wTst.S1.mem = [] ∧
    (∀ r ∈ allRegs, r ≠ .rsp → wNxt.S0.reg r = some (.reg r)) ∧ wNxt.S0.reg .rsp = some (.ptr 0 0) ∧ wNxt.S0.mem = [] ∧
    (∀ r ∈ allRegs, r ≠ .rsp → r ≠ .rax → wEnd.S0.reg r = some (.reg r)) ∧ wEnd.S0.reg .rsp = some (.ptr 0 0) ∧ wEnd.S0.reg .rax = some (.load 0 64 8) ∧ wEnd.S0.mem = [] ∧
    (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], wRow.S0.reg r = some (.reg r)) ∧ wRow.S0.reg .rsp = some (.ptr 0 0) ∧ wRow.S0.reg .r15 = some (.lit 0) ∧
    wRow.S0.reg .rbx = some (adS (.bin .shl .W64 (.reg .rax) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rax) (.lit 6)) (.lit 4))) ∧
    loadSym wRow.S0.mem 0 64 8 = adS (.reg .rax) (.lit 1) ∧ writesWithin wRow.S0 [(0, 64, 72)] = true := by heavy_decide

/-- The products' leaves that go on. -/
@[expose] def prL : Nat → SState
  | 0 => wPr0.S2
  | 1 => wPr1.S2
  | 2 => wPr2.S2
  | 3 => wPr3.S2
  | _ => wPr4.S2

theorem prod_regs : ∀ x < 5, (prL x).reg .rsp = some (.ptr 0 0) ∧ (prL x).reg .rax = some (.lit (128 * (x + 1))) ∧ (prL x).reg .rsi = some (.lit (x + 1)) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], (prL x).reg r = some (.reg r)) ∧
    writesWithin (prL x) [(0, 32, 64), (0, 96, 224), (0, 448, 512), (0, 672, 704), (1, 0, 192)] = true := by heavy_decide

theorem prod_sym : ∀ x < 5, ∀ i < 24, isPack (prodS (eO x 0) (eO x 1) (eO x 2)) i (loadSym (prL x).mem 1 (8 * i) 8) = true := by heavy_decide

/-- What a walk's conditions say of the position and of R14. -/
@[expose] def prC (x : Nat) : List (SBool × Bool) :=
  [((SBool.cmp .eq .W64 (.reg .r14) (.lit 1)).not, false), ((SBool.cmp .ult .W64 (.load 0 (1048 + 8 * x) 8) (.lit 1600)).not, false)]

/-- The leaves of a product's walk: two panics, and the next position or the next slice. -/
@[expose] def PrLeaves (x : Nat) (lv : List Leaf) : Prop := ∀ lf ∈ lv,
  (lf.stop = .at 1904 ∧ lf.conds = [((SBool.cmp .ult .W64 (.load 0 (1048 + 8 * x) 8) (.lit 1600)).not, true)]) ∨
  (lf.stop = .at 1897 ∧ ((SBool.cmp .eq .W64 (.reg .r14) (.lit 1)).not, true) ∈ lf.conds) ∨
  (lf.stop = .at (if x = 4 then 136 else 268) ∧ lf.conds = prC x ∧ lf.S = prL x)

theorem pr_leaves : ∀ x < 5, ∃ lv, runZ code jumps [1904, 1897, 268, 136] 40 268 (prodT x).tpl.S = some lv ∧ PrLeaves x lv := by
  intro x hx
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, wPr0, ?_⟩
    simp [PrLeaves, prC, prL]
  · refine ⟨_, wPr1, ?_⟩
    simp [PrLeaves, prC, prL]
  · refine ⟨_, wPr2, ?_⟩
    simp [PrLeaves, prC, prL]
  · refine ⟨_, wPr3, ?_⟩
    simp [PrLeaves, prC, prL]
  · refine ⟨_, wPr4, ?_⟩
    simp [PrLeaves, prC, prL]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
