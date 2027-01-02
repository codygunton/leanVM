module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalksState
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
