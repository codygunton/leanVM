module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Terms
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Terms
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# An iteration of `quad_sums` over a run's positions, run by the symbolic executor (x86-64)

`wInner` walks from `.LRoundAdd_33` (directive 289) to its next arrival there or at the outer
loop's latch (653): the loads of four positions (`b33`), `mul_split` of the four rows (`b34`, four
iterations, unrolled: R14 is a literal), the quad terms (`b35`), their products added into the
eight accumulators (`b36`, eight iterations, unrolled), the counters (`b37`). Its regions are
`Terms`'s, region 0 the frame from RSP (32-aligned).

Its results, compared with `Terms`' terms by `XorForm`:

- `pair_sym`: the pairs it stores from `RSP + 2624` are `termS`;
- `acc_sym`: the accumulators from `RSP + 1216` are `accOut` of the stored pairs (kept whole,
  `XorForm.checkA`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd

@[expose] public section

/-- The frame's locals: the bytes from RSP to the pushes. -/
abbrev frameLocals : Nat := 4736

/-- A row's pointer plus RAX's words: the iteration's first position. -/
def ixS (b : Sym) : Sym := mkAdd64 b (mkBin .mul .W64 (.reg .rax) (.lit 8))

/-- The bases of regions 1 to 12 less RAX's words: the weights' split constants (stack words `152`,
`144`, `136`), the constants (RSI), the rows' `T1` (RDI, R8, RBX, R15) and `T2` entries (RCX,
R12, R9, R10). -/
def rowBases : List Sym :=
  [.load 0 152 8, .load 0 144 8, .load 0 136 8, .reg .rsi,
    .reg .rdi, .reg .r8, .reg .rbx, .reg .r15, .reg .rcx, .reg .r12, .reg .r9, .reg .r10]

/-- A row region's bytes: three words of `1600` entries, the last read 32 bytes at the third. -/
abbrev rowBytes : Nat := 25632

/-- At `.LRoundAdd_33`: the frame, the twelve row regions (read-only). -/
def innerS : SState :=
  initRo (List.range' 1 12) (frameLocals :: List.replicate 12 rowBytes) [] []
    [alignFact 0 32, alignFact 0 16]
    ((.reg .rsp, 0, 0) :: rowBases.zipIdx.map fun (b, i) ↦ (ixS b, i + 1, 0))

/-- `jumpTable code`, written out (`#eval jumpTable code`): the walks' jump hints, so that a walk's
kernel check does not search the code for them. -/
def jumps : List (Nat × Nat) :=
  [(39, 994), (42, 994), (44, 994), (46, 994), (48, 994), (50, 994), (59, 1101), (66, 1101),
    (73, 1101), (80, 1101), (87, 1101), (94, 1101), (101, 1101), (108, 1101), (115, 1101),
    (122, 1101), (129, 1101), (136, 1101), (143, 1101), (150, 1101), (157, 1101), (164, 1101),
    (171, 1101), (178, 1101), (185, 1101), (192, 1101), (199, 1101), (206, 1101), (213, 1101),
    (220, 1101), (452, 370), (649, 594), (652, 289), (659, 257), (968, 1000), (980, 1107),
    (992, 976), (993, 1003), (1091, 1010)]

end

set_option Elab.async false

sym_walk wInner := run code jumps [289, 653] 289 innerS

@[expose] public section

/-- The word the iteration leaves at frame offset `o`. -/
def memW (o : Nat) : Sym := ((findWrite 0 o wInner.S0.mem).map Prod.fst).getD (.lit 0)

/-- The offset of pair `m`'s word `k`, lane `j`, of its left (`s = 0`) or right (`s = 1`) side. -/
def pairOff (m s k j : Nat) : Nat := 2624 + 192 * m + 96 * s + 32 * k + 8 * j

/-- The offset of accumulator `m`'s word `w` of slot `t`. -/
def accOff (m t w : Nat) : Nat := 1216 + 160 * m + 32 * t + 8 * w

/-- Pair `m`'s stored words. -/
def pairW (m s : Nat) : ℕ → ℕ → Sym := fun k j ↦ memW (pairOff m s k j)

/-- Pair `m`'s stored words, kept whole by the check. -/
def pairAtoms (m : Nat) : List Sym :=
  (List.range 2).flatMap fun s ↦ (List.range 3).flatMap fun k ↦ (List.range 4).map (pairW m s k)

end

public section

/-- The loop's condition: R11, the positions' counter, not down to zero. -/
@[expose] def innerCond : SBool := (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r11) (.lit 1)) (.lit 0)).not

theorem inner_leaves : run code jumps [289, 653] 289 innerS =
    some [⟨[(innerCond, true)], wInner.S0, .at 289⟩, ⟨[(innerCond, false)], wInner.S0, .at 653⟩] :=
  wInner

/-- **The registers**: RAX four positions on, R11 one less; RDX, R13, R14 the loops' leftovers. -/
theorem inner_regs : wInner.S0.reg .rax = some (.bin .add .W64 (.lit 4) (.reg .rax)) ∧
    wInner.S0.reg .r11 = some (.bin .sub .W64 (.reg .r11) (.lit 1)) ∧
    (∀ r ∈ allRegs, r ≠ .rax → r ≠ .r11 → r ≠ .rdx → r ≠ .r13 → r ≠ .r14 →
      wInner.S0.reg r = some (.reg r)) := by
  heavy_decide

/-- **The writes**: in the frame, apart from the loop's variables below `160`, the sources from
`656` to `1056` and the broadcast constants from `4192` to `4320`. -/
theorem inner_writes_b : wInner.S0.mem.all (fun w ↦ w.r == 0 && decide (160 ≤ w.off) &&
    decide (w.off + w.n ≤ frameLocals) && (decide (w.off + w.n ≤ 656) || decide (1056 ≤ w.off)) &&
    (decide (w.off + w.n ≤ 4192) || decide (4320 ≤ w.off))) = true := by
  heavy_decide

theorem inner_writes : ∀ w ∈ wInner.S0.mem, w.r = 0 ∧ 160 ≤ w.off ∧ w.off + w.n ≤ frameLocals ∧
    (w.off + w.n ≤ 656 ∨ 1056 ≤ w.off) ∧ (w.off + w.n ≤ 4192 ∨ 4320 ≤ w.off) := by
  intro w hw
  have := List.all_eq_true.mp inner_writes_b w hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  omega

/-- The accumulators' words are written whole. -/
theorem inner_accW_b : ((List.range 8).all fun m ↦ (List.range 5).all fun t ↦ (List.range 4).all
    fun w ↦ (List.range 8).all fun b ↦
      findWrite 0 (accOff m t w + b) wInner.S0.mem == some (memW (accOff m t w), b)) = true := by
  heavy_decide

theorem inner_accW : ∀ m < 8, ∀ t < 5, ∀ w < 4, ∀ b < 8,
    findWrite 0 (accOff m t w + b) wInner.S0.mem = some (memW (accOff m t w), b) := by
  have := inner_accW_b
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this

/-- **The pairs** are `quadTerms`' (`termS`). -/
theorem pair_sym : ∀ m < 8, ∀ k < 3, ∀ j < 4,
    XorForm.check (pairW m 0 k j) (termS m k j).1 = true ∧
    XorForm.check (pairW m 1 k j) (termS m k j).2 = true := by
  heavy_decide

/-- **The accumulators** gain the pairs' products (`accOut`). -/
theorem acc_sym : ∀ m < 8, ∀ t < 5, ∀ w < 4,
    XorForm.checkA (pairAtoms m) (memW (accOff m t w))
      (accOut (pairW m 0) (pairW m 1) (.load 0 (accOff m t w) 8) t w) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
