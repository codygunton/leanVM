module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Terms
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Terms
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import Elf.X64.Sym.Affine
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Affine
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# An iteration of `quad_sums` over a run's positions, run by the symbolic executor (x86-64)

An iteration goes from `.LRoundAdd_33` (directive 289) to its next arrival there or at the outer loop's latch (653). It is two walks, so that
the kernel's check of each stays small:

- `wPairs` (`289 → 594`): the loads of four positions, `mul_split` of the four rows (four iterations, unrolled: R14 is a literal), the quad
  terms; its regions are `Terms`'s, region 0 the frame from RSP (32-aligned). `pair_sym`: the pairs it stores from `RSP + 2624` are `termS`.
- `wAcc` (`594 → 289, 653`): the pairs' products added into the eight accumulators (eight iterations, unrolled), the counters; its only region
  is the frame. `acc_sym`: the accumulators from `RSP + 1216` are `accOut` of the pairs in the frame.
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

sym_walk wPairs := run code jumps [594] 289 innerS

/-- At `.LRoundAdd_36`: the frame, the pointers to the accumulators and the pairs. -/
@[expose] public def accS : SState :=
  init [frameLocals] [(.rsp, .ptr 0 0), (.rdx, .ptr 0 2784), (.r13, .ptr 0 1376), (.r14, .lit 1280)] [] [alignFact 0 32, alignFact 0 16]

sym_walk wAcc := run code jumps [289, 653] 594 accS

@[expose] public section

/-- The word that a walk leaves at frame offset `o`. -/
def memW (S : SState) (o : Nat) : Sym := ((findWrite 0 o S.mem).map Prod.fst).getD (.lit 0)

/-- The offset of pair `m`'s word `k`, lane `j`, of its left (`s = 0`) or right (`s = 1`) side. -/
def pairOff (m s k j : Nat) : Nat := 2624 + 192 * m + 96 * s + 32 * k + 8 * j

/-- The offset of accumulator `m`'s word `w` of slot `t`. -/
def accOff (m t w : Nat) : Nat := 1216 + 160 * m + 32 * t + 8 * w

/-- Pair `m`'s stored words, as `wPairs` leaves them. -/
def pairW (m s : Nat) : ℕ → ℕ → Sym := fun k j ↦ memW wPairs.S0 (pairOff m s k j)

/-- Pair `m`'s words, as `wAcc` reads them. -/
def pairL (m s : Nat) : ℕ → ℕ → Sym := fun k j ↦ .load 0 (pairOff m s k j) 8

end

public section

/-- The loop's condition: R11, the positions' counter, not down to zero. -/
@[expose] def innerCond : SBool := (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r11) (.lit 1)) (.lit 0)).not

theorem pairs_leaves : run code jumps [594] 289 innerS = some [⟨[], wPairs.S0, .at 594⟩] := wPairs

theorem acc_leaves : run code jumps [289, 653] 594 accS =
    some [⟨[(innerCond, true)], wAcc.S0, .at 289⟩, ⟨[(innerCond, false)], wAcc.S0, .at 653⟩] := wAcc

/-- `r` is the frame's address plus `o`. -/
@[expose] def frPtr (S : SState) (r : Reg64) (o : Nat) : Bool :=
  match S.reg r with
  | some v => affEq v (.bin .add .W64 (.reg .rsp) (.lit o))
  | none => false

/-- **The registers at `594`**: the pointers and the counter of `accS`, the others but RDX, R13, R14 kept. -/
theorem pairs_regs : frPtr wPairs.S0 .rdx 2784 = true ∧ frPtr wPairs.S0 .r13 1376 = true ∧ wPairs.S0.reg .r14 = some (.lit 1280) ∧
    (∀ r ∈ allRegs, r ≠ .rdx → r ≠ .r13 → r ≠ .r14 → wPairs.S0.reg r = some (.reg r)) := by
  heavy_decide

theorem frPtr_eval [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Reg64} {o : Nat} (h : frPtr S r o = true) :
    NativeRustcX64.reg m r = env.regs .rsp + BitVec.ofNat 64 o := by
  unfold frPtr at h
  split at h
  · rename_i v hv
    refine (hm.regs r v hv).trans ((affEq_eval h).trans ?_)
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  · cases h

/-- **The registers at the end**: RAX four positions on, R11 one less; RDX, R13, R14 the loops' leftovers. -/
theorem acc_regs : wAcc.S0.reg .rax = some (.bin .add .W64 (.lit 4) (.reg .rax)) ∧
    wAcc.S0.reg .r11 = some (.bin .sub .W64 (.reg .r11) (.lit 1)) ∧
    (∀ r ∈ allRegs, r ≠ .rax → r ≠ .r11 → r ≠ .rdx → r ≠ .r13 → r ≠ .r14 →
      wAcc.S0.reg r = some (.reg r) ∨ r = .rsp ∧ wAcc.S0.reg r = some (.ptr 0 0)) := by
  heavy_decide

/-- A write in the frame, apart from the loop's variables below `160`, the sources from `656` to `1056` and the broadcast constants from
`4192` to `4320`. -/
@[expose] def wrFr (w : Write) : Bool := w.r == 0 && decide (160 ≤ w.off) &&
    decide (w.off + w.n ≤ frameLocals) && (decide (w.off + w.n ≤ 656) || decide (1056 ≤ w.off)) &&
    (decide (w.off + w.n ≤ 4192) || decide (4320 ≤ w.off))

/-- **The writes** of `wPairs`, which also spare the accumulators. -/
theorem pairs_writes_b : wPairs.S0.mem.all (fun w ↦ wrFr w && (decide (w.off + w.n ≤ 1216) || decide (2496 ≤ w.off))) = true := by
  heavy_decide

theorem acc_writes_b : wAcc.S0.mem.all wrFr = true := by
  heavy_decide

theorem wrFr_iff {w : Write} (h : wrFr w = true) : w.r = 0 ∧ 160 ≤ w.off ∧ w.off + w.n ≤ frameLocals ∧
    (w.off + w.n ≤ 656 ∨ 1056 ≤ w.off) ∧ (w.off + w.n ≤ 4192 ∨ 4320 ≤ w.off) := by
  simp only [wrFr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

theorem pairs_writes : ∀ w ∈ wPairs.S0.mem, wrFr w = true ∧ (w.off + w.n ≤ 1216 ∨ 2496 ≤ w.off) := fun w hw ↦ by
  have := List.all_eq_true.mp pairs_writes_b w hw
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using this

theorem acc_writes : ∀ w ∈ wAcc.S0.mem, wrFr w = true := List.all_eq_true.mp acc_writes_b

/-- The pairs' words are written whole. -/
theorem pairs_whole_b : ((List.range 192).all fun i ↦ (List.range 8).all fun b ↦
    findWrite 0 (2624 + 8 * i + b) wPairs.S0.mem == some (memW wPairs.S0 (2624 + 8 * i), b)) = true := by
  heavy_decide

theorem pairs_whole : ∀ i < 192, ∀ b < 8, findWrite 0 (2624 + 8 * i + b) wPairs.S0.mem = some (memW wPairs.S0 (2624 + 8 * i), b) := by
  have := pairs_whole_b
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this

/-- The accumulators' words are written whole. -/
theorem acc_whole_b : ((List.range 8).all fun m ↦ (List.range 5).all fun t ↦ (List.range 4).all
    fun w ↦ (List.range 8).all fun b ↦
      findWrite 0 (accOff m t w + b) wAcc.S0.mem == some (memW wAcc.S0 (accOff m t w), b)) = true := by
  heavy_decide

theorem acc_whole : ∀ m < 8, ∀ t < 5, ∀ w < 4, ∀ b < 8,
    findWrite 0 (accOff m t w + b) wAcc.S0.mem = some (memW wAcc.S0 (accOff m t w), b) := by
  have := acc_whole_b
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this

/-- **The pairs** are `quadTerms`' (`termS`). -/
theorem pair_sym : ∀ m < 8, ∀ k < 3, ∀ j < 4,
    XorForm.check (pairW m 0 k j) (termS m k j).1 = true ∧
    XorForm.check (pairW m 1 k j) (termS m k j).2 = true := by
  heavy_decide

/-- **The accumulators** gain the pairs' products (`accOut`). -/
theorem acc_sym : ∀ m < 8, ∀ t < 5, ∀ w < 4,
    XorForm.check (memW wAcc.S0 (accOff m t w)) (accOut (pairL m 0) (pairL m 1) (.load 0 (accOff m t w) 8) t w) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
