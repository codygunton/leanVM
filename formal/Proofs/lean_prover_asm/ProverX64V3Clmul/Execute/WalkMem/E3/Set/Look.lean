module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the cell's lookup and store

`SetSt`: the handler's state past the entry, the loop at some `s'` (the entry's `s` with the
`Mem`, the runtime and `TABLE` changed). From the lookup (`.LBB484_612`, 3673), `a < used`, the
walk `wLook` reads the cell (`cellEx`'s regions `5`, `6`):

- its page past the page table's length: the bounds panic at 8083, which `a < used` excludes;
- written with another word: `Mem::conflict`'s call (6689), `set_look`'s `hconf`;
- else the cell stored (`k`, `written`), at 3703 (`.LBB484_618`), CL whether it was linked.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverAsm.Model.Execute (Op maxCells Cell CellState)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {o : Nat} {kv : E}

/-- **The handler past the entry**, the cell `a` in range, the loop at `s'`: `s` at the entry `m0`;
at `m`, the loop in `s'` (`On`), a step from `m0`, the locals and the bytecode count's slot kept;
R15 `a`; RBX, RBP, R14 `k`'s lanes, spilled to `1024(%rsp)`, `1032`, `1040`; `s'` but for the
`Mem`, the runtime and `TABLE` the entry's. -/
structure SetSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (a : Nat) (kv : E) (s' : LS)
    (m : MachineData) : Prop where
  on0 : On c s L m0
  on : On c s' L m
  step : Step c s s' [] m0 m
  keeps : KeepsLocals c false m0 m
  count : WordAt m.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1)
  lt : a < maxCells
  r15 : reg m .r15 = BitVec.ofNat 64 a
  lanes : (reg m .rbx).toNat = kv.c0.lane.toNat ∧ (reg m .rbp).toNat = kv.c1.lane.toNat ∧
    (reg m .r14).toNat = kv.c2.lane.toNat
  spills : WordAt m.dmem (c.slot 1024) 8 kv.c0.lane.toNat ∧
    WordAt m.dmem (c.slot 1032) 8 kv.c1.lane.toNat ∧ WordAt m.dmem (c.slot 1040) 8 kv.c2.lane.toNat
  same : s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk

/-- Past the entry, the loop at the entry's state. -/
theorem EntSt.toSet {m0 m : MachineData} {a : Nat} (h0 : On c s L m0) (h : EntSt c s L m0 a kv m) :
    SetSt c s L m0 a kv s m :=
  ⟨h0, h.on, h.step, h.keeps, h.count, h.lt, h.r15, h.lanes, h.spills, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The lookup's arithmetic -/

section
variable [Kraken.Labels] {env : Env}

omit [Host] [Kraken.Labels] in
theorem low8_replaceLow (v : BitVec 64) (y : BitVec 8) : BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

omit [Host] in
/-- The state byte against `v`. -/
theorem state_eval {n v : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256)
    (hv : v < 256) :
    (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit v)).eval env = decide (n = v) := by
  show CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (env.load 6 28 1)) (BitVec.ofNat 64 v) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [UnOp.apply, low, ext, Width.bits] at this
    omega
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, low, ext, Width.bits]

omit [Host] in
/-- A lane of the cell against a register. -/
theorem lane_eval {off w : Nat} {r : Reg64} (h : env.load 6 off 8 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.load 6 off 8) (.reg r)).eval env = decide (w = (env.regs r).toNat) := by
  show CmpOp.apply .eq .W64 (env.load 6 off 8) (env.regs r) = _
  rw [h]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he; rw [← he, E1.toNat_ofNat_lt hw]
  · intro he; rw [he]; simp

omit [Host] in
/-- **The page's bound**: `a >> 16` below the page table's length. -/
theorem page_eval {a n : Nat} (h15 : env.regs .r15 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hn : env.load 2 16 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16))
      (.load 2 16 8)).eval env = decide (a / pageCells < n) := by
  show CmpOp.apply .ult .W64 (Sym.eval env (.bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)))
    (env.load 2 16 8) = _
  rw [pageS_eval h15 ha, hn]
  have hp : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hp, E1.toNat_ofNat_lt hn64]

omit [Host] in
/-- **CL after the store**: its low byte compared with `1`, whether the old state was `1`. -/
theorem lkRcx_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) :
    CmpOp.apply .eq .W8 (lkRcx.eval env) (BitVec.ofNat 64 1) = decide (n = 1) := by
  have hc := state_eval h hn (v := 1) (by decide)
  show (low .W8 (BinOp.apply .merge .W8 _ _) == low .W8 (BitVec.ofNat 64 1)) = _
  simp only [BinOp.apply, low, Width.bits, low8_replaceLow]
  rw [← hc]
  show (BitVec.setWidth 8 (if SBool.eval env _ then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) ==
    BitVec.setWidth 8 (BitVec.ofNat 64 1)) = _
  cases SBool.eval env _ <;> rfl

end

omit [Host] in
theorem stateCode_lt (x : CellState) : stateCode x < 256 := by cases x <;> decide

omit [Host] in
theorem stateCode_eq_two (x : CellState) : stateCode x = 2 ↔ x = .written := by
  cases x <;> decide

omit [Host] in
theorem stateCode_eq_one (x : CellState) : stateCode x = 1 ↔ x = .linked := by
  cases x <;> decide

omit [Host] in
/-- Two words with equal lanes are equal. -/
theorem word_eq {x y : E} (h0 : x.c0.lane.toNat = y.c0.lane.toNat)
    (h1 : x.c1.lane.toNat = y.c1.lane.toNat) (h2 : x.c2.lane.toNat = y.c2.lane.toNat) : x = y :=
  E.ext_c (K.lane_injective (UInt64.toNat_inj.mp h0)) (K.lane_injective (UInt64.toNat_inj.mp h1))
    (K.lane_injective (UInt64.toNat_inj.mp h2))

/-! ## A store to a cell of the `Mem` -/

/-- **A store to the `Mem`'s blocks is a step**: memory changed only in fixed regions and the
`Mem`'s blocks, which stay the blocks. -/
theorem Step.of_mem {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) {x : ProverAsm.Model.Execute.Mem GPow}
    (hb : s.hm.blocks x = s.hm.blocks s.mem) : Step c s { s with mem := x } [] m m' := by
  have hbl : ({ s with mem := x } : LS).blocks = s.blocks := by
    rw [LS.blocks_eq, LS.blocks_eq]; exact congrArg (· ++ _) hb
  have hr := Step.refl h
  have ht : Hints.tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨(h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hW p hw)).mono
    (fun p hp ↦ .inl hp) fun p hp ↦ hp, ?_, fun b hb' ↦ .inl ?_, hr.table, hr.g⟩
  · rw [hbl]; exact hr.live
  · rw [hbl] at hb'; simpa only [ht, List.append_nil] using hb'

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
