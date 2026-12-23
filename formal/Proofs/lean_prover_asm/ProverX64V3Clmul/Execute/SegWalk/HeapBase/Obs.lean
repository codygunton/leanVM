module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Tail
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe
public import ProverX64V3Clmul.Execute.SegWalk.GLog.HomeSlot
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `heap_base::<Segment>` (x86-64): `observe`'s end and the code's arithmetic

`observe(cell)` inlined ends at `.LBB538_23` (`114`, the word in `K`) or `.LBB538_22` (`99`, not),
with the word's limbs in R13, RBP, RBX and the machine `observe`'s (`AtObs`, `ObsDone`).

- `trunc32_eq`, `shr16_eq`, `mul8_eq`, `off32_eq`: the code's 32-bit arithmetic on the cell;
- `cell_loads`: a cell's limbs and state in a walk's region;
- `obs_regs`: the limbs at `observe`'s end.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (inK Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **At `observe`'s end**: a body state of `observe`'s machine, the word's limbs in R13, RBP,
RBX. -/
structure AtObs [Kraken.Labels] (c : Ctx) (st : MachineData) : Prop where
  body : ∃ σ1 h1 tb1, Body c σ1 h1 (obsS c.s c.cell) tb1 st
  r13 : reg st .r13 = (obsW c.s c.cell).c0.lane.toBitVec
  rbp : reg st .rbp = (obsW c.s c.cell).c1.lane.toBitVec
  rbx : reg st .rbx = (obsW c.s c.cell).c2.lane.toBitVec

/-- **`observe` done**: at `114` with the word in `K`, or at `99` with it not. -/
def ObsDone [Host] (k : Nat) (c : Ctx) (st : MachineState) : Prop :=
  AtObs c st.data ∧
    ((st.pc = Host.addrOf (k + 114) ∧ (obsW c.s c.cell).c1 = 0 ∧ (obsW c.s c.cell).c2 = 0) ∨
      (st.pc = Host.addrOf (k + 99) ∧ ¬ ((obsW c.s c.cell).c1 = 0 ∧ (obsW c.s c.cell).c2 = 0)))

end

public section

/-! ## The code's arithmetic -/

theorem trunc32_eq (x : BitVec 64) :
    UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.setWidth 32).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, ext, low]

theorem shr16_eq {c : Nat} (hc : c < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 c) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (c / 65536) := by
  apply BitVec.eq_of_toNat_eq
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := by decide
  simp only [BinOp.apply, h16]
  simp [ext, low, Nat.shiftRight_eq_div_pow]
  omega

theorem mul8_eq (i : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

theorem off32_eq (c : Nat) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (c % 65536)) := by
  apply BitVec.eq_of_toNat_eq
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, UnOp.apply, h5]
  simp [ext, low, Nat.shiftLeft_eq]
  omega

theorem ofNat_lane (u : UInt64) : BitVec.ofNat 64 u.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

/-- A word of 32 bits, compared in 32 bits. -/
theorem low32_ofNat {v : Nat} (hv : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat % 2 ^ 32 = v := by
  rw [BitVec.toNat_ofNat]; omega

theorem low32_reg (x : BitVec 64) : x.toNat % 2 ^ 32 = (x.setWidth 32).toNat := by
  simp [BitVec.toNat_setWidth]

/-- `K`'s zero, by its lane. -/
theorem k_zero_iff {a : K} : a = 0 ↔ a.lane.toBitVec = 0#64 := GLog.k_eq_zero

/-- **The word in `K`**: the `or` of its upper limbs zero. -/
theorem or_zero_iff (v : E) :
    (v.c2.lane.toBitVec ||| v.c1.lane.toBitVec) = 0#64 ↔ v.c1 = 0 ∧ v.c2 = 0 := by
  rw [k_zero_iff, k_zero_iff]
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have := congrArg (·.getLsbD i) h <;> simp_all
  · rintro ⟨h1, h2⟩; rw [h1, h2]; rfl

theorem inK_ok {v : E} (h : v.c1 = 0 ∧ v.c2 = 0) : inK v = .ok v.c0 := by
  unfold inK; simp only [h, and_self, ↓reduceIte]; rfl

theorem inK_err {v : E} (h : ¬ (v.c1 = 0 ∧ v.c2 = 0)) : inK v = .error (.notInK v) := by
  unfold inK; simp only [h, ↓reduceIte]; rfl

/-- The state byte's test against `1`: linked. -/
theorem state_eq1 (x : CellState) :
    CmpOp.apply .eq .W8 (BitVec.ofNat 64 (stateCode x)) (BitVec.ofNat 64 1) =
      decide (x = .linked) := by
  cases x <;> decide

/-- The state byte's test against `0`: unwritten. -/
theorem state_eq0 (x : CellState) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32
      (BitVec.ofNat 64 (stateCode x))) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (stateCode x))))
      (BitVec.ofNat 64 0) = decide (x = .unwritten) := by
  cases x <;> decide

/-- The state byte's test against `1` in 32 bits: linked. -/
theorem state_eq1' (x : CellState) :
    CmpOp.apply .eq .W32 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (stateCode x)))
      (BitVec.ofNat 64 1) = decide (x = .linked) := by
  cases x <;> decide

variable [Kraken.Labels]

/-- **A cell's limbs and state byte** in a walk's region at its address. -/
theorem cell_loads {env : Env} {r : Nat} {a : BitVec 64} {x : Cell} (hb : env.base r = a)
    (hx : CellAt env.mem0 a x) :
    env.load r 0 8 = x.word.c0.lane.toBitVec ∧ env.load r 8 8 = x.word.c1.lane.toBitVec ∧
      env.load r 16 8 = x.word.c2.lane.toBitVec ∧
      env.load r 28 1 = BitVec.ofNat 64 (stateCode x.state) := by
  have h0 : WordAt env.mem0 (a + BitVec.ofNat 64 0) 8 x.word.c0.lane.toNat := by
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
    exact hx.c0
  refine ⟨?_, ?_, ?_, LoopEnv.load_of_wordAt hb hx.state⟩
  · rw [LoopEnv.load_of_wordAt hb h0, ofNat_lane]
  · rw [LoopEnv.load_of_wordAt hb hx.c1, ofNat_lane]
  · rw [LoopEnv.load_of_wordAt hb hx.c2, ofNat_lane]

omit [Kraken.Labels] in
/-- The word's `in_k` test: its upper limbs' `or` zero. -/
theorem k_test (v : E) :
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 v.c2.lane.toBitVec v.c1.lane.toBitVec)
      (BitVec.ofNat 64 0) = decide (v.c1 = 0 ∧ v.c2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact or_zero_iff v

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
