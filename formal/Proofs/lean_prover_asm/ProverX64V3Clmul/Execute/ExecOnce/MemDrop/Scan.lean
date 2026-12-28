module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Links

/-!
# `drop_glue::<Mem>` (x86-64): the links' scan

From `b6` (the pages and the page table's buffer given back) to `b17` (the links' `Vec<u32>`s and
their table given back): `Cx.links`. The scan's state at the group's head (`b10`) or at a bucket
(`b12`) is `Sc`: the full-bucket iterator (`It`) in group `G` from bit `j0` after `v` full
buckets, its registers (R12 the group's buckets' end, R13 the next group's control bytes, R14 the
group's mask from `j0`, R15 the full buckets left, RBP `free`), the frame's local the mask.

- `Cx.bucket`: at a full bucket (`b12`): its `Vec`'s buffer freed if its capacity is not `0`
  (`b13`, `b14`), its bit cleared (`b9`): the head, or `b15` after the last;
- `Cx.groups`: past groups without a full bucket (`b11`), to the next bucket;
- `Cx.scan`: from the head to `b15`, by induction on the full buckets left;
- `Cx.links`: `b6` to `b8`, the scan, `b15` and `b16`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open ProverX64V3Clmul.Execute.ExecuteMemMem

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr

open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes pageRegs)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits CtrlAt notGrpS mergeGrpS notGrp_low16
  mergeGrp_low16 iter_ctz ctz32_apply)

open ProverAsm.Model.Execute (Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Runtime.HashTable (RawTable)

public section

/-! ## Arithmetic -/

/-- A register of a start state without known registers is its atom. -/
theorem init_reg' (rs : List Nat) (l : List (Label × Nat)) (b : List (Sym × Nat))
    (al : List (Sym × Nat × Int)) (r : Reg64) : (init rs [] l b al).reg r = some (.reg r) := by
  cases r <;> rfl

/-- A register a block leaves as it is keeps its value. -/
theorem kept_of [Kraken.Labels] {env : Env} {S0 S' : SState} {m m' : MachineData} {r : Reg64}
    (hm : Match env S0 m) (hm' : Match env S' m') (h0 : S0.reg r = some (.reg r))
    (h1 : S'.reg r = some (.reg r)) : m'.regs.get64 r = m.regs.get64 r :=
  reg_kept hm hm' (h1.trans h0.symm) (by rw [h0]; rfl)

theorem replaceLow_lo (y : BitVec 64) (v : BitVec 16) : (y.replaceLow v).toNat % 2 ^ 16 = v.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) y) ++ v).toNat % 2 ^ 64 % 2 ^ 16 = v.toNat
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq]
  have := v.isLt
  omega

/-- **`b11`'s test**: the xor of the mask with `-1` is zero exactly when the merged mask's low 16
bits are. -/
theorem xor_cond (x : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 0) =
      decide ((BinOp.apply .merge .W16 x
        (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615))).toNat % 2 ^ 16 = 0) := by
  show (low .W16 _ == low .W16 (BitVec.ofNat 64 0)) = decide ((x.replaceLow (low .W16 _)).toNat % 2 ^ 16 = 0)
  rw [replaceLow_lo]
  generalize low .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)) = z
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rfl

/-- **`b10`'s test**: the low 16 bits of R14 not zero. -/
theorem and16_cond (x : BitVec 64) :
    (!CmpOp.apply .eq .W16 (BinOp.apply .and .W16 x x) (BitVec.ofNat 64 0)) =
      !decide (x.toNat % 2 ^ 16 = 0) := by
  congr 1
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low,
    toNat_ext, toNat_low]
  simp [Width.bits]

/-- The index of the lowest bit times 32 (`shl $5` on 32 bits), the index below 16. -/
theorem ctzShl (b : Nat) (hb : b < 16) :
    (BinOp.apply .shl .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 5)) = BitVec.ofNat 64 (32 * b) := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hs]
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b * 2 ^ 5 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 32 * b < 2 ^ 64)]
  omega

/-- `shl $5` on 64 bits. -/
theorem shl5 (x : Nat) (hx : 32 * x < 2 ^ 64) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 5)) = BitVec.ofNat 64 (32 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hs]
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 32 * x < 2 ^ 64), show 2 ^ 5 = 32 from rfl, Nat.mul_comm x 32,
    Nat.mod_eq_of_lt hx]

/-- `a - ofNat x - ofNat y = a - ofNat (x + y)`. -/
theorem sub_sub_ofNat (a : BitVec 64) (x y : Nat) :
    a - BitVec.ofNat 64 x - BitVec.ofNat 64 y = a - BitVec.ofNat 64 (x + y) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

/-- A 16-aligned base satisfies `alignFact`. -/
theorem align16 [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
    show (16 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-! ## The links' table's block -/

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {lvh : Nat → VecHdr}

/-! ## The scan's states -/

/-- `cmp` of two words. -/
theorem cmp_eq_nat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
