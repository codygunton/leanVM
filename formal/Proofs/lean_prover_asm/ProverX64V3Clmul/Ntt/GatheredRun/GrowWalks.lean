module

public import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks from the borrow of `SCRATCH` to the growth of its lines

Region `0` is the frame (520 bytes), region `1` the worker's `SCRATCH` cell (40 bytes). Both are written.

- `wA`, from the return of `register` (1593) to the borrow (27). It sets the state byte to `0`. Its other leaf, the
  panic of a cell in use (1596), has no run.
- `wB`, from the borrow (27). The claim needs `R13` words. The lines hold `8 * len` words. The leaves:
  - 87: the lines are enough (`8 * len` is not below R13);
  - 81: no run (`cNone`);
  - the call of `do_reserve_and_handle`, which returns to 1608: the capacity is too small (`cRoom`);
  - 52: the capacity is enough, the length is not.

The values are `linesS`, the lines that R13 words need, and `addS`, the lines to add. The conditions are read as
statements on numbers here.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- `do_reserve_and_handle`'s copy in `pcs`. -/
def reserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handle\
NtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- The jumps from the borrow to the growth, each with its target. -/
def jtG : List (Nat × Nat) := [(1595, 27), (35, 87), (44, 81), (51, 1602), (1610, 52)]

/-- The state after `register`. -/
def sA : SState := initRo [] [520, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The state at the borrow: the frame's word at 152 is the cell's address. -/
def sB : SState := initRo [] [520, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.load 0 152 8, 1, 0)]

sym_walk wA := run ProverX64V3Clmul.Ntt.RunClosure0.code jtG [27, 1596] 1593 sA

sym_walk wB := run ProverX64V3Clmul.Ntt.RunClosure0.code jtG [52, 81, 87] 27 sB

/-- The word `-1`. -/
def ones : Nat := 18446744073709551615

/-- The lines' length and capacity. -/
def lenS : Sym := .load 1 24 8
def capS : Sym := .load 1 8 8

/-- `8 * len`, the words that the lines hold. -/
def len8S : Sym := .bin .mul .W64 lenS (.lit 8)

/-- R13 is a multiple of 8. -/
def remS : SBool := .cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.reg .r13)) (.lit 7)) (.lit 1)

/-- The lines that R13 words need: `R13 >> 3`, and one more if R13 is no multiple of 8. -/
def linesS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.reg .r13) (.lit 3)) (.lit ones)) (.ite remS (.lit 1) (.lit 0))

/-- The lines to add, and the lines that the capacity has free. -/
def addS : Sym := .bin .sub .W64 linesS lenS
def freeS : Sym := .bin .sub .W64 capS lenS

/-- The leaf at 87: the lines are enough. -/
def cFull : SBool := .not (.cmp .ult .W64 len8S (.reg .r13))

/-- The leaf at 81: the lines' number is not above the length. -/
def cNone : SBool := .or (.cmp .ult .W64 linesS lenS) (.cmp .eq .W64 linesS lenS)

/-- The call: the lines to add are more than the capacity has free. -/
def cRoom : SBool := .and (.not (.cmp .ult .W64 addS freeS)) (.not (.cmp .eq .W64 addS freeS))

/-- **The writes of a leaf of `wB`**: in the frame the pass at 32, the table at 168, and a call's return address at 0;
in the cell the borrow flag. -/
def grewOk (S : SState) : Bool :=
  ProverX64V3Clmul.Trace.writesIn [0, 1] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8), (32, 40), (168, 176)] S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(0, 8)] S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 32 8 (.reg .r15) S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 168 8 (.reg .r12) S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.lit ones) S.mem

end

public section

/-- At the borrow, from `register`: the registers as they were, the cell's state byte `0`. -/
theorem wA_borrow : wA.S0.reg .rsp = some (.ptr 0 8) ∧ wA.S0.reg .rbx = some (.ptr 1 0) ∧
    wA.S0.reg .r15 = some (.reg .r15) ∧ wA.S0.reg .r12 = some (.reg .r12) ∧ wA.S0.reg .r13 = some (.reg .r13) ∧
    ProverX64V3Clmul.Trace.writesIn [1] wA.S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(32, 33)] wA.S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 32 1 (.lit 0) wA.S0.mem = true := by
  decide +kernel

/-- At 87: the lines are enough. -/
theorem wB_full : wB.S0.reg .rsp = some (.ptr 0 8) ∧ wB.S0.reg .rbx = some len8S ∧
    wB.S0.reg .rsi = some (.reg .r13) ∧ wB.S0.reg .r15 = some (.reg .r15) ∧ wB.S0.reg .r12 = some (.reg .r12) ∧
    grewOk wB.S0 = true := by
  decide +kernel

/-- At the call of `do_reserve_and_handle`. -/
theorem wB_call : wB.S2.reg .rsp = some (.ptr 0 0) ∧
    wB.S2.reg .rdi = some (.bin .add .W64 (.load 0 152 8) (.lit 8)) ∧ wB.S2.reg .rsi = some lenS ∧
    wB.S2.reg .rdx = some addS ∧ wB.S2.reg .rcx = some (.lit 64) ∧ wB.S2.reg .r8 = some (.lit 64) ∧
    wB.S2.reg .rbx = some linesS ∧ wB.S2.reg .r13 = some (.reg .r13) ∧ wB.S2.reg .r14 = some lenS ∧
    wB.S2.reg .r15 = some addS ∧ grewOk wB.S2 = true := by
  decide +kernel

/-- At 52: the capacity is enough. -/
theorem wB_room : wB.S3.reg .rsp = some (.ptr 0 8) ∧ wB.S3.reg .rcx = some (.load 0 152 8) ∧
    wB.S3.reg .r12 = some lenS ∧ wB.S3.reg .rbx = some linesS ∧ wB.S3.reg .r13 = some (.reg .r13) ∧
    wB.S3.reg .r14 = some lenS ∧ wB.S3.reg .r15 = some addS ∧ grewOk wB.S3 = true := by
  decide +kernel

/-! ## The values and the conditions, as numbers -/

/-- `low 32 bits & 7`. -/
theorem and7_apply (x : BitVec 64) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 7)).toNat = x.toNat % 8 := by
  have a7 : ∀ a : Nat, a &&& 7 = a % 8 := fun a => Nat.and_two_pow_sub_one_eq_mod a 3
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, a7]
  omega

section
variable [Kraken.Labels] {env : Env} {n len cap : Nat}

theorem len8S_eval (hl : env.load 1 24 8 = BitVec.ofNat 64 len) : len8S.eval env = BitVec.ofNat 64 (8 * len) := by
  simp only [len8S, lenS, Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- 87: the lines hold `n` words, or not. -/
theorem cFull_iff (h13 : env.regs .r13 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hlen : 8 * len < 2 ^ 64) :
    cFull.eval env = decide (n ≤ 8 * len) := by
  show (!((low .W64 (len8S.eval env)).ult (low .W64 (env.regs .r13)))) = _
  rw [low_W64, low_W64, len8S_eval hl, h13]
  show (!decide ((BitVec.ofNat 64 (8 * len)).toNat < (BitVec.ofNat 64 n).toNat)) = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hn, ← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

end

end

end ProverX64V3Clmul.Ntt.GatheredRun
