module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import Elf.X64.Sym.Div
import Elf.X64.Sym.Cfg.Div
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Heavy

/-!
# Divisions in `table_sumcheck::prove`

- `div_to`: one `div`, of 64 or of 32 bits; `both32`: the code's choice between them.
- `ceil_eval`, `max_eval`: the count of the tasks, which the code computes from a quotient and a remainder, more than once.
- `natE`, `shlE`, `subE`: words of numbers. `topo_seen`: the table of the machine's threads.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false


public section

section
variable [Host]

/-- **A `div` by the register `r0`**, the high half of the dividend zero: the quotient in RAX, the remainder in RDX, and the rest as it was. -/
theorem div_to {m : MachineData} {w : Width} (hw : w = .W32 ∨ w = .W64) {r0 : Reg64} {k a b : Nat} (hk : [divDir w r0].IsInfixAt Host.prog k) (h0 : reg m .rdx = BitVec.ofNat 64 0)
    (ha : low w (reg m .rax) = low w (BitVec.ofNat 64 a)) (hr : reg m r0 = BitVec.ofNat 64 b) (hA : a < 2 ^ w.bits) (hB : b < 2 ^ w.bits) (hp : 0 < b) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ reg st.data .rax = BitVec.ofNat 64 (a / b) ∧ reg st.data .rdx = BitVec.ofNat 64 (a % b) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      ∀ r, r ≠ .rax → r ≠ .rdx → reg st.data r = reg m r) ⟨m, Host.addrOf k⟩ := by
  refine (Host.eventually_of_interpE (env := ({ i := 0, rs := [], regs := [], words := [] } : Cut2).envAt 0 (fun _ ↦ 0) m) hk ?_).step1
  have hr' : m.regs.get64 r0 = BitVec.ofNat 64 b := hr
  have h0' : low w (m.regs.get64 .rdx) = 0 := by rw [show m.regs.get64 .rdx = BitVec.ofNat 64 0 from h0]; rcases hw with rfl | rfl <;> rfl
  have ha' : low w (m.regs.get64 .rax) = low w (BitVec.ofNat 64 a) := ha
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags), q = BitVec.ofNat 64 (a / b) → rm = BitVec.ofNat 64 (a % b) → ∀ m' : MachineData, m' = { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } →
      reg m' .rax = BitVec.ofNat 64 (a / b) ∧ reg m' .rdx = BitVec.ofNat 64 (a % b) ∧ m'.dmem = m.dmem ∧ m'.df = m.df ∧ ∀ r, r ≠ .rax → r ≠ .rdx → reg m' r = reg m r := by
    rintro q rm st rfl rfl m' rfl
    refine ⟨?_, show ((m.regs.set64 .rax _).set64 .rdx _).get64 .rdx = _ from get64_set64_self _ _ _, rfl, rfl, fun r h1 h2 ↦ ?_⟩
    · exact (show ((m.regs.set64 .rax _).set64 .rdx _).get64 .rax = _ from get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
    · exact (get64_set64_ne _ _ (Ne.symm h2)).trans (get64_set64_ne _ _ (Ne.symm h1))
  have la : (low w (BitVec.ofNat 64 a)).toNat = a := by rcases hw with rfl | rfl <;> simp [low, Width.bits] at hA ⊢ <;> omega
  have lb : (low w (BitVec.ofNat 64 b)).toNat = b := by rcases hw with rfl | rfl <;> simp [low, Width.bits] at hB ⊢ <;> omega
  have ha64 : a < 18446744073709551616 := Nat.lt_of_lt_of_le hA (by rcases hw with rfl | rfl <;> decide)
  have hb64 : b < 18446744073709551616 := Nat.lt_of_lt_of_le hB (by rcases hw with rfl | rfl <;> decide)
  have hn : a / b < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA
  have hmod : a % b < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hA
  have hne : low w (BitVec.ofNat 64 b) ≠ 0 := fun h ↦ by have := congrArg BitVec.toNat h; rw [lb] at this; simp at this; omega
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Kraken.X64.Operation.interp, RegOrMem.interp, Kraken.Effects.AllAcc, get_low, h0', ha', hr']
  all_goals
    rw [ite_eq_right (by simp only [la, lb]; simp; exact ⟨hne, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_ _ rfl⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [Width.bits, la, lb] at hn hA hmod ⊢
    simp only [Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hmod]

omit [Host] in
/-- `b` blocks by `n` for a chunk, rounded up, both times the width `w`, as the code computes it from a quotient and a remainder. -/
theorem ceil_eval {b n w : Nat} (hn : 0 < n) (hb : b < 2 ^ 58) (hw : 0 < w) (hm : b % n * w < 2 ^ 64) :
    BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (b * w / (n * w))) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 (b * w % (n * w))) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 ((b + n - 1) / n) := by
  have h1 : b * w / (n * w) = b / n := Nat.mul_div_mul_right b n hw
  have h2 : b * w % (n * w) = b % n * w := Nat.mul_mod_mul_right w b n
  have h3 := Nat.div_add_mod b n
  have h4 := Nat.mod_lt b hn
  have h5 : b % n * w < 1 ↔ b % n = 0 := ⟨fun h ↦ (Nat.eq_zero_or_pos (b % n)).resolve_right fun h0 ↦ by have := Nat.mul_pos h0 hw; omega, fun h ↦ by rw [h, Nat.zero_mul]; exact Nat.one_pos⟩
  have h6 : b / n ≤ b := Nat.div_le_self _ _
  have h7 : (b + n - 1) / n = if b % n = 0 then b / n else b / n + 1 := by
    have hc : b / n * n = n * (b / n) := Nat.mul_comm _ _
    split
    · refine Nat.div_eq_of_lt_le (by omega) ?_
      rw [Nat.succ_mul]
      omega
    · refine Nat.div_eq_of_lt_le (by rw [Nat.succ_mul]; omega) ?_
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
  have e : BitVec.ofNat 64 (b / n) - BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (b / n + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have h8 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (b % n * w)) (BitVec.ofNat 64 1) = decide (b % n = 0) := by
    rw [ult64, ofNat_word hm, ofNat_word (by decide)]
    exact decide_eq_decide.mpr h5
  rw [h1, h2, h8, sub64, sub64, e, h7]
  by_cases h : b % n = 0
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    exact BitVec.sub_zero _

omit [Host] in
private theorem or64 (x y : BitVec 64) : BinOp.or.apply .W64 x y = x ||| y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x ||| BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

omit [Host] in
/-- The code's test whether two words have 32 bits. -/
theorem both32 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = decide (a < 2 ^ 32 ∧ b < 2 ^ 32) := by
  rw [eq64, or64, shr64 _ (by decide)]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, ofNat_word ha, ofNat_word hb, Nat.shiftRight_eq_div_pow] at this
    have h1 : a ≤ a ||| b := Nat.left_le_or
    have h2 : b ≤ a ||| b := Nat.right_le_or
    simp at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, ofNat_word ha, ofNat_word hb, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.or_lt_two_pow h1 h2)]
    rfl

omit [Host] in
theorem trunc32 {n : Nat} (hn : n < 2 ^ 32) : UnOp.trunc.apply .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := ProverAsm.Commit.X64.Absorb.trunc32_apply hn


omit [Host] in
/-- A word of products and sums. -/
theorem natE (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) ∧ BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := ⟨(BitVec.ofNat_mul ..).symm, (BitVec.ofNat_add ..).symm⟩

omit [Host] in
theorem shlE (a : Nat) {n : Nat} (hn : n < 64) : BinOp.shl.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (a * 2 ^ n) := by
  rw [shl64 _ hn]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

omit [Host] in
theorem subE {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 := (natE (a - b) b).2
  rw [Nat.sub_add_cancel h] at h1
  rw [← h1, BitVec.add_sub_cancel]

/-- The greater of the register's word and `x`, as the code computes it. -/
@[expose] def maxE (x : Sym) (y : Nat) : Sym := .ite (.and (.not (.cmp .ult .W64 (.var y) x)) (.not (.cmp .eq .W64 (.var y) x))) (.var y) x

omit [Host] in
theorem max_eval [Kraken.Labels] {env : Env} {x : Sym} {y : Nat} {n : BitVec 64} (h1 : env.vars y = n) (h2 : x.eval env = n) : (maxE x y).eval env = n := by
  simp only [maxE, Sym.eval, h1, h2, ite_self]

variable {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat}

/-- The table of the machine's threads, set up. -/
theorem topo_seen (H : HomeC c) {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC c (depth c.m0) σ' lines own m) :
    Seen c.S c.m0 m.dmem (addrOf topologyLabel, 20) ∧ ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0#64 := by
  obtain ⟨perf, eff, t0, t8, t16, -⟩ := hk.ready.1.1
  refine ⟨⟨Nat.succ_pos 19, H.wraps.1, fun j hj ↦ ?_, fun q hq ↦ (H.poolByte (.inl (.inr (.inl hq)))).1⟩, .of (v := 0#64) t16 rfl⟩
  simp only at hj
  rcases Nat.lt_or_ge j 8 with h1 | h1
  · exact t0.1 j h1
  rcases Nat.lt_or_ge j 16 with h2 | h2
  · have := t8.1 (j - 8) (by omega)
    rwa [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  · have := t16.1 (j - 16) (by omega)
    rwa [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega] at this



end

end

#guard_axioms div_to
#guard_axioms ceil_eval

end ProverAsm.Bus.X64.Table.Prove
