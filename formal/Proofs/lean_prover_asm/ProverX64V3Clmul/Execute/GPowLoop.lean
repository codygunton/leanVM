module

public import Elf.X64.Sym.Walk
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# The inlined `g_pow` loop (x86-64): square and multiply, in any walk

`primitives::field::g_pow` inlined, as `walk::<Mem>`'s and `walk::<Segment>`'s `Log2Ceil`,
`DigitDecomposeExp` and `WindowsExp` handlers run it: the exponent a `u128` in RAX (low word) and
RCX (high word, `0`), the base in one register from `2`, the result in another from `1`. A copy of
the loop (`PowCode`: its bit's test `iM`, its square block `iS`, its end `iE`, the base and result
registers, the registers it keeps) and its two walks from a start state `S0` (`PowWalks`): from
`iM` the result unchanged (the exponent's low bit clear, `bitC`) or multiplied by the base
(`Field.Inv.mulT`), both to `iS`; from `iS` the base squared (`Field.Inv.sqT`), the exponent halved
(`loS`, `hiS`), to `iE` when it is `0` (`doneC`), else back to `iM`.

`pow_run` is generic in the walk's code, its environment `E m` at a machine `m` and an invariant
`I` the loop keeps: `I m` gives `S0`'s match, and a leaf that wrote nothing keeps memory, RSP, the
direction flag and `I`. From `iM` with the exponent `e ≠ 0` in RAX (RCX `0`), the machine reaches
`iE` with the result `powAcc r b e` (`Pool.GPowers.powAcc`, `r · b ^ e` in `K`), memory, RSP and
the kept registers unchanged.
-/

namespace ProverX64V3Clmul.Execute.GPowLoop

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.FieldE
open ProverX64V3Clmul.Field.Inv (mulT sqT eval_mulT eval_sqT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_zero powAcc_pos shrd_zero bit0_apply half_apply
  kOf_powAcc)
open LeanVM.Parameters (g ofK)

@[expose] public section

/-- **A copy of the loop**: the bit's test `iM` (`testb $1, %al`), the square block `iS`, the end
`iE`; the base `b` and the result `r`; the registers `ks` it keeps. -/
structure PowCode where
  iM : Nat
  iS : Nat
  iE : Nat
  b : Reg64
  r : Reg64
  ks : List Reg64

/-- The exponent's low bit is clear. -/
def bitC : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)

/-- The halved exponent's low word, `shrd $1, %rcx, %rax`. -/
def loS : Sym := .tern .shrd .W64 (.reg .rax) (.reg .rcx) (.lit 1)

/-- The halved exponent's high word, `shr %rcx`. -/
def hiS : Sym := .bin .shr .W64 (.reg .rcx) (.lit 1)

/-- The halved exponent is `0`. -/
def doneC : SBool := .cmp .eq .W64 (.bin .or .W64 loS hiS) (.lit 0)

/-- The registers `l` as at the walk's start. -/
def keeps (l : List Reg64) (S : SState) : Bool := l.all fun x ↦ S.reg x == some (.reg x)

/-- **The loop's walks** in `code` from the state `S0`, each run and checked. -/
structure PowWalks (code : List Directive) (jt : List (Nat × Nat)) (S0 : SState) (P : PowCode) :
    Prop where
  mul : ∃ S0' S1 : SState, run code jt [P.iS] P.iM S0 =
      some [⟨[(bitC, true)], S0', .at P.iS⟩, ⟨[(bitC, false)], S1, .at P.iS⟩] ∧
    S0'.mem = [] ∧ S1.mem = [] ∧ S0'.reg .rsp = some (.ptr 0 8) ∧ S1.reg .rsp = some (.ptr 0 8) ∧
    keeps (P.r :: P.b :: .rax :: .rcx :: P.ks) S0' = true ∧
    keeps (P.b :: .rax :: .rcx :: P.ks) S1 = true ∧ S1.reg P.r = some (mulT (.reg P.r) (.reg P.b))
  sq : ∃ S : SState, run code jt [P.iM, P.iE] P.iS S0 =
      some [⟨[(doneC, true)], S, .at P.iE⟩, ⟨[(doneC, false)], S, .at P.iM⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ keeps (P.r :: P.ks) S = true ∧
    S.reg P.b = some (sqT (.reg P.b)) ∧ S.reg .rax = some loS ∧ S.reg .rcx = some hiS

/-- **`g_pow`'s loop's result** is `g^e`'s lane. -/
theorem powAcc_lane (e : Nat) :
    BitVec.ofNat 64 (ofK (g ^ e)).c0.lane.toNat = powAcc 1#64 2#64 e := by
  have hk : kOf (powAcc 1#64 2#64 e) = g ^ e := by
    rw [kOf_powAcc]
    exact one_mul _
  show BitVec.ofNat 64 (g ^ e).lane.toNat = _
  rw [← hk]
  show BitVec.ofNat 64 (UInt64.ofBitVec _).toNat = _
  rw [UInt64.toNat_ofBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Kraken.Labels] {env : Env}

/-- **The low-bit test** of an exponent `e` (RAX). -/
theorem bitC_eval {e : Nat} (he : env.regs .rax = BitVec.ofNat 64 e) :
    bitC.eval env = decide (e % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [he]
  exact bit0_apply e

/-- **The halving** of an exponent `e < 2 ^ 64` (RAX, RCX `0`). -/
theorem half_eval {e : Nat} (he : env.regs .rax = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : env.regs .rcx = 0#64) :
    loS.eval env = BitVec.ofNat 64 (e / 2) ∧ hiS.eval env = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  refine ⟨?_, ?_⟩
  · show TernOp.apply .shrd .W64 (env.regs .rax) (env.regs .rcx) (BitVec.ofNat 64 1) = _
    rw [he, h0, shrd_zero, half_apply e hlt]
  · show BinOp.apply .shr .W64 (env.regs .rcx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, h0, hs, low_W64, ext_W64]
    rfl

/-- **The end test** after halving an exponent `e < 2 ^ 64` (RCX `0`). -/
theorem doneC_eval {e : Nat} (he : env.regs .rax = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : env.regs .rcx = 0#64) : doneC.eval env = decide (e / 2 = 0) := by
  obtain ⟨hl, hh⟩ := half_eval he hlt h0
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (loS.eval env) (hiS.eval env))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, hl, hh, low_W64, ext_W64, BitVec.or_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A register a leaf keeps (`keeps`). -/
theorem reg_of_keeps {S : SState} {m' : MachineData}
    (hm : Match env S m') {l : List Reg64} (hk : keeps l S = true) {x : Reg64} (hx : x ∈ l) :
    reg m' x = env.regs x := by
  have := List.all_eq_true.mp hk x hx
  rw [beq_iff_eq] at this
  exact hm.regs x _ this

end

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} {S0 : SState}
  {P : PowCode} {E : MachineData → Env} {I : MachineData → Prop}

/-- **The loop runs to its end**: the walks `hw` from `S0`, the environment `E m` of a machine `m`
its registers (`hE`), the invariant `I` giving `S0`'s match (`hI`) and kept by a leaf that wrote
nothing (`hQ`). From `iM` with the exponent `e ≠ 0` (RAX, RCX `0`), at `iE` with the result
`powAcc r b e`, memory, RSP, the direction flag and the kept registers as at the start. -/
theorem pow_run (hpl : Placed code k) (hw : PowWalks code jt S0 P)
    (hE : ∀ m x, (E m).regs x = reg m x)
    (hI : ∀ m, I m → (E m).WFRo ∧ Match (E m) S0 m)
    (hQ : ∀ m m' (S : SState), I m → Match (E m) S m' → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → m'.dmem = m.dmem ∧ rspOf m' = rspOf m ∧ m'.df = m.df ∧ I m') :
    ∀ (e : Nat) (st : MachineState), I st.data → st.pc = Host.addrOf (k + P.iM) → e ≠ 0 →
      e < 2 ^ 64 → reg st.data .rax = BitVec.ofNat 64 e → reg st.data .rcx = 0#64 →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + P.iE) ∧
        st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf st.data ∧
        st'.data.df = st.data.df ∧
        reg st'.data P.r = powAcc (reg st.data P.r) (reg st.data P.b) e ∧
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st := by
  obtain ⟨⟨S0', S1, hwM, hm0, hm1, hr0, hr1, hk0, hk1, hmul⟩,
    ⟨S, hwS, hmS, hrS, hkS, hsq, hlo, hhi⟩⟩ := hw
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro st hon hpc he0 hlt hrax hrcx
  obtain ⟨hwf, hm⟩ := hI _ hon
  have hbit := bitC_eval (env := E st.data) ((hE _ _).trans hrax)
  -- The square block, from the bit's test's leaf at `st1`.
  have sq : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + P.iS) →
      st1.data.dmem = st.data.dmem → rspOf st1.data = rspOf st.data → st1.data.df = st.data.df →
      I st1.data → reg st1.data .rax = BitVec.ofNat 64 e → reg st1.data .rcx = 0#64 →
      reg st1.data P.b = reg st.data P.b → (∀ x ∈ P.ks, reg st1.data x = reg st.data x) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + P.iE) ∧
        st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf st.data ∧
        st'.data.df = st.data.df ∧
        reg st'.data P.r = powAcc (reg st1.data P.r) (square64 (reg st.data P.b)) (e / 2) ∧
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st1 := by
    intro st1 hpc1 hd1 hr1 hdf1 hon1 hrax1 hrcx1 hb1 hks1
    obtain ⟨hwf1, hm1'⟩ := hI _ hon1
    have hrax1' := (hE st1.data .rax).trans hrax1
    have hrcx1' := (hE st1.data .rcx).trans hrcx1
    have hdone := doneC_eval (env := E st1.data) hrax1' hlt hrcx1'
    obtain ⟨hlo', hhi'⟩ := half_eval (env := E st1.data) hrax1' hlt hrcx1'
    refine walk_then hpl hwS hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm1'
      ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨hd2, hr2, hdf2, hon2⟩ := hQ _ _ _ hon1 hm2 hmS hrS
      have hr2r : reg st2.data P.r = reg st1.data P.r :=
        (reg_of_keeps hm2 hkS List.mem_cons_self).trans (hE _ _)
      have hks2 : ∀ x ∈ P.ks, reg st2.data x = reg st.data x := fun x hx ↦
        ((reg_of_keeps hm2 hkS (List.mem_cons_of_mem _ hx)).trans (hE _ _)).trans (hks1 x hx)
    · -- The halved exponent is `0`: the end.
      have h' : doneC.eval (E st1.data) = true := hc2
      rw [hdone] at h'
      have h2 : e / 2 = 0 := of_decide_eq_true h'
      refine .done _ ⟨hpc2, hd2.trans hd1, hr2.trans hr1, hdf2.trans hdf1, ?_, hks2⟩
      rw [hr2r, h2, powAcc_zero]
    · -- Back to the bit's test with `e / 2`.
      have h' : doneC.eval (E st1.data) = false := hc2
      rw [hdone] at h'
      have h2 : e / 2 ≠ 0 := of_decide_eq_false h'
      have hb2 : reg st2.data P.b = square64 (reg st.data P.b) := by
        rw [show reg st2.data P.b = _ from hm2.regs P.b _ hsq, eval_sqT, sqP_eq]
        show square64 ((E st1.data).regs P.b) = _
        rw [hE, hb1]
      refine (ih (e / 2) (by omega) st2 hon2 hpc2 h2 (by omega)
        ((hm2.regs .rax _ hlo).trans hlo') ((hm2.regs .rcx _ hhi).trans hhi')).mono
        fun st3 ⟨hpc3, hd3, hr3, hdf3, hres3, hks3⟩ ↦
          ⟨hpc3, hd3.trans (hd2.trans hd1), hr3.trans (hr2.trans hr1), hdf3.trans (hdf2.trans hdf1),
            ?_, fun x hx ↦ (hks3 x hx).trans (hks2 x hx)⟩
      rw [hres3, hr2r, hb2]
  have hpos := powAcc_pos (reg st.data P.r) (reg st.data P.b) he0
  refine walk_then hpl hwM hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The bit is clear: the result unchanged.
    have h' : bitC.eval (E st.data) = true := hc1
    rw [hbit] at h'
    have hev : e % 2 = 0 := of_decide_eq_true h'
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hQ _ _ _ hon hm1' hm0 hr0
    have kr : ∀ x ∈ P.r :: P.b :: Reg64.rax :: Reg64.rcx :: P.ks, reg st1.data x = reg st.data x :=
      fun x hx ↦ (reg_of_keeps hm1' hk0 hx).trans (hE _ _)
    refine (sq st1 hpc1 hd1 hr1 hdf1 hon1 ((kr .rax (by simp)).trans hrax)
      ((kr .rcx (by simp)).trans hrcx) (kr P.b (by simp))
      (fun x hx ↦ kr x (by simp [hx]))).mono fun st' ⟨h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [h5, kr P.r List.mem_cons_self, hpos]
    simp only [show ¬ e % 2 = 1 by omega, ↓reduceIte]
  · -- The bit is set: the result times the base.
    have h' : bitC.eval (E st.data) = false := hc1
    rw [hbit] at h'
    have hod : e % 2 = 1 := by have := of_decide_eq_false h'; omega
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hQ _ _ _ hon hm1' hm1 hr1
    have kb : ∀ x ∈ P.b :: Reg64.rax :: Reg64.rcx :: P.ks, reg st1.data x = reg st.data x :=
      fun x hx ↦ (reg_of_keeps hm1' hk1 hx).trans (hE _ _)
    refine (sq st1 hpc1 hd1 hr1 hdf1 hon1 ((kb .rax (by simp)).trans hrax)
      ((kb .rcx (by simp)).trans hrcx) (kb P.b List.mem_cons_self)
      (fun x hx ↦ kb x (by simp [hx]))).mono fun st' ⟨h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [h5, show reg st1.data P.r = _ from hm1'.regs P.r _ hmul, eval_mulT]
    show powAcc (mul64 ((E st.data).regs P.r) ((E st.data).regs P.b)) _ _ = _
    rw [hE, hE, hpos]
    simp only [hod, ↓reduceIte]

end

end ProverX64V3Clmul.Execute.GPowLoop
