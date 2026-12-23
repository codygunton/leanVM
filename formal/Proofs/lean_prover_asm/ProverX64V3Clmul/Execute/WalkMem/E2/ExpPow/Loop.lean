module

public import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.States
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Field.Inv.Asm
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# `walk::<Mem>`'s inlined `g_pow` (x86-64): the loop

A copy of the loop (`PowCode`: its bit's test `iM`, its square block `iS`, its end `iE`, the base
and result registers, the registers it keeps) and its two walks from `powS` (`PowWalks`): from
`iM` the result unchanged (the exponent's low bit clear, `bitC`) or multiplied by the base
(`Field.Inv.mulT`), both to `iS`; from `iS` the base squared (`Field.Inv.sqT`), the exponent halved
(`loS`, `hiS`), to `iE` when it is `0` (`doneC`), else back to `iM`. `pow_run`: from `iM` with the
exponent `e ≠ 0` in RAX (RCX `0`), the machine reaches `iE` with the result `powAcc r b e`
(`Pool.GPowers.powAcc`, `r · b ^ e` in `K`), memory, RSP and the kept registers unchanged.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.FieldE
open ProverX64V3Clmul.Execute.WalkMem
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

/-- **The loop's walks**, each run and checked. -/
structure PowWalks (P : PowCode) : Prop where
  mul : ∃ S0 S1 : SState, run ExecuteMem.code jt [P.iS] P.iM powS =
      some [⟨[(bitC, true)], S0, .at P.iS⟩, ⟨[(bitC, false)], S1, .at P.iS⟩] ∧
    S0.mem = [] ∧ S1.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧ S1.reg .rsp = some (.ptr 0 8) ∧
    keeps (P.r :: P.b :: .rax :: .rcx :: P.ks) S0 = true ∧
    keeps (P.b :: .rax :: .rcx :: P.ks) S1 = true ∧ S1.reg P.r = some (mulT (.reg P.r) (.reg P.b))
  sq : ∃ S : SState, run ExecuteMem.code jt [P.iM, P.iE] P.iS powS =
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

end

/-- A register a leaf keeps (`keeps`). -/
theorem reg_of_keeps [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {l : List Reg64} (hk : keeps l S = true) {x : Reg64} (hx : x ∈ l) :
    reg m' x = env.regs x := by
  have := List.all_eq_true.mp hk x hx
  rw [beq_iff_eq] at this
  exact hm.regs x _ this

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- The loop's environment at `m`: the fixed regions, the lookup (region `5`). -/
abbrev powEnv (c : Ctx) (m : MachineData) : Env :=
  c.env m [(addrOf lcpi1Label, 16)] [5] 0

/-- **The loop's walks start in `powS`**: at any machine in `On` with the iteration's locals. -/
theorem pow_match {m : MachineData} (hon : On c s L m) {pc steps fp : Nat}
    (hit : IterLocals c pc steps fp m.dmem) :
    (powEnv c m).WFRo ∧ Match (powEnv c m) powS m := by
  have hb5 : (powEnv c m).regions[5]? = some (addrOf lcpi1Label, 16) := rfl
  have hb0 : (powEnv c m).base 0 = c.R - 8#64 :=
    Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  obtain ⟨hlk, hal, -⟩ := hon.held.wconsts
  refine ⟨hon.env_wf_ro (fun e he ↦ by
      rw [List.mem_singleton] at he; subst he
      exact hon.roData_ok (by simp [roData, keccakRoLabels]))
    (fun j hj ↦ by simp at hj; subst hj; simp), ?_⟩
  refine hon.handler_match (regs := []) (al := []) (labs := [(lcpi1Label, 5)])
    (ws := c27Words ++ [⟨5, 0, 8, .lit Field.Inv.spillLo⟩, ⟨5, 8, 8, .lit Field.Inv.spillHi⟩])
    (bd := [alignFact 5 16]) (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun w hw ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
  · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5
  · simp only [List.mem_singleton] at hq; subst hq
    show (BinOp.apply .and .W64 ((powEnv c m).base 5 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [Env.base_eq hb5, z0, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rcases List.mem_append.mp hw with hw | hw
    · exact c27_words hit hb0 w hw
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [Env.base_eq hb5]
      · show m.dmem.get? (addrOf lcpi1Label + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
        rw [hlk (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
      · show m.dmem.get? (addrOf lcpi1Label + BitVec.ofNat 64 (8 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
        rw [hlk (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl

/-- **The loop runs to its end**: from `iM` with the exponent `e ≠ 0` (RAX, RCX `0`), at `iE`
with the result `powAcc r b e`, memory, RSP, the direction flag and the kept registers as at the
start. -/
theorem pow_run (hpl : Placed ExecuteMem.code k) {P : PowCode} (hw : PowWalks P)
    {pc steps fp : Nat} :
    ∀ (e : Nat) (st : MachineState), On c s L st.data →
      IterLocals c pc steps fp st.data.dmem → st.pc = Host.addrOf (k + P.iM) → e ≠ 0 →
      e < 2 ^ 64 → reg st.data .rax = BitVec.ofNat 64 e → reg st.data .rcx = 0#64 →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + P.iE) ∧
        st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf st.data ∧
        st'.data.df = st.data.df ∧
        reg st'.data P.r = powAcc (reg st.data P.r) (reg st.data P.b) e ∧
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st := by
  obtain ⟨⟨S0, S1, hwM, hm0, hm1, hr0, hr1, hk0, hk1, hmul⟩,
    ⟨S, hwS, hmS, hrS, hkS, hsq, hlo, hhi⟩⟩ := hw
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro st hon hit hpc he0 hlt hrax hrcx
  obtain ⟨hwf, hm⟩ := pow_match hon hit
  have hbit := bitC_eval (env := powEnv c st.data) hrax
  -- The square block, from the bit's test's leaf at `st1` with the result `r'`.
  have sq : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + P.iS) →
      st1.data.dmem = st.data.dmem → rspOf st1.data = rspOf st.data → st1.data.df = st.data.df →
      On c s L st1.data → reg st1.data .rax = BitVec.ofNat 64 e → reg st1.data .rcx = 0#64 →
      reg st1.data P.b = reg st.data P.b → (∀ x ∈ P.ks, reg st1.data x = reg st.data x) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + P.iE) ∧
        st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf st.data ∧
        st'.data.df = st.data.df ∧
        reg st'.data P.r = powAcc (reg st1.data P.r) (square64 (reg st.data P.b)) (e / 2) ∧
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st1 := by
    intro st1 hpc1 hd1 hr1 hdf1 hon1 hrax1 hrcx1 hb1 hks1
    have hit1 : IterLocals c pc steps fp st1.data.dmem := hd1 ▸ hit
    obtain ⟨hwf1, hm1'⟩ := pow_match hon1 hit1
    have hdone := doneC_eval (env := powEnv c st1.data) hrax1 hlt hrcx1
    obtain ⟨hlo', hhi'⟩ := half_eval (env := powEnv c st1.data) hrax1 hlt hrcx1
    refine walk_then hpl hwS hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm1'
      ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨hd2, hr2, hdf2, hon2⟩ := hon1.leaf_quiet hwf1 hm2 hmS hrS
      have hr2r : reg st2.data P.r = reg st1.data P.r := reg_of_keeps hm2 hkS List.mem_cons_self
      have hks2 : ∀ x ∈ P.ks, reg st2.data x = reg st.data x := fun x hx ↦
        (reg_of_keeps hm2 hkS (List.mem_cons_of_mem _ hx)).trans (hks1 x hx)
    · -- The halved exponent is `0`: the end.
      have h' : doneC.eval (powEnv c st1.data) = true := hc2
      rw [hdone] at h'
      have h2 : e / 2 = 0 := of_decide_eq_true h'
      refine .done _ ⟨hpc2, hd2.trans hd1, hr2.trans hr1, hdf2.trans hdf1, ?_, hks2⟩
      rw [hr2r, h2, powAcc_zero]
    · -- Back to the bit's test with `e / 2`.
      have h' : doneC.eval (powEnv c st1.data) = false := hc2
      rw [hdone] at h'
      have h2 : e / 2 ≠ 0 := of_decide_eq_false h'
      have hb2 : reg st2.data P.b = square64 (reg st.data P.b) := by
        rw [show reg st2.data P.b = _ from hm2.regs P.b _ hsq, eval_sqT, sqP_eq]
        show square64 (reg st1.data P.b) = _
        rw [hb1]
      refine (ih (e / 2) (by omega) st2 hon2 (hd2.trans hd1 ▸ hit) hpc2 h2 (by omega)
        ((hm2.regs .rax _ hlo).trans hlo') ((hm2.regs .rcx _ hhi).trans hhi')).mono
        fun st3 ⟨hpc3, hd3, hr3, hdf3, hres3, hks3⟩ ↦
          ⟨hpc3, hd3.trans (hd2.trans hd1), hr3.trans (hr2.trans hr1), hdf3.trans (hdf2.trans hdf1),
            ?_, fun x hx ↦ (hks3 x hx).trans (hks2 x hx)⟩
      rw [hres3, hr2r, hb2]
  have hpos := powAcc_pos (reg st.data P.r) (reg st.data P.b) he0
  refine walk_then hpl hwM hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The bit is clear: the result unchanged.
    have h' : bitC.eval (powEnv c st.data) = true := hc1
    rw [hbit] at h'
    have hev : e % 2 = 0 := of_decide_eq_true h'
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1' hm0 hr0
    have kr : ∀ x ∈ P.r :: P.b :: Reg64.rax :: Reg64.rcx :: P.ks, reg st1.data x = reg st.data x :=
      fun x hx ↦ reg_of_keeps hm1' hk0 hx
    refine (sq st1 hpc1 hd1 hr1 hdf1 hon1 ((kr .rax (by simp)).trans hrax)
      ((kr .rcx (by simp)).trans hrcx) (kr P.b (by simp))
      (fun x hx ↦ kr x (by simp [hx]))).mono fun st' ⟨h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [h5, kr P.r List.mem_cons_self, hpos]
    simp only [show ¬ e % 2 = 1 by omega, ↓reduceIte]
  · -- The bit is set: the result times the base.
    have h' : bitC.eval (powEnv c st.data) = false := hc1
    rw [hbit] at h'
    have hod : e % 2 = 1 := by have := of_decide_eq_false h'; omega
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1' hm1 hr1
    have kb : ∀ x ∈ P.b :: Reg64.rax :: Reg64.rcx :: P.ks, reg st1.data x = reg st.data x :=
      fun x hx ↦ reg_of_keeps hm1' hk1 hx
    refine (sq st1 hpc1 hd1 hr1 hdf1 hon1 ((kb .rax (by simp)).trans hrax)
      ((kb .rcx (by simp)).trans hrcx) (kb P.b List.mem_cons_self)
      (fun x hx ↦ kb x (by simp [hx]))).mono fun st' ⟨h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [h5, show reg st1.data P.r = _ from hm1'.regs P.r _ hmul, eval_mulT, hpos]
    simp only [hod, ↓reduceIte]
    rfl

#guard_axioms pow_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow
