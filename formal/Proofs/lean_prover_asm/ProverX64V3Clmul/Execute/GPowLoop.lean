module

public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Acc
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# The inlined `g_pow` loop (x86-64): square and multiply, in any walk

`primitives::field::g_pow` inlined, as `walk::<Mem>`'s and `walk::<Segment>`'s `Log2Ceil`,
`DigitDecomposeExp` and `WindowsExp` handlers run it: the exponent a `u128` in two words (low,
high `0`), the base from `2`, the result from `1`. Each turn: the result times the base at a set
low bit, the base squared, the exponent halved, to the end when it is `0`.

The loop's one core, shared by its two forms:

- `bitT`, `loT`, `hiT`, `doneT`: the turn's terms over the exponent's words `x`, `y` (registers
  RAX, RCX in the register form, ghosts in a cut's), their values (`bitT_eval`, `half_evalT`,
  `doneT_eval`);
- `pow_ind`: the loop's induction over any head facts `H e r b` (the exponent `e`, the result
  `r`, the base `b`) and end facts `D v` (the result `v`): a turn from the head reaches the end
  with `e / 2 = 0` or the head with `e / 2`, so the head reaches the end with `powAcc r b e`
  (`Pool.GPowers.powAcc`, `r · b ^ e` in `K`); `powAcc_lane`: `g^e`'s lane is `powAcc 1 2 e`.

The register form (`walk::<Mem>`): a copy of the loop (`PowCode`: its bit's test `iM`, its square
block `iS`, its end `iE`, the base and result registers, the registers it keeps) and its two walks
from a start state `S0` (`PowWalks`): from `iM` the result unchanged (`bitC`) or multiplied by the
base (`Field.Inv.mulT`), both to `iS`; from `iS` the base squared (`Field.Inv.sqT`), the exponent
halved (`loS`, `hiS`), to `iE` when it is `0` (`doneC`), else back to `iM`. `pow_run` is
`pow_ind` generic in the walk's code, its environment `E m` at a machine `m` and an invariant `I`
the loop keeps: `I m` gives `S0`'s match, and a leaf that wrote nothing keeps memory, RSP, the
direction flag and `I`. The cut form (`walk::<Segment>`, the exponent in ghosts `24`, `25`) is
`SegWalk.PowKit.pow_run`, `pow_ind` over a head cut.
-/

namespace ProverX64V3Clmul.Execute.GPowLoop

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.FieldE
open ProverX64V3Clmul.Field.Inv (mulT sqT eval_mulT eval_sqT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_zero powAcc_pos shrd_zero bit0_apply half_apply
  kOf_powAcc)
open LeanVM.Parameters (g ofK)

@[expose] public section

/-! ## The core: the turn's terms -/

/-- The exponent's low bit is clear, its low word `x` (`testb $1`). -/
def bitT (x : Sym) : SBool := .cmp .eq .W8 (.bin .and .W8 x (.lit 1)) (.lit 0)

/-- The halved exponent's low word, `shrd $1, y, x`. -/
def loT (x y : Sym) : Sym := .tern .shrd .W64 x y (.lit 1)

/-- The halved exponent's high word, `shr y`. -/
def hiT (y : Sym) : Sym := .bin .shr .W64 y (.lit 1)

/-- The halved exponent is `0`. -/
def doneT (x y : Sym) : SBool := .cmp .eq .W64 (.bin .or .W64 (loT x y) (hiT y)) (.lit 0)

/-! ## The register form's terms and code -/

/-- **A copy of the loop**: the bit's test `iM` (`testb $1, %al`), the square block `iS`, the end
`iE`; the base `b` and the result `r`; the registers `ks` it keeps. -/
structure PowCode where
  iM : Nat
  iS : Nat
  iE : Nat
  b : Reg64
  r : Reg64
  ks : List Reg64

/-- The exponent's low bit is clear (RAX). -/
def bitC : SBool := bitT (.reg .rax)

/-- The halved exponent's low word, `shrd $1, %rcx, %rax`. -/
def loS : Sym := loT (.reg .rax) (.reg .rcx)

/-- The halved exponent's high word, `shr %rcx`. -/
def hiS : Sym := hiT (.reg .rcx)

/-- The halved exponent is `0`. -/
def doneC : SBool := doneT (.reg .rax) (.reg .rcx)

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

end

public section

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

/-! ## The core: the terms' values -/

section
variable [Kraken.Labels] {env : Env}

/-- **The low-bit test** of an exponent `e` (its low word `x`). -/
theorem bitT_eval {x : Sym} {e : Nat} (he : x.eval env = BitVec.ofNat 64 e) :
    (bitT x).eval env = decide (e % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (x.eval env) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [he]
  exact bit0_apply e

/-- **The halving** of an exponent `e < 2 ^ 64` (its low word `x`, its high word `y` zero). -/
theorem half_evalT {x y : Sym} {e : Nat} (he : x.eval env = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : y.eval env = 0#64) :
    (loT x y).eval env = BitVec.ofNat 64 (e / 2) ∧ (hiT y).eval env = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  refine ⟨?_, ?_⟩
  · show TernOp.apply .shrd .W64 (x.eval env) (y.eval env) (BitVec.ofNat 64 1) = _
    rw [he, h0, shrd_zero, half_apply e hlt]
  · show BinOp.apply .shr .W64 (y.eval env) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, h0, hs, low_W64, ext_W64]
    rfl

/-- **The end test** after halving an exponent `e < 2 ^ 64` (high word zero). -/
theorem doneT_eval {x y : Sym} {e : Nat} (he : x.eval env = BitVec.ofNat 64 e)
    (hlt : e < 2 ^ 64) (h0 : y.eval env = 0#64) : (doneT x y).eval env = decide (e / 2 = 0) := by
  obtain ⟨hl, hh⟩ := half_evalT he hlt h0
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((loT x y).eval env) ((hiT y).eval env))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, hl, hh, low_W64, ext_W64, BitVec.or_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The low-bit test** of an exponent `e` (RAX). -/
theorem bitC_eval {e : Nat} (he : env.regs .rax = BitVec.ofNat 64 e) :
    bitC.eval env = decide (e % 2 = 0) :=
  bitT_eval (x := .reg .rax) he

/-- **The halving** of an exponent `e < 2 ^ 64` (RAX, RCX `0`). -/
theorem half_eval {e : Nat} (he : env.regs .rax = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : env.regs .rcx = 0#64) :
    loS.eval env = BitVec.ofNat 64 (e / 2) ∧ hiS.eval env = 0#64 :=
  half_evalT (x := .reg .rax) (y := .reg .rcx) he hlt h0

/-- **The end test** after halving an exponent `e < 2 ^ 64` (RCX `0`). -/
theorem doneC_eval {e : Nat} (he : env.regs .rax = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : env.regs .rcx = 0#64) : doneC.eval env = decide (e / 2 = 0) :=
  doneT_eval (x := .reg .rax) (y := .reg .rcx) he hlt h0

/-- A register a leaf keeps (`keeps`). -/
theorem reg_of_keeps {S : SState} {m' : MachineData}
    (hm : Match env S m') {l : List Reg64} (hk : keeps l S = true) {x : Reg64} (hx : x ∈ l) :
    reg m' x = env.regs x := by
  have := List.all_eq_true.mp hk x hx
  rw [beq_iff_eq] at this
  exact hm.regs x _ this

end

/-! ## The core: the loop's induction -/

/-- The result after a turn of an exponent `e`: times the base at a set low bit. -/
@[expose] def turnR (e : Nat) (r b : BitVec 64) : BitVec 64 := if e % 2 = 1 then mul64 r b else r

variable [Host]

omit [Host] in
/-- **The loop's induction**, under any step relation: from the head facts `H e r b` (`e ≠ 0` below `2 ^ 64`), a turn
reaches `Z`, the end `D` with `e / 2 = 0`, or the head again with `e / 2`, the result
`turnR e r b`, the base squared; then the head reaches `Z` or the end with `powAcc r b e`. -/
theorem pow_ind {tr : MachineState → (MachineState → Prop) → Prop} {H : Nat → BitVec 64 → BitVec 64 → MachineState → Prop}
    {D : BitVec 64 → MachineState → Prop} {Z : MachineState → Prop}
    (turn : ∀ e r b st, e ≠ 0 → e < 2 ^ 64 → H e r b st →
      Eventually tr (fun st' ↦ Z st' ∨ (e / 2 = 0 ∧ D (turnR e r b) st') ∨
        (e / 2 ≠ 0 ∧ H (e / 2) (turnR e r b) (square64 b) st')) st) :
    ∀ e r b st, e ≠ 0 → e < 2 ^ 64 → H e r b st →
      Eventually tr (fun st' ↦ Z st' ∨ D (powAcc r b e) st') st := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro r b st he0 hlt hH
  have hp : powAcc r b e = powAcc (turnR e r b) (square64 b) (e / 2) := powAcc_pos r b he0
  rw [hp]
  refine (turn e r b st he0 hlt hH).bindR fun st' h ↦ ?_
  rcases h with h | ⟨h0, hD⟩ | ⟨h0, hH'⟩
  · exact .done _ (.inl h)
  · rw [h0, powAcc_zero]
    exact .done _ (.inr hD)
  · exact ih (e / 2) (by omega) _ _ st' h0 (by omega) hH'

/-! ## The register form -/

/-- What the register form's loop keeps from its start `st0`: memory, RSP, the direction flag, the
registers `ks`. -/
private abbrev KeptAt (ks : List Reg64) (st0 st : MachineState) : Prop :=
  st.data.dmem = st0.data.dmem ∧ rspOf st.data = rspOf st0.data ∧ st.data.df = st0.data.df ∧
    ∀ x ∈ ks, reg st.data x = reg st0.data x

variable {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} {S0 : SState}
  {P : PowCode} {E : MachineData → Env} {I : MachineData → Prop}

/-- **The loop runs to its end**, under any step relation that runs the walks from `S0` (`hW`): the walks `hw`, the environment `E m` of a machine `m`
its registers (`hE`), the invariant `I` kept by a leaf that wrote nothing (`hQ`). From `iM` with the exponent `e ≠ 0` (RAX, RCX `0`), at `iE` with the result
`powAcc r b e`, memory, RSP, the direction flag and the kept registers as at the start. -/
theorem pow_runR {tr : MachineState → (MachineState → Prop) → Prop} (hw : PowWalks code jt S0 P)
    (hW : ∀ {i : Nat} {cuts : List Nat} {lv : List Leaf} {R : MachineState → Prop} {st : MachineState}, run code jt cuts i S0 = some lv →
      AllOf (fun lf ↦ lf.stop.RetOk (E st.data) k) lv → st.pc = Host.addrOf (k + i) → I st.data →
      AllOf (fun lf ↦ ∀ st', lf.Holds (E st.data) k st' → Eventually tr R st') lv → Eventually tr R st)
    (hE : ∀ m x, (E m).regs x = reg m x)
    (hQ : ∀ m m' (S : SState), I m → Match (E m) S m' → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → m'.dmem = m.dmem ∧ rspOf m' = rspOf m ∧ m'.df = m.df ∧ I m') :
    ∀ (e : Nat) (st : MachineState), I st.data → st.pc = Host.addrOf (k + P.iM) → e ≠ 0 →
      e < 2 ^ 64 → reg st.data .rax = BitVec.ofNat 64 e → reg st.data .rcx = 0#64 →
      Eventually tr (fun st' ↦ st'.pc = Host.addrOf (k + P.iE) ∧
        st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf st.data ∧
        st'.data.df = st.data.df ∧
        reg st'.data P.r = powAcc (reg st.data P.r) (reg st.data P.b) e ∧
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st := by
  obtain ⟨⟨S0', S1, hwM, hm0, hm1, hr0, hr1, hk0, hk1, hmul⟩,
    ⟨S, hwS, hmS, hrS, hkS, hsq, hlo, hhi⟩⟩ := hw
  intro e st0 hon0 hpc0 he0 hlt0 hrax0 hrcx0
  refine (pow_ind (Z := fun _ ↦ False)
    (H := fun e r b st ↦ I st.data ∧ st.pc = Host.addrOf (k + P.iM) ∧
      reg st.data .rax = BitVec.ofNat 64 e ∧ reg st.data .rcx = 0#64 ∧ reg st.data P.r = r ∧
      reg st.data P.b = b ∧ KeptAt P.ks st0 st)
    (D := fun v st ↦ st.pc = Host.addrOf (k + P.iE) ∧ reg st.data P.r = v ∧ KeptAt P.ks st0 st)
    (fun e r b st he0 hlt ⟨hon, hpc, hrax, hrcx, hr, hb, hd, hrsp, hdf, hks⟩ ↦ ?_)
    e _ _ st0 he0 hlt0 ⟨hon0, hpc0, hrax0, hrcx0, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩).monoR
    fun st' h ↦ ?_
  · have hbit := bitC_eval (env := E st.data) ((hE _ _).trans hrax)
    -- The square block, from the bit's test's leaf at `st1` with the turn's result in `P.r`.
    have sq : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + P.iS) → I st1.data →
        KeptAt P.ks st0 st1 → reg st1.data .rax = BitVec.ofNat 64 e → reg st1.data .rcx = 0#64 →
        reg st1.data P.b = b → reg st1.data P.r = turnR e r b →
        Eventually tr (fun st' ↦ False ∨
          (e / 2 = 0 ∧ st'.pc = Host.addrOf (k + P.iE) ∧ reg st'.data P.r = turnR e r b ∧
            KeptAt P.ks st0 st') ∨
          (e / 2 ≠ 0 ∧ I st'.data ∧ st'.pc = Host.addrOf (k + P.iM) ∧
            reg st'.data .rax = BitVec.ofNat 64 (e / 2) ∧ reg st'.data .rcx = 0#64 ∧
            reg st'.data P.r = turnR e r b ∧ reg st'.data P.b = square64 b ∧
            KeptAt P.ks st0 st')) st1 := by
      intro st1 hpc1 hon1 ⟨hd1, hr1, hdf1, hks1⟩ hrax1 hrcx1 hb1 hres1
      have hrax1' := (hE st1.data .rax).trans hrax1
      have hrcx1' := (hE st1.data .rcx).trans hrcx1
      have hdone := doneC_eval (env := E st1.data) hrax1' hlt hrcx1'
      obtain ⟨hlo', hhi'⟩ := half_eval (env := E st1.data) hrax1' hlt hrcx1'
      refine hW hwS ⟨trivial, trivial, trivial⟩ hpc1 hon1
        ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, trivial⟩
      all_goals
        obtain ⟨hd2, hr2, hdf2, hon2⟩ := hQ _ _ _ hon1 hm2 hmS hrS
        have hr2r : reg st2.data P.r = turnR e r b :=
          ((reg_of_keeps hm2 hkS List.mem_cons_self).trans (hE _ _)).trans hres1
        have K2 : KeptAt P.ks st0 st2 := ⟨hd2.trans hd1, hr2.trans hr1, hdf2.trans hdf1,
          fun x hx ↦
          ((reg_of_keeps hm2 hkS (List.mem_cons_of_mem _ hx)).trans (hE _ _)).trans (hks1 x hx)⟩
      · -- The halved exponent is `0`: the end.
        have h' : doneC.eval (E st1.data) = true := hc2
        rw [hdone] at h'
        exact .done _ (.inr (.inl ⟨of_decide_eq_true h', hpc2, hr2r, K2⟩))
      · -- Back to the bit's test with `e / 2`.
        have h' : doneC.eval (E st1.data) = false := hc2
        rw [hdone] at h'
        have hb2 : reg st2.data P.b = square64 b := by
          rw [show reg st2.data P.b = _ from hm2.regs P.b _ hsq, eval_sqT, sqP_eq]
          show square64 ((E st1.data).regs P.b) = _
          rw [hE, hb1]
        exact .done _ (.inr (.inr ⟨of_decide_eq_false h', hon2, hpc2,
          (hm2.regs .rax _ hlo).trans hlo', (hm2.regs .rcx _ hhi).trans hhi', hr2r, hb2, K2⟩))
    refine hW hwM ⟨trivial, trivial, trivial⟩ hpc hon
      ⟨fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
    · -- The bit is clear: the result unchanged.
      have h' : bitC.eval (E st.data) = true := hc1
      rw [hbit] at h'
      have hev : e % 2 = 0 := of_decide_eq_true h'
      obtain ⟨hd1, hr1, hdf1, hon1⟩ := hQ _ _ _ hon hm1' hm0 hr0
      have kr : ∀ x ∈ P.r :: P.b :: Reg64.rax :: Reg64.rcx :: P.ks,
          reg st1.data x = reg st.data x :=
        fun x hx ↦ (reg_of_keeps hm1' hk0 hx).trans (hE _ _)
      refine sq st1 hpc1 hon1 ⟨hd1.trans hd, hr1.trans hrsp, hdf1.trans hdf,
        fun x hx ↦ (kr x (by simp [hx])).trans (hks x hx)⟩ ((kr .rax (by simp)).trans hrax)
        ((kr .rcx (by simp)).trans hrcx) ((kr P.b (by simp)).trans hb) ?_
      rw [kr P.r List.mem_cons_self, hr]
      simp only [turnR, show ¬ e % 2 = 1 by omega, ↓reduceIte]
    · -- The bit is set: the result times the base.
      have h' : bitC.eval (E st.data) = false := hc1
      rw [hbit] at h'
      have hod : e % 2 = 1 := by have := of_decide_eq_false h'; omega
      obtain ⟨hd1, hr1, hdf1, hon1⟩ := hQ _ _ _ hon hm1' hm1 hr1
      have kb : ∀ x ∈ P.b :: Reg64.rax :: Reg64.rcx :: P.ks, reg st1.data x = reg st.data x :=
        fun x hx ↦ (reg_of_keeps hm1' hk1 hx).trans (hE _ _)
      refine sq st1 hpc1 hon1 ⟨hd1.trans hd, hr1.trans hrsp, hdf1.trans hdf,
        fun x hx ↦ (kb x (by simp [hx])).trans (hks x hx)⟩ ((kb .rax (by simp)).trans hrax)
        ((kb .rcx (by simp)).trans hrcx) ((kb P.b List.mem_cons_self).trans hb) ?_
      rw [show reg st1.data P.r = _ from hm1'.regs P.r _ hmul, eval_mulT]
      show mul64 ((E st.data).regs P.r) ((E st.data).regs P.b) = _
      rw [hE, hE, hr, hb]
      simp only [turnR, hod, ↓reduceIte]
  · rcases h with h | ⟨hpc, hres, hd, hrsp, hdf, hks⟩
    · exact h.elim
    · exact ⟨hpc, hd, hrsp, hdf, hres, hks⟩

/-- **The loop runs to its end** in the program's own run, the invariant `I` giving `S0`'s match (`hI`). -/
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
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st :=
  pow_runR hw (fun hr hret hpc hon cont ↦ walk_then hpl hr (hI _ hon).1 hret hpc (hI _ hon).2 cont) hE hQ

end

end ProverX64V3Clmul.Execute.GPowLoop
