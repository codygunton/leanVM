module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Bits
public import ProverX64V3Clmul.Execute.DigitArith
public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Loop

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): the digits' loop

`for j in 0..ndigits { m.put(bb + j, g^digit(n, s + digit_bits · j)) }`, `g_pow` and
`Machine::put` inlined. The handler's constants (`Dig`): `bits_base`'s `Mem` `x0` and base `bb`,
`n`, the start `sv`, `ndigits`, `digit_bits`, the hint `h`. What the loop keeps from its head
(2672) to the put (`Core`): the loop at `s'` with the first `j` digits put, `n`'s words at slots
`112` and `720`, the start at slot `424`, the mask at `1000`, `ndigits` at `1008`, the hint at
`96`; R13 `bb`, R14 the hint, R15 `j`. `loop_run` runs the loop to its end (`EndAt`) given the
body; `loop0_step` is 2656's walk, `next_step` the continuations' (2772, 2811).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Mem Fault maxCells putEach)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval sHint sNone)
open ProverX64V3Clmul.Execute.GPowLoop (keeps reg_of_keeps)
open ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp (add32_eval)
open ProverX64V3Clmul.Execute.DigitArith (mask_apply)

@[expose] public section

/-- **The digits' constants**: `bits_base`'s `Mem` `x0` and base `bb`, the logarithm `nv`, the
start `sv`, `ndigits` `nd`, `digit_bits` `db`, the hint's address `h`. -/
structure Dig where
  x0 : Mem GPow
  bb : Nat
  nv : Nat
  sv : Nat
  nd : Nat
  db : Nat
  h : BitVec 64

/-- The digits' words, `g` to each digit. -/
abbrev Dig.f (D : Dig) : Nat → E := E2.digitOf D.nv D.sv D.db

/-- The mask's word at slot `1000`: `-1 << db`, `0` for `db = 64`. -/
def maskV (db : Nat) : Nat := if db = 64 then 0 else 2 ^ 64 - 2 ^ db

/-- **What the loop keeps**, digit `t` next. -/
def Core [Host] (c : Ctx) (s : LS) (L : Nat) (m : MachineData) (D : Dig) (t : Nat)
    (d : MachineData) : Prop :=
  ∃ s' : LS, HintInv c s L m D.h s' d ∧ putEach D.x0 D.bb t D.f = .ok s'.mem ∧
    WordAt d.dmem (c.slot 112) 8 (D.nv % 2 ^ 64) ∧ WordAt d.dmem (c.slot 720) 8 (D.nv / 2 ^ 64) ∧
    WordAt d.dmem (c.slot 424) 8 D.sv ∧ WordAt d.dmem (c.slot 1000) 8 (maskV D.db) ∧
    WordAt d.dmem (c.slot 1008) 8 D.nd ∧ reg d .r13 = BitVec.ofNat 64 D.bb ∧
    reg d .r14 = D.h ∧ reg d .r15 = BitVec.ofNat 64 t

/-- **At the loop's head** (`.LBB484_447`, 2672), digit `t < nd` next. -/
def AtLoop [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (D : Dig) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2672) ∧ t < D.nd ∧ Core c s L m D t st.data

/-- **At the put** (`.LBB484_453`, 2731): digit `t`'s word `g^d`'s lane in RBP. -/
def AtPut [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (D : Dig) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2731) ∧ t < D.nd ∧ Core c s L m D t st.data ∧
    reg st.data .rbp = BitVec.ofNat 64 (D.f t).c0.lane.toNat

section
variable [Kraken.Labels] {env : Env}

/-- A `u32` register is `0`. -/
theorem zero32_eval {r : Reg64} {v : Nat} (h : env.regs r = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.reg r) (.reg r)) (.lit 0)).eval env = decide (v = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs r) (env.regs r))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h0 : v = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- `t + 1` is not `nd` (slot `1008`). -/
theorem nextD_eval {t nd : Nat} (h : env.regs .r15 = BitVec.ofNat 64 t)
    (hn : env.load 0 1016 8 = BitVec.ofNat 64 nd) (ht : t + 1 < 2 ^ 64) (hnl : nd < 2 ^ 64) :
    nextD.eval env = !decide (nd = t + 1) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.regs .r15) (BitVec.ofNat 64 1))
    (env.load 0 1016 8)) = _
  rw [h, hn]
  congr 1
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt ht]
  omega

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **`Core` at another machine** of the same memory, RSP, direction flag, R13, R14 and R15. -/
theorem Core.quiet (hon0 : On c s L m) {D : Dig} {t : Nat} {d d' : MachineData}
    (h : Core c s L m D t d) (hd : d'.dmem = d.dmem) (hr : rspOf d' = rspOf d) (hdf : d'.df = d.df)
    (h13 : reg d' .r13 = reg d .r13) (h14 : reg d' .r14 = reg d .r14)
    (h15 : reg d' .r15 = reg d .r15) : Core c s L m D t d' := by
  obtain ⟨s', hI, hput, w112, w720, w424, w1000, w1008, h13', h14', h15'⟩ := h
  exact ⟨s', hI.quiet hon0 hd hr hdf, hput, hd ▸ w112, hd ▸ w720, hd ▸ w424, hd ▸ w1000,
    hd ▸ w1008, h13.trans h13', h14.trans h14', h15.trans h15'⟩

/-- **The loop runs to its end**, given its body. -/
theorem loop_run {D : Dig}
    (body : ∀ t st, AtLoop c k s L m D t st → Eventually (step1 Host.exe)
      (fun st' ↦ AtLoop c k s L m D (t + 1) st' ∨ EndAt c k s L m (putEach D.x0 D.bb D.nd D.f) st')
      st) :
    ∀ t st, AtLoop c k s L m D t st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach D.x0 D.bb D.nd D.f)) st := by
  suffices h : ∀ d t st, D.nd - t = d → AtLoop c k s L m D t st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach D.x0 D.bb D.nd D.f)) st from
    fun t st ↦ h _ t st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t st hd hA
    refine (body t st hA).bind fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact ih (D.nd - (t + 1)) (by have := hA.2.1; omega) (t + 1) st' rfl h'
    · exact .done _ h'

/-- **The loop's start** (2656): `nd = 0`, the handler's end (242); else the head at digit `0`. -/
theorem loop0_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {D : Dig}
    (hdb : D.db ≤ 64) (hdbw : ∀ {d : MachineData} {s1 : LS}, HintInv c s L m D.h s1 d →
      (c.env d [(D.h, 40)] [5] 0).load 5 16 1 = BitVec.ofNat 64 D.db)
    (hhint : ∀ {d : MachineData} {s1 : LS}, HintInv c s L m D.h s1 d →
      (c.env d [(D.h, 40)] [5] 0).WFRo)
    (hsv : D.sv < 2 ^ 32) (hnd : D.nd < 2 ^ 32) {st : MachineState}
    (hA : AtLoop0 c k s L m D.h D.x0 D.nv D.sv D.bb D.nd st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m D 0 st' ∨
      EndAt c k s L m (putEach D.x0 D.bb D.nd D.f) st') st := by
  obtain ⟨hpc, s1, hx0, hI, hr14, hrbx, hr13, hr15, h112, h720⟩ := hA
  obtain ⟨hon, hstep, kl, hr, hsame, w96⟩ := id hI
  set env := c.env st.data [(D.h, 40)] [5] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (D.h, 40) := rfl
  have hwf : env.WFRo := hhint hI
  have hm : Match env sHint st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hr14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hz := zero32_eval (env := env) (r := .r15) hr15 hnd
  have hmask : maskS.eval env = BitVec.ofNat 64 (maskV D.db) := by
    have := mask_apply ⟨D.db, by omega⟩
    show (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (UnOp.apply (.zext .W8) .W32 (env.load 5 16 1)) (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) then
      BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
        (UnOp.apply (.zext .W8) .W32 (env.load 5 16 1))
      else BitVec.ofNat 64 0) = _
    rw [hdbw hI]
    exact this
  obtain ⟨hww0, hff0, hrsp0, hww1, hff1, h1008, h1016, h432, hrsp1, hr151, hr141, hk1⟩ :=
    w2656_leaf
  refine walk_then hpl w2656 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `nd = 0`: no digits.
    have h' : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .r15) (.reg .r15)) (.lit 0)).eval env =
      true := hc1
    rw [hz] at h'
    have h0 : D.nd = 0 := of_decide_eq_true h'
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp0 hww0 hff0
    refine .done _ (.inr (.inl ⟨kl.trans kl1, .inl ⟨hpc1, s1, hon1, Step.trans hon0 hon hstep hst1,
      ?_, hr, hsame⟩⟩))
    rw [h0, hx0]; rfl
  · have h' : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .r15) (.reg .r15)) (.lit 0)).eval env =
      false := hc1
    rw [hz] at h'
    have h0 : D.nd ≠ 0 := of_decide_eq_false h'
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp1 hww1 hff1
    have keep : ∀ {o w : Nat}, o + 8 ≤ 424 → WordAt st.data.dmem (c.slot o) 8 w →
        WordAt st1.data.dmem (c.slot o) 8 w := fun ho hw ↦
      hon.slot_kept hwf hm1 hww1 (by simp) (by have : frameBytes = 2696 := rfl; omega) (by decide)
        (by simp [loopLim]; omega) hw
    have k720 : WordAt st1.data.dmem (c.slot 720) 8 (D.nv / 2 ^ 64) :=
      hon.slot_kept hwf hm1 hww1 (by simp) (by decide) (by decide) (by simp [loopLim]) h720
    have s1000 := Match.slotWord hm1 hb0 (o := 1000) (by decide) h1008
    rw [hmask, E1.toNat_ofNat_lt (by unfold maskV; split <;> (have := Nat.two_pow_pos D.db; omega))] at s1000
    have s1008 := Match.slotWord hm1 hb0 (o := 1008) (by decide) h1016
    rw [trunc_eval (show (Sym.reg .r15).eval env = _ from hr15) hnd,
      E1.toNat_ofNat_lt (by omega)] at s1008
    have s424 := Match.slotWord hm1 hb0 (o := 424) (by decide) h432
    rw [trunc_eval (show (Sym.reg .rbx).eval env = _ from hrbx) hsv,
      E1.toNat_ofNat_lt (by omega)] at s424
    exact .done _ (.inl ⟨hpc1, Nat.pos_of_ne_zero h0, s1,
      ⟨hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1, hr, hsame, keep (by decide) w96⟩,
      by rw [hx0]; rfl, keep (by decide) h112, k720, s424, s1000, s1008,
      (reg_of_keeps hm1 hk1 (by simp)).trans hr13,
      (hm1.regs .r14 _ hr141).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)),
      hm1.regs .r15 _ hr151⟩)

/-- **After a digit's put** (a continuation `i0` of the put, its walk to the head or to 242): the
head at `t + 1`, or the handler's end with `nd = t + 1`. -/
theorem next_step (hpl : Placed ExecuteMem.code k) {i0 : Nat} {S0 S1 : SState}
    (hw : run ExecuteMem.code jt [2672, 242] i0 sNone =
      some [⟨[(nextD, true)], S0, .at 2672⟩, ⟨[(nextD, false)], S1, .at 242⟩])
    (h0 : S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧
      S0.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ keeps [.r13] S0 = true)
    (h1 : writesWithin S1 endLimD = true ∧ S1.reg .rsp = some (.ptr 0 8))
    {D : Dig} {t : Nat} (ht : t < D.nd) (hnd : D.nd < 2 ^ 32) {s'' : LS}
    {st2 : MachineState} (hpc : st2.pc = Host.addrOf (k + i0)) (hon0 : On c s L m)
    (hI : HintInv c s L m D.h s'' st2.data)
    (hput2 : putEach D.x0 D.bb (t + 1) D.f = .ok s''.mem)
    (w112 : WordAt st2.data.dmem (c.slot 112) 8 (D.nv % 2 ^ 64))
    (w720 : WordAt st2.data.dmem (c.slot 720) 8 (D.nv / 2 ^ 64))
    (w424 : WordAt st2.data.dmem (c.slot 424) 8 D.sv)
    (w1000 : WordAt st2.data.dmem (c.slot 1000) 8 (maskV D.db))
    (w1008 : WordAt st2.data.dmem (c.slot 1008) 8 D.nd)
    (h13 : reg st2.data .r13 = BitVec.ofNat 64 D.bb) (h15 : reg st2.data .r15 = BitVec.ofNat 64 t)
    (h14 : ∀ st3 : MachineState, Match (c.env st2.data [] [] 0) S0 st3.data →
      reg st3.data .r14 = D.h) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m D (t + 1) st' ∨
      EndAt c k s L m (putEach D.x0 D.bb D.nd D.f) st') st2 := by
  obtain ⟨hm0, hrsp0, hr150, hk0⟩ := h0
  obtain ⟨hon2, hst2, kl2, hr2, hsame2, w96⟩ := hI
  set env := c.env st2.data [] [] 0 with henv
  have hwf : env.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st2.data :=
    hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hcond := nextD_eval (show env.regs .r15 = _ from h15) (E3.slot_load w1008) (by omega)
    (by omega)
  have hff : frameFree true [] endLimD = true := by decide
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
  · -- Digits left: the head at `t + 1`.
    have h' : nextD.eval env = true := hc3
    rw [hcond] at h'
    have hne : D.nd ≠ t + 1 := by simpa using h'
    obtain ⟨hd3, hr3, hdf3, -⟩ := hon2.leaf_quiet hwf hm3 hm0 hrsp0
    refine .done _ (.inl ⟨hpc3, by omega, s'',
      HintInv.quiet hon0 ⟨hon2, hst2, kl2, hr2, hsame2, w96⟩ hd3 hr3 hdf3, hput2,
      hd3 ▸ w112, hd3 ▸ w720, hd3 ▸ w424, hd3 ▸ w1000, hd3 ▸ w1008,
      (reg_of_keeps hm3 hk0 (by simp)).trans h13, h14 st3 hm3, ?_⟩)
    rw [show reg st3.data .r15 = _ from hm3.regs .r15 _ hr150]
    show BinOp.apply .add .W64 (env.regs .r15) (BitVec.ofNat 64 1) = _
    rw [show env.regs .r15 = _ from h15]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- The last digit: the hint loop.
    have h' : nextD.eval env = false := hc3
    rw [hcond] at h'
    have he : D.nd = t + 1 := by simpa using h'
    obtain ⟨hon3, kl3, hst3⟩ := hon2.leaf hwf hm3 h1.2 h1.1 hff
    refine .done _ (.inr (.inl ⟨kl2.trans kl3, .inl ⟨hpc3, s'', hon3,
      Step.trans hon0 hon2 hst2 hst3, ?_, hr2, hsame2⟩⟩))
    rw [he]; exact hput2

#guard_axioms Core.quiet
#guard_axioms loop_run
#guard_axioms loop0_step
#guard_axioms next_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
