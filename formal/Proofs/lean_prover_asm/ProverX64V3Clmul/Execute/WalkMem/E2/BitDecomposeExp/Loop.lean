module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Bits
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): the bits' loop

`for j in 0..nbits { m.put(bb + j, (n >> j) & 1)? }`, `Machine::put` inlined:

| directive | what |
|---|---|
| `2211` (`.LBB484_364`) | `bb` (EDX) to `1400(%rsp)`; `nbits` (EBX) `0`: `242`; else `nbits` to `720(%rsp)`, R14 `0` |
| `2219` (`.LBB484_366`) | the loop's head, `j` in R14: bit `j` of `n` (`112`/`96(%rsp)`) in R13 and at `1024(%rsp)`, `0` at `1032`, `1040`; the put (`putBDE`) |
| `2266` (`.LBB484_374`) | `j + 1`; below `720(%rsp)`: `2219`, else `242` |

`AtLoop` is the head's invariant (the first `j` bits put, `putEach`); `loop_run` runs it to its end
(`BitDecompose.EndAt`), given `body_step`. `start_step` is `w2211`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes)
open ProverAsm.Model.Execute (Mem Fault maxCells putEach wordOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord add_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval shiftCount_W64 slot_add'
  slot_off144 putEach_error_le)

@[expose] public section

/-! ## The bit -/

/-- The bit's word: its first lane the bit, the others zero. -/
theorem expBitOf_lanes (nv j : Nat) : (expBitOf nv j).c0.lane.toNat = nv >>> j % 2 ∧
    (expBitOf nv j).c1.lane.toNat = 0 ∧ (expBitOf nv j).c2.lane.toNat = 0 := by
  refine ⟨?_, rfl, rfl⟩
  show (UInt64.ofNat (nv >>> j &&& 1)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.and_one_is_mod]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (nv >>> j) (show 0 < 2 by decide); omega)

/-- Bit `j < 128` of `nv < 2^128`, from its halves: the high half's bit `j - 64` from `64` on. -/
theorem bit_halves {nv j : Nat} (hj : j < 128) :
    (if j / 64 % 2 = 1 then nv / 2 ^ 64 else nv % 2 ^ 64) >>> (j % 64) % 2 = nv >>> j % 2 := by
  simp only [Nat.shiftRight_eq_div_pow]
  rcases (show j < 64 ∨ 64 ≤ j by omega) with h | h
  · have h6 : ¬ j / 64 % 2 = 1 := by omega
    simp only [h6, ↓reduceIte]
    rw [Nat.mod_eq_of_lt h]
    have e : nv = nv % 2 ^ 64 + 2 ^ j * (2 * (2 ^ (63 - j) * (nv / 2 ^ 64))) := by
      have h2 : 2 ^ j * (2 * 2 ^ (63 - j)) = 2 ^ 64 := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have := Nat.mod_add_div nv (2 ^ 64)
      rw [← h2] at this ⊢
      linarith [this]
    conv_rhs => rw [e]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · have h6 : j / 64 % 2 = 1 := by omega
    simp only [h6, ↓reduceIte]
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 64 + j % 64 = j by omega]

section
variable [Kraken.Labels] {env : Env}

/-- `testb $64, %r14b`: bit `6` of `j < 128` (R14). -/
theorem bit6_eval {j : Nat} (h : env.regs .r14 = BitVec.ofNat 64 j) (hj : j < 128) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 64)) (.lit 0)).not.eval env =
      decide (j / 64 % 2 = 1) := by
  have key : ∀ t : Fin 128,
      (!(BitVec.ofNat 8 t.val &&& 64#8 == 0#8)) = decide (t.val / 64 % 2 = 1) := by decide
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r14) (BitVec.ofNat 64 64))
    (BitVec.ofNat 64 0)) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low_ext]
  have e1 : low .W8 (BitVec.ofNat 64 j) = BitVec.ofNat 8 j := by
    apply BitVec.eq_of_toNat_eq
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e1, show low .W8 (BitVec.ofNat 64 64) = 64#8 from rfl,
    show low .W8 (BitVec.ofNat 64 0) = 0#8 from rfl]
  exact key ⟨j, hj⟩

omit [Kraken.Labels] in
/-- `shrx` by `j` (R14), then the low bit. -/
theorem shrBit_eval {j x : Nat} (h : env.regs .r14 = BitVec.ofNat 64 j) (hx : x < 2 ^ 64) :
    BinOp.apply .and .W32 (BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (env.regs .r14))
      (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x >>> (j % 64) % 2) := by
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, show 1 % 2 ^ 64 % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 32)]

/-- **Bit `j` of `n`** (R14 `j < 128`), its halves at slots `112` and `96`. -/
theorem bitE_eval {j nv : Nat} (h : env.regs .r14 = BitVec.ofNat 64 j) (hj : j < 128)
    (hlo : env.load 0 120 8 = BitVec.ofNat 64 (nv % 2 ^ 64))
    (hhi : env.load 0 104 8 = BitVec.ofNat 64 (nv / 2 ^ 64)) (hnv : nv < 2 ^ 128) :
    bitE.eval env = BitVec.ofNat 64 (nv >>> j % 2) := by
  show BinOp.apply .and .W32
    (if (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 64)) (.lit 0)).not.eval env then
      BinOp.apply .shr .W64 (env.load 0 104 8) (env.regs .r14)
    else BinOp.apply .shr .W64 (env.load 0 120 8) (env.regs .r14)) (BitVec.ofNat 64 1) = _
  rw [bit6_eval h hj, ← bit_halves (nv := nv) hj, hlo, hhi]
  by_cases h6 : j / 64 % 2 = 1
  · simp only [h6, decide_true, ↓reduceIte]
    exact shrBit_eval h (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hnv))
  · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact shrBit_eval h (Nat.mod_lt _ (by positivity))

/-- `used ≤ bb + j`, the cell `cellE`. -/
theorem growE_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : cellE.eval env = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    growE.eval env = decide (used ≤ a) := by
  have ht := trunc_eval hc hcl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 cellE).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 cellE).eval env)) = _
  rw [ht, hu]
  have hcl' : a < 2 ^ 64 := by omega
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hcl']
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt hcl'] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- `j + 1` (R14) is not `nbits` (slot `720`). -/
theorem nextE_eval {j nbits : Nat} (h : env.regs .r14 = BitVec.ofNat 64 j)
    (hn : env.load 0 728 8 = BitVec.ofNat 64 nbits) (hj : j + 1 < 2 ^ 64) (hnl : nbits < 2 ^ 64) :
    ((SBool.cmp .eq .W64 (.load 0 728 8) (.bin .add .W64 (.reg .r14) (.lit 1))).not).eval env =
      !decide (nbits = j + 1) := by
  show (!CmpOp.apply .eq .W64 (env.load 0 728 8)
    (BinOp.apply .add .W64 (env.regs .r14) (BitVec.ofNat 64 1))) = _
  rw [hn, h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  congr 1
  by_cases he : nbits = j + 1
  · subst he; simp
  · rw [decide_eq_false he, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hj] at this
    exact he this

end

/-! ## The loop's states -/

/-- **At the loop's head** (`.LBB484_366`, 2219), bit `j < nbits` next: the loop at `s'`, a `Step`
from `s`, the locals kept, `s'`'s `Mem` the first `j` bits put from `x0` at `bb` (`putEach`), the
run and the rest of `s`; `n`'s halves at slots `112` and `96`, `bb` at `1400`, `nbits` at `720`,
R14 `j`. -/
def AtLoop [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow)
    (nv bb nbits j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2219) ∧ j < nbits ∧ ∃ s' : LS, On c s' L st.data ∧
    Step c s s' [] m st.data ∧ KeepsLocals c true m st.data ∧
    putEach x0 bb j (expBitOf nv) = .ok s'.mem ∧ s'.r = s.r ∧ Same s s' ∧
    WordAt st.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
    WordAt st.data.dmem (c.slot 96) 8 (nv / 2 ^ 64) ∧
    WordAt st.data.dmem (c.slot 1400) 8 bb ∧ WordAt st.data.dmem (c.slot 720) 8 nbits ∧
    reg st.data .r14 = BitVec.ofNat 64 j

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The loop runs to its end**, given its body: from the head at bit `j`, the head at bit
`j + 1` or the end. -/
theorem loop_run {x0 : Mem GPow} {nv bb nbits : Nat}
    (body : ∀ j st, AtLoop c k s L m x0 nv bb nbits j st → Eventually (step1 Host.exe)
      (fun st' ↦ AtLoop c k s L m x0 nv bb nbits (j + 1) st' ∨
        EndAt c k s L m (putEach x0 bb nbits (expBitOf nv)) st') st) :
    ∀ j st, AtLoop c k s L m x0 nv bb nbits j st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach x0 bb nbits (expBitOf nv))) st := by
  suffices h : ∀ d j st, nbits - j = d → AtLoop c k s L m x0 nv bb nbits j st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach x0 bb nbits (expBitOf nv))) st from
    fun j st ↦ h _ j st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j st hd hA
    refine (body j st hA).bind fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact ih (nbits - (j + 1)) (by have := hA.2.1; omega) (j + 1) st' rfl h'
    · exact .done _ h'

/-- **The loop's start** (2211): `nbits = 0`, the handler's end (242); else the loop's head at
bit `0`. -/
theorem start_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {x0 : Mem GPow}
    {nv bb nbits : Nat} (hbb : bb + nbits ≤ maxCells) {st : MachineState}
    (hA : AtStart c k s L m x0 nv bb nbits st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m x0 nv bb nbits 0 st' ∨
      EndAt c k s L m (putEach x0 bb nbits (expBitOf nv)) st') st := by
  obtain ⟨hpc, s1, hon, hstep, kl, hx0, hr, hsame, h112, h96, hrbx, hrdx⟩ := hA
  have hbb32 : bb < 2 ^ 32 := by unfold maxCells at hbb; omega
  have hn32 : nbits < 2 ^ 32 := by unfold maxCells at hbb; omega
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env BitDecompose.sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨hS, hff, h728, hr141⟩ := w2211_leaf
  have hzC : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      decide (nbits = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs .rbx) (env.regs .rbx))
      (BitVec.ofNat 64 0) = _
    rw [show env.regs .rbx = BitVec.ofNat 64 nbits from hrbx]
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
    by_cases h0 : nbits = 0
    · subst h0; decide
    · rw [decide_eq_false h0, beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
  -- A leaf: the loop still at `s1`, a step from `m`; `bb` at slot `1400`; `n`'s halves kept.
  have leaf : ∀ S ∈ [w2211.S0, w2211.S1], ∀ st1 : MachineState, Match env S st1.data →
      On c s1 L st1.data ∧ Step c s s1 [] m st1.data ∧ KeepsLocals c true m st1.data ∧
        WordAt st1.data.dmem (c.slot 1400) 8 bb ∧
        WordAt st1.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
        WordAt st1.data.dmem (c.slot 96) 8 (nv / 2 ^ 64) := by
    intro S hSm st1 hm1
    obtain ⟨hww, h1408, hrsp, -⟩ := hS S hSm
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    have keep : ∀ {o w : Nat}, o + 16 ≤ 720 → WordAt st.data.dmem (c.slot o) 8 w →
        WordAt st1.data.dmem (c.slot o) 8 w := fun ho hw ↦
      hon.slot_kept hwf hm1 hww (by simp) (by have : frameBytes = 2696 := rfl; omega) (by decide)
        (by simp [w2211Lim]; omega) hw
    refine ⟨hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1, ?_, keep (by decide) h112,
      keep (by decide) h96⟩
    have := Match.slotWord hm1 hb0 (o := 1400) (by decide) h1408
    rwa [trunc_eval (show (Sym.reg .rdx).eval env = _ from hrdx) hbb32,
      E1.toNat_ofNat_lt (by omega)] at this
  refine walk_then hpl w2211 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `nbits = 0`: no bits.
    have h' : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      true := hc1
    rw [hzC] at h'
    have h0 : nbits = 0 := of_decide_eq_true h'
    obtain ⟨hon1, hst1, kl1, -⟩ := leaf _ (by simp) st1 hm1
    subst h0
    exact .done _ (.inr (.inl ⟨kl1, .inl ⟨hpc1, s1, hon1, hst1, by rw [hx0]; rfl, hr, hsame⟩⟩))
  · have h' : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      false := hc1
    rw [hzC] at h'
    have h0 : nbits ≠ 0 := of_decide_eq_false h'
    obtain ⟨hon1, hst1, kl1, h1400, l112, l96⟩ := leaf _ (by simp) st1 hm1
    have h720 := Match.slotWord hm1 hb0 (o := 720) (by decide) h728
    rw [trunc_eval (show (Sym.reg .rbx).eval env = _ from hrbx) hn32,
      E1.toNat_ofNat_lt (by omega)] at h720
    exact .done _ (.inl ⟨hpc1, by omega, s1, hon1, hst1, kl1, by rw [hx0]; rfl, hr, hsame,
      l112, l96, h1400, h720, hm1.regs .r14 _ hr141⟩)

#guard_axioms loop_run
#guard_axioms start_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
