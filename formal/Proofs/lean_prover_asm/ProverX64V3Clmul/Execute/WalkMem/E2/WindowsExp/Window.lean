module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): one window

From the loop's head (`AtLoop t`, 1927): `w1927` reads `width` (`0`: the window `0`, at 2007), else
the window's bits' loop from 1938 (`AtBits`, `bits_run`): bit `j` of the word at
`start + width · t + j` (`word_bit`, its lane by `idx >> 6`: slot `112`, `120` or RBX), or'ed into
RAX at `j`; at its end the window is `0` (2007) or `g_pow`'s loop runs (1988, `ExpPow.pow_run`, the
base `2`, the result `1`). At 2007 RBP holds `g^window`'s lane (`AtWin`, `window_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.FieldE
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Mem maxCells putEach wordBit window)
open LeanVM.Parameters (E K g ofK)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (trunc_eval shiftCount_W64 alignW_ok)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (keeps reg_of_keeps pow_run)
open ProverX64V3Clmul.Pool.GPowers (powAcc kOf_powAcc)

@[expose] public section

/-! ## The window's model -/

/-- The first `j` bits of the window from bit `b` of `v`, bit `b + i` at `i`. -/
def part (v : E) (b j : Nat) : Nat :=
  (List.range j).foldl (fun n i ↦ n ||| wordBit v (b + i) <<< i) 0

theorem part_succ (v : E) (b j : Nat) :
    part v b (j + 1) = part v b j ||| wordBit v (b + j) <<< j := by
  simp only [part, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem wordBit_lt (v : E) (j : Nat) : wordBit v j < 2 := by
  unfold wordBit; exact Nat.mod_lt _ (by decide)

theorem bit_shl_lt {b : Nat} (j : Nat) (hb : b < 2) : b <<< j < 2 ^ (j + 1) := by
  have h2 : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [Nat.shiftLeft_eq, pow_succ]
  interval_cases b <;> omega

theorem part_lt (v : E) (b : Nat) : ∀ j, part v b j < 2 ^ j
  | 0 => by simp [part]
  | j + 1 => by
    rw [part_succ]
    exact Nat.or_lt_two_pow
      (lt_of_lt_of_le (part_lt v b j) (Nat.pow_le_pow_right (by decide) (by omega)))
      (bit_shl_lt j (wordBit_lt v _))

/-- The window is its bits. -/
theorem window_eq_part (v : E) (start width t : Nat) :
    window v start width t = part v (start + t * width) width := rfl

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

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env}

theorem mul32_eval {e1 e2 : Sym} {a b : Nat} (h1 : e1.eval env = BitVec.ofNat 64 a)
    (h2 : e2.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hab : a * b < 2 ^ 32) : (Sym.bin .mul .W32 e1 e2).eval env = BitVec.ofNat 64 (a * b) := by
  show BinOp.apply .mul .W32 (e1.eval env) (e2.eval env) = _
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := by omega
  have hb' : b < 2 ^ 64 := by omega
  have hab' : a * b < 2 ^ 64 := by omega
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hab']

/-- The bit's index `start + width · t + j`. -/
theorem idxS_eval {x j : Nat} (h9 : env.regs .r9 = BitVec.ofNat 64 x)
    (hsi : env.regs .rsi = BitVec.ofNat 64 j) (hlt : x + j < 2 ^ 32) :
    idxS.eval env = BitVec.ofNat 64 (x + j) :=
  trunc_eval (add_eval (e1 := .reg .r9) (e2 := .reg .rsi) h9 hsi) hlt

/-- The bit's lane, `idx >> 6`. -/
theorem laneW_eval {x : Nat} (hidx : idxS.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    laneW.eval env = BitVec.ofNat 64 (x / 64) := by
  show BinOp.apply .shr .W32 (idxS.eval env) (BitVec.ofNat 64 6) = _
  rw [hidx]
  apply BitVec.eq_of_toNat_eq
  have hs : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [BinOp.apply, hs, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The lane of bit `x`**: slot `112`'s, `120`'s word or RBX by `x / 64`. -/
theorem laneSelW_eval {x : Nat} (hidx : idxS.eval env = BitVec.ofNat 64 x) (hx : x < 192)
    {x0 x1 x2 : BitVec 64} (h0 : env.load 0 120 8 = x0) (h1 : env.load 0 128 8 = x1)
    (h2 : env.regs .rbx = x2) : laneSelW.eval env = [x0, x1, x2].getD (x / 64) 0 := by
  have hl := laneW_eval hidx (by omega)
  show (if CmpOp.apply .eq .W64 (laneW.eval env) (BitVec.ofNat 64 0) then env.load 0 120 8
    else if CmpOp.apply .eq .W64 (laneW.eval env) (BitVec.ofNat 64 1) then env.load 0 128 8
    else env.regs .rbx) = _
  rw [hl, h0, h1, h2]
  rcases (show x / 64 = 0 ∨ x / 64 = 1 ∨ x / 64 = 2 by omega) with hq | hq | hq <;> rw [hq] <;>
    simp [CmpOp.apply]

/-- **Bit `x` of the lane `y`**. -/
theorem bitW_eval {x : Nat} (hidx : idxS.eval env = BitVec.ofNat 64 x) {y : BitVec 64}
    (hy : laneSelW.eval env = y) : bitW.eval env = BitVec.ofNat 64 (y.toNat >>> (x % 64) % 2) := by
  apply BitVec.eq_of_toNat_eq
  show ((((((laneSelW.eval env).setWidth 64).ushiftRight
    (shiftCount .W64 (idxS.eval env))).setWidth 64).setWidth 32 &&&
      (BitVec.ofNat 64 1).setWidth 32).setWidth 64).toNat = _
  rw [hy, hidx, shiftCount_W64 x]
  have hy' := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
  rw [Nat.mod_eq_of_lt hy']
  omega

/-- **The window so far with bit `j`** or'ed in at `j < 64`. -/
theorem accS_eval {p b j : Nat} (hrax : env.regs .rax = BitVec.ofNat 64 p)
    (hb : bitW.eval env = BitVec.ofNat 64 b) (hsi : env.regs .rsi = BitVec.ofNat 64 j)
    (hp : p < 2 ^ 64) (hb2 : b < 2) (hj : j < 64) :
    accS.eval env = BitVec.ofNat 64 (p ||| b <<< j) := by
  show BinOp.apply .or .W64 (env.regs .rax)
    (BinOp.apply .shl .W64 (bitW.eval env) ((Sym.un .trunc .W32 (.reg .rsi)).eval env)) = _
  rw [hrax, hb, trunc_eval (e := .reg .rsi) hsi (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_W64, Nat.mod_eq_of_lt hj]
  have hs : b <<< j < 2 ^ 64 :=
    lt_of_lt_of_le (bit_shl_lt j hb2) (Nat.pow_le_pow_right (by decide) (by omega))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow hp hs)]

/-- Bits left: `j + 1` is not `width`. -/
theorem moreC_eval {w j : Nat} (hcx : env.regs .rcx = BitVec.ofNat 64 w)
    (hsi : env.regs .rsi = BitVec.ofNat 64 j) (hw : w < 2 ^ 32) (hj : j + 1 < 2 ^ 32) :
    moreC.eval env = !decide (w = j + 1) := by
  show (!CmpOp.apply .eq .W32 (env.regs .rcx)
    (BinOp.apply .add .W32 (env.regs .rsi) (BitVec.ofNat 64 1))) = _
  rw [hcx, hsi]
  congr 1
  have e : BinOp.apply .add .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  rw [e]
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : w = j + 1
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e'
    have := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- The window is `0`. -/
theorem zeroC_eval {x : Nat} (h : accS.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    zeroC.eval env = decide (x = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (accS.eval env) (accS.eval env))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases h0 : x = 0
  · subst h0; rfl
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    exact h0 this

end

/-! ## `Core` across a walk's leaf -/

/-- The frame slots `Core` holds: `112`, `120`, `96`, `720` (8 bytes) and `424` (4 bytes). -/
def coreSlots : List (Nat × Nat) := [(112, 8), (120, 8), (96, 8), (720, 8), (424, 4)]

/-- A leaf's writes, all in the frame, miss `coreSlots`. -/
def coreFree (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 == 0 && coreSlots.all fun r ↦
    decide (q.2.2 ≤ r.1 + 8) || decide (r.1 + 8 + r.2 ≤ q.2.1)

theorem coreFree_spec {lim : List (Nat × Nat × Nat)} (hc : coreFree lim = true)
    {r : Nat × Nat} (hr : r ∈ coreSlots) (X : Nat × Nat × Nat → Bool) :
    lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ r.1 + 8) || decide (r.1 + 8 + r.2 ≤ q.2.1)
      else X q) = true := by
  unfold coreFree at hc
  rw [List.all_eq_true] at hc ⊢
  intro q hq
  have hq' := hc q hq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hq'
  simp only [hq'.1, ↓reduceIte]
  exact hq'.2 r hr

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **`Core` across a leaf** that writes only frame scratch missing `coreSlots`, RSP, RBX, RDX
and R14 kept. -/
theorem Core.leaf (hon0 : On c s L m) {W : Win} {t : Nat} {d d' : MachineData}
    (h : Core c s L m W t d) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env d ex ro ret).WFRo) {S : SState} (hm : Match (c.env d ex ro ret) S d')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hok : frameFree true ro lim = true) (hro : 0 ∉ ro)
    (hc : coreFree lim = true) (hbx : reg d' .rbx = reg d .rbx) (hdx : reg d' .rdx = reg d .rdx)
    (h14 : reg d' .r14 = reg d .r14) : Core c s L m W t d' := by
  obtain ⟨s', hon, hstep, kl, hput, hr', hsame, w112, w120, hbx0, w96, w720, w424, hdx0, h140⟩ := h
  obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm hrsp hw hok
  have hb : ∀ r ∈ coreSlots, r.1 + 8 + r.2 ≤ frameBytes ∧ 0 < r.2 := by decide
  have kp : ∀ {o n v : Nat}, (o, n) ∈ coreSlots → WordAt d.dmem (c.slot o) n v →
      WordAt d'.dmem (c.slot o) n v := fun hr hwd ↦
    hon.slot_kept hwf hm hw hro (hb _ hr).1 (hb _ hr).2 (coreFree_spec hc hr _) hwd
  exact ⟨s', hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1, hput, hr', hsame,
    kp (by decide) w112, kp (by decide) w120, hbx.trans hbx0, kp (by decide) w96,
    kp (by decide) w720, kp (by decide) w424, hdx.trans hdx0, h14.trans h140⟩

/-! ## The states -/

/-- **At the window's bits' head** (`.LBB484_319`, 1938), bit `j < width` next: `Core`, RAX the
window's first `j` bits, RSI `j`, RCX `width`, R9 `start + width · t`. -/
def AtBits (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (W : Win) (t j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1938) ∧ Core c s L m W t st.data ∧ j < W.width ∧
    reg st.data .rax = BitVec.ofNat 64 (part W.v (W.start + t * W.width) j) ∧
    reg st.data .rsi = BitVec.ofNat 64 j ∧ reg st.data .rcx = BitVec.ofNat 64 W.width ∧
    reg st.data .r9 = BitVec.ofNat 64 (W.start + W.width * t)

/-- **The window's word in RBP** (`.LBB484_328`, 2007): `Core`, RBP window `t`'s word's lane,
R15 `at`. -/
def AtWin (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (W : Win) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2007) ∧ Core c s L m W t st.data ∧
    reg st.data .rbp = BitVec.ofNat 64 (W.f t).c0.lane.toNat ∧
    reg st.data .r15 = BitVec.ofNat 64 W.pos

/-! ## The bits' loop -/

/-- The hint's region and slot `96` in a walk's state: `Match` of `handlerS [40] [5] []
[slot 96 ↦ the hint]` with the bounds `bd`. -/
theorem core_match {W : Win} {t : Nat} {d : MachineData} (h : Core c s L m W t d)
    {ret : BitVec 64} {bd : List (Sym × Nat)}
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env d [(W.h, 40)] [5] ret)).toNat < q.2) :
    Match (c.env d [(W.h, 40)] [5] ret) (handlerS [40] [5] [] [⟨0, 104, 8, .ptr 5 0⟩] [] [] bd)
      d := by
  obtain ⟨s', hon, -, -, -, -, -, -, -, -, w96, -⟩ := h
  have hb5 : (c.env d [(W.h, 40)] [5] ret).regions[5]? = some (W.h, 40) := rfl
  have hb0 : (c.env d [(W.h, 40)] [5] ret).base 0 = c.R - 8#64 :=
    Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  refine hon.handler_match (regs := []) (al := []) (labs := []) (by simp) hbd (by simp) ?_ (by simp)
  intro w hw j hj
  simp only [List.mem_singleton] at hw
  subst hw
  show d.dmem.get? ((c.env d [(W.h, 40)] [5] ret).base 0 + BitVec.ofNat 64 (104 + j)) =
    some (Sym.byteOf ((Sym.ptr 5 0).eval (c.env d [(W.h, 40)] [5] ret)) j)
  rw [hb0]
  exact slot_byte w96 (by
    rw [show (Sym.ptr 5 0).eval (c.env d [(W.h, 40)] [5] ret) = W.h from
      (eval_ptr hb5 0).trans (BitVec.add_zero _)]) hj

/-- **The window's bits' loop**: from `AtBits t j`, a stop or `AtWin t`. -/
theorem bits_run (hpl : Placed ExecuteMem.code k) {value : Nat} {dest : LeanVM.Prover.Exec.BitsDest}
    {W : Win} (H : HintPre c s L i n hp sp (.windowsExp value dest W.pos W.start W.width W.count) sid m)
    (hWh : W.h = hintAt hp i) (hw64 : W.width ≤ 64) {t : Nat} (ht : t < W.count)
    (hend : W.start + W.width * W.count ≤ 192) :
    ∀ j st, AtBits c k s L m W t j st →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ AtWin c k s L m W t st') st := by
  have hF : windowsExpFields m.dmem (hintAt hp i) value dest W.pos W.start W.width W.count :=
    H.hint.1
  have hpLt : W.pos < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hmono : W.width * t + W.width ≤ W.width * W.count := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  suffices hsuf : ∀ d j st, W.width - j = d → AtBits c k s L m W t j st →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ AtWin c k s L m W t st') st from
    fun j st ↦ hsuf _ j st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro j st hd ⟨hpc, hC, hj, hrax, hrsi, hrcx, hr9⟩
  have hC' := hC
  obtain ⟨s', hon, hstep, kl, -, -, -, w112, w120, hbx, -, -, -, -, -⟩ := hC'
  set x := W.start + W.width * t + j with hx
  have hx192 : x < 192 := by omega
  set env := c.env st.data [(W.h, 40)] [5] (Host.addrOf (k + 8090)).toBitVec with henv
  have hb5 : env.regions[5]? = some (W.h, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (by rw [hWh]; exact H.ex_ok hstep hon)
    (fun j hj ↦ by simp at hj; subst hj; simp)
  have hidx : idxS.eval env = BitVec.ofNat 64 x :=
    idxS_eval (show env.regs .r9 = _ from hr9) (show env.regs .rsi = _ from hrsi) (by omega)
  have hm : Match env sBit st.data := by
    refine core_match hC fun q hq ↦ ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · show (laneW.eval env).toNat < 3
      rw [laneW_eval hidx (by omega), E1.toNat_ofNat_lt (by omega)]
      omega
    · exact alignW_ok hon q hq
  -- The bit: lane `x / 64` of the word, bit `x % 64`.
  have hsel := laneSelW_eval hidx hx192 (E3.slot_load w112) (E3.slot_load w120)
    (show env.regs .rbx = _ from hbx)
  have hbit : bitW.eval env = BitVec.ofNat 64 (wordBit W.v x) := by
    rw [bitW_eval hidx hsel]
    congr 1
    exact (BitDecompose.wordBit_eq W.v hx192).symm
  have hpart := part_lt W.v (W.start + t * W.width) j
  have hplt : part W.v (W.start + t * W.width) j < 2 ^ 64 :=
    lt_of_lt_of_le hpart (Nat.pow_le_pow_right (by decide) (by omega))
  have hacc : accS.eval env = BitVec.ofNat 64 (part W.v (W.start + t * W.width) (j + 1)) := by
    rw [accS_eval (show env.regs .rax = _ from hrax) hbit (show env.regs .rsi = _ from hrsi) hplt
      (wordBit_lt W.v x) (by omega), part_succ, hx, Nat.mul_comm W.width t]
  have hacc64 : part W.v (W.start + t * W.width) (j + 1) < 2 ^ 64 :=
    lt_of_lt_of_le (part_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hmore := moreC_eval (show env.regs .rcx = _ from hrcx) (show env.regs .rsi = _ from hrsi)
    (by omega) (by omega)
  have hzero := zeroC_eval hacc hacc64
  have hwin : window W.v W.start W.width t = part W.v (W.start + t * W.width) W.width := rfl
  -- The hint's `at` (R15 at the window's end).
  have hpos : env.load 5 8 4 = BitVec.ofNat 64 W.pos :=
    load_of_wordAt (Env.base_eq hb5) (by rw [hWh]; exact H.word_kept hstep hon hF.2.1 (by decide))
  obtain ⟨hS, hff, hax1, hsi1, hk1, hbp2, hr152, hax3, hcx3, hbp3, hr93, hr153⟩ := w1938_leaf
  have core : ∀ S ∈ [w1938.S1, w1938.S2, w1938.S3], ∀ st1 : MachineState, Match env S st1.data →
      Core c s L m W t st1.data := by
    intro S hS' st1 hm1
    obtain ⟨hww, hrsp, hk⟩ := hS S hS'
    exact Core.leaf H.on hC hwf hm1 hrsp hww hff (by decide) (by decide)
      (reg_of_keeps hm1 hk (by simp)) (reg_of_keeps hm1 hk (by simp))
      (reg_of_keeps hm1 hk (by simp))
  refine walk_then hpl w1938 hwf ⟨rfl, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, _, hpc1⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc1.1⟩),
      fun st1 ⟨hm1, ⟨hcm, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcz, hcm, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcz, hcm, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- Bits left: the head at `j + 1`.
    have h' : moreC.eval env = true := hcm
    rw [hmore] at h'
    have hne : W.width ≠ j + 1 := by simpa using h'
    refine ih (W.width - (j + 1)) (by omega) (j + 1) st1 rfl ⟨hpc1, core _ (by simp) st1 hm1,
      by omega, (hm1.regs .rax _ hax1).trans hacc, ?_, ?_, ?_⟩
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]
      exact add32_eval (e1 := .reg .rsi) (e2 := .lit 1) (show (Sym.reg .rsi).eval env = _ from hrsi)
        rfl (by omega)
    · exact (reg_of_keeps hm1 hk1 (by simp)).trans hrcx
    · exact (reg_of_keeps hm1 hk1 (by simp)).trans hr9
  · -- The window `0`: `g^0`.
    have h' : moreC.eval env = false := hcm
    rw [hmore] at h'
    have he : W.width = j + 1 := by simpa using h'
    have hz' : zeroC.eval env = true := hcz
    rw [hzero] at hz'
    have h0 : window W.v W.start W.width t = 0 := by
      rw [hwin, ← he] at *; exact of_decide_eq_true hz'
    refine .done _ (.inr ⟨hpc1, core _ (by simp) st1 hm1, ?_, (hm1.regs .r15 _ hr152).trans hpos⟩)
    rw [show reg st1.data .rbp = _ from hm1.regs .rbp _ hbp2]
    show BitVec.ofNat 64 1 = BitVec.ofNat 64 (ofK (g ^ window W.v W.start W.width t)).c0.lane.toNat
    rw [h0]
    rfl
  · -- `g_pow`'s loop from `1`, the base `2`.
    have h' : moreC.eval env = false := hcm
    rw [hmore] at h'
    have he : W.width = j + 1 := by simpa using h'
    have hz' : zeroC.eval env = false := hcz
    rw [hzero] at hz'
    have hne0 : part W.v (W.start + t * W.width) (j + 1) ≠ 0 := of_decide_eq_false hz'
    have hC1 := core _ (by simp) st1 hm1
    obtain ⟨s1, hon1, -, kl1, -⟩ := id hC1
    have hit1 := IterLocals.keep H.iter kl1
    refine (pow_run hpl powW_walks _ st1 hon1 hit1 hpc1 hne0 hacc64
      ((hm1.regs .rax _ hax3).trans hacc) (hm1.regs .rcx _ hcx3)).mono
      fun st2 ⟨hpc2, hd2, hr2, hdf2, hres2, hks2⟩ ↦ .inr ⟨hpc2, ?_, ?_, ?_⟩
    · exact Core.quiet H.on hC1 hd2 hr2 hdf2 (hks2 .rbx (by simp [powW]))
        (hks2 .rdx (by simp [powW])) (hks2 .r14 (by simp [powW]))
    · have hres2' : reg st2.data .rbp = powAcc (reg st1.data .rbp) (reg st1.data .r9)
          (part W.v (W.start + t * W.width) (j + 1)) := hres2
      rw [hres2', show reg st1.data .rbp = _ from hm1.regs .rbp _ hbp3,
        show reg st1.data .r9 = _ from hm1.regs .r9 _ hr93]
      show powAcc (BitVec.ofNat 64 1) (BitVec.ofNat 64 2) _ =
        BitVec.ofNat 64 (ofK (g ^ window W.v W.start W.width t)).c0.lane.toNat
      have hwin' : window W.v W.start W.width t = part W.v (W.start + t * W.width) (j + 1) := by
        rw [hwin, ← he]
      rw [← powAcc_lane, hwin']
    · exact (hks2 .r15 (by simp [powW])).trans ((hm1.regs .r15 _ hr153).trans hpos)

#guard_axioms bits_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
