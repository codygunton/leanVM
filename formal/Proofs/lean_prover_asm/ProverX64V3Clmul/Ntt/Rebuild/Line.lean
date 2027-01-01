module

public import ProverX64V3Clmul.Ntt.Rebuild.Grow
public import ProverAsm.Witness.X64.Tramp.PadSlot
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the copy of one line

`Stream::copy` moves 64 bytes from the scratch to the rows built: a `memcpy` up to the next multiple of 64, a streamed
line if the start is one, and a `memcpy` of the rest.

- `headOf`: the bytes to the next multiple of 64. `headV_eval`, `dstV_eval`: the code's values.
- `Cx.rows_up`: the claim after writes in its rows (`move1`), with the bytes that its last segment reads and writes.
- `RoReg`: a region that a walk only reads. `Cx.wf_ro`, `Cx.rd_ro`, `Cx.wr_ro`: a walk's environment.
- `Cx.memcpy`: a call of `memcpy` from the scratch to the claim's rows.
- `line_run`: from the first `memcpy`'s return to the second one's. The 64 bytes are there.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)
open ProverAsm.Witness.X64.Tramp (Copied)

set_option Elab.async false

@[expose] public section

/-- The bytes that a claim's code reads and writes in its last segment. -/
abbrev Rd1 [Kraken.Labels] (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jRd D True (fun _ => x.R) x.W c m0 γ
abbrev Wr1 (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jWr D True x.W c m0 γ

/-- The bytes from `a` to the next multiple of 64. -/
def headOf (a : BitVec 64) : Nat := (64 - a.toNat % 64) % 64

/-- **A region that a walk of the last segment only reads**, off the claim's stack. -/
structure RoReg [Kraken.Labels] (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) (d : DataMem)
    (p : BitVec 64 × Nat) : Prop where
  map : Mapped d p.1 p.2
  nw : NoWrap p.1 p.2
  pos : 0 < p.2
  off : ∀ q, InRange p.1 p.2 q → ¬ scratchRet m0 D.S q
  rd : ∀ q, InRange p.1 p.2 q → Rd1 D x c m0 γ q

/-- **At the return of a line's first `memcpy`**: `a` is the line in the rows built, `b` the one in the scratch. -/
structure Half (j : Nat) (m0 : MachineData) (a b base pos : BitVec 64) (m : MachineData) : Prop where
  rsp : rspOf m = fr m0 8
  df : m.df = false
  d : reg m (lineW j).d = a
  h : reg m (lineW j).h = BitVec.ofNat 64 (headOf a)
  s : reg m (lineW j).s = b
  r : reg m (lineW j).r = BitVec.ofNat 64 (64 - headOf a)
  keep : j ≠ 7 → reg m .rbp = base ∧ reg m .r12 = pos
  copied : Copied m.dmem m.dmem a b (headOf a)

/-- **At the return of a line's second `memcpy`**, from the memory `d`: the line is copied. -/
structure Full [Host] (D : Disp) (j : Nat) (m0 : MachineData) (a b base pos : BitVec 64) (row : Nat) (d : DataMem)
    (m : MachineData) : Prop where
  rsp : rspOf m = fr m0 8
  df : m.df = false
  next : j ≠ 7 → reg m .rbx = (Kraken.label! "memcpy").toBitVec ∧ reg m .rbp = base ∧ reg m .r12 = pos
  last : j = 7 → reg m .rbx = BitVec.ofNat 64 (row + 1)
  copied : Copied d m.dmem a b 64
  kept : Kept d m.dmem
  same : SameOutside d m.dmem fun q => InRange a 64 q ∨ scratchRet m0 D.S q
  frame : ∀ o, 8 ≤ o → o < 328 → m.dmem.get? (fr m0 o) = d.get? (fr m0 o)

end

public section

/-! ## The code's values -/

section
variable [Kraken.Labels] {env : Env} {a : Sym} {A : BitVec 64}

omit [Kraken.Labels] in
theorem headOf_lt (a : BitVec 64) (h8 : a.toNat % 8 = 0) : ∃ h < 8, headOf a = 8 * h ∧ (a.toNat + headOf a) % 64 = 0 :=
  ⟨headOf a / 8, by unfold headOf; omega, by unfold headOf; omega, by unfold headOf; omega⟩

omit [Kraken.Labels] in
/-- The low 6 bits cleared. -/
theorem and_m64 (y : BitVec 64) :
    (y &&& BitVec.ofNat 64 18446744073709551552).toNat = y.toNat - y.toNat % 64 := by
  have h : y &&& BitVec.ofNat 64 18446744073709551552 = (y >>> 6) <<< 6 := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have hm : ∀ i < 64, (BitVec.ofNat 64 18446744073709551552).getLsbD i = decide (6 ≤ i) := by decide +kernel
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h6 : 6 ≤ i
    · rw [decide_eq_true h6, decide_eq_true hi, decide_eq_false (by omega), Bool.and_true, Bool.true_and,
        Bool.not_false, Bool.true_and, Nat.add_sub_cancel' h6]
    · rw [decide_eq_false h6, decide_eq_true (show i < 6 by omega)]
      simp
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := y.isLt
  omega

theorem headV_eval (ha : a.eval env = A) (h8 : A.toNat % 8 = 0) (hA : A.toNat + 64 ≤ 2 ^ 64) :
    (headV a).eval env = BitVec.ofNat 64 (headOf A) := by
  show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (a.eval env))
    (BitVec.ofNat 64 18446744073709551552)) (a.eval env) = _
  rw [ha, ProverX64V3Clmul.Trace.add_apply]
  simp only [BinOp.apply, low_W64, ext_W64]
  have e1 : (BitVec.ofNat 64 56 + A).toNat = 56 + A.toNat := by
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 56).toNat = 56 from rfl]
    omega
  have e2 := and_m64 (BitVec.ofNat 64 56 + A)
  change ((BitVec.ofNat 64 56 + A) &&& BitVec.ofNat 64 18446744073709551552).toNat = _ at e2
  rw [e1] at e2
  apply BitVec.eq_of_toNat_eq
  have hA2 := A.isLt
  rw [BitVec.toNat_sub, e2, BitVec.toNat_ofNat]
  unfold headOf
  simp only [Width.bits]
  omega

theorem tailV_eval (ha : a.eval env = A) (h8 : A.toNat % 8 = 0) (hA : A.toNat + 64 ≤ 2 ^ 64) :
    (tailV a).eval env = BitVec.ofNat 64 (64 - headOf A) := by
  show BinOp.apply .sub .W64 (BitVec.ofNat 64 64) ((headV a).eval env) = _
  rw [headV_eval ha h8 hA]
  exact ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by unfold headOf; omega) (by decide)

omit [Kraken.Labels] in
/-- The tests and the arguments of a line's second part, for `8 h` bytes in the first one. -/
theorem part_vals : ∀ h < 8,
    BinOp.apply .and .W64 (BitVec.ofNat 64 (64 - 8 * h)) (BitVec.ofNat 64 64) =
        BitVec.ofNat 64 (if h = 0 then 64 else 0) ∧
      BinOp.apply .or .W64 (BitVec.ofNat 64 (if h = 0 then 64 else 0)) (BitVec.ofNat 64 (8 * h)) =
        BitVec.ofNat 64 (if h = 0 then 64 else 8 * h) ∧
      BinOp.apply .and .W32 (BitVec.ofNat 64 (64 - 8 * h)) (BitVec.ofNat 64 56) =
        BitVec.ofNat 64 (if h = 0 then 0 else 64 - 8 * h) := by decide +kernel

omit [Kraken.Labels] in
theorem lineW_a {j : Nat} (hj : j < 8) : (lineW j).a = .bin .add .W64 (.reg (lineW j).d) (.reg (lineW j).h) ∨
    (lineW j).a = .bin .add .W64 (.reg (lineW j).h) (.reg (lineW j).d) := by
  match j, hj with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | 2, _ => exact .inr rfl
  | 3, _ => exact .inr rfl
  | 4, _ => exact .inr rfl
  | 5, _ => exact .inr rfl
  | 6, _ => exact .inr rfl
  | 7, _ => exact .inl rfl

end

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

/-! ## The claim in its last segment -/

theorem rd1_wr (h : Wr1 D x c m0 γ q) : Rd1 D x c m0 γ q := .inr (.inr h)

omit [Host] in
theorem wr1_stk (h : scratchRet m0 D.S q) : Wr1 D x c m0 γ q := .inr (.inl h)

omit [Host] in
theorem wr1_tok (h : InWords (γ.tok c.worker) q) : Wr1 D x c m0 γ q := wr_lift (jWr_tok h)

theorem Cx.foot1 (C : Cx D x k ka kf kr kl N0 c m0 γ d) : FootOk D x.W c γ where
  rows q hq := by
    obtain ⟨h1, h2, h3, h4, -⟩ := C.at_.out hq
    refine ⟨h1, h2, h3, Classical.byContradiction fun hn => h4 ?_⟩
    exact .inr (.inr (.inr (.inr (.inr (.inl hn)))))
  cells := C.at_.cells
  hands := C.hands

/-- Each byte of the job's footprint. -/
theorem Cx.facts1 (C : Cx D x k ka kf kr kl N0 c m0 γ d) (hq : Wr1 D x c m0 γ q) :
    ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts C.at_.entryOk C.foot1 C.co C.pre.stk C.ghost C.solid hq

/-- A byte that the claims share is not in the job's footprint. -/
theorem Cx.off_foot1 (C : Cx D x k ka kf kr kl N0 c m0 γ d) (hq : x.R q) : ¬ Wr1 D x c m0 γ q := fun h =>
  h.elim (fun h => (C.at_.out h).2.2.2.2.1 hq) fun h => C.off_foot hq (.inr h)

/-- **The claim after writes in its footprint and in its rows.** -/
theorem Cx.move1 (C : Cx D x k ka kf kr kl N0 c m0 γ d) {d' : DataMem} (hk : Kept d d')
    (hs : SameOutside d d' (Wr1 D x c m0 γ)) : Cx D x k ka kf kr kl N0 c m0 γ d' where
  at_ := C.at_
  co := C.co
  pre := C.pre
  words q hq := (hs q (C.off_foot1 hq)).trans (C.words q hq)
  solid q h1 h2 := ⟨hk q (C.solid q h1 h2).1, (C.solid q h1 h2).2⟩
  hands := C.hands
  ghost := LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts1 h).2.2.1 hq) hk
    fun l hl j hj => hs _ fun h => (C.facts1 h).2.2.2 l hl j hj (BarFix.self _)

/-- A byte of the claim's rows is off its stack, its lines and its cell. -/
theorem Cx.w_off (C : Cx D x k ka kf kr kl N0 c m0 γ d) (hq : x.W c q) : ¬ scratchRet m0 D.S q ∧
    ¬ InWords (γ.tok c.worker) q ∧ ¬ InRange (cellOf D c) scratchCellBytes q := by
  obtain ⟨h1, -, h3, -, -, h6⟩ := C.at_.out hq
  exact ⟨fun h => h1 (C.loc h), fun h => h3 (C.hands _ h), h6 _ C.co.2.2⟩

/-! ## A walk's regions -/

/-- A part of a region that the claims share. -/
theorem Cx.ro_sub (C : Cx D x k ka kf kr kl N0 c m0 γ d) {p : BitVec 64 × Nat} (hp : p ∈ x.rs) {o n : Nat}
    (h0 : 0 < n) (hn : o + n ≤ p.2) : RoReg D x c m0 γ d (p.1 + BitVec.ofNat 64 o, n) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := C.region hp
  have h2' : p.1.toNat + p.2 ≤ 2 ^ 64 := h2
  have hin : ∀ q, InRange (p.1 + BitVec.ofNat 64 o) n q → InRange p.1 p.2 q := fun q hq =>
    ProverX64V3Clmul.Ntt.GatheredRun.part_in hn hq
  refine ⟨fun t ht => LocalJob.mapped_at h1 (hin _ (ProverAsm.Runtime.inRange_ofLt ht)), ?_, h0,
    fun q hq => h3 q (hin q hq), fun q hq => rd_lift (rd_region hp (hin q hq))⟩
  show (p.1 + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem Cx.ro (C : Cx D x k ka kf kr kl N0 c m0 γ d) {p : BitVec 64 × Nat} (hp : p ∈ x.rs) (h0 : 0 < p.2) :
    RoReg D x c m0 γ d p := by
  have h := C.ro_sub hp h0 (o := 0) (n := p.2) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

theorem Cx.ro_got (C : Cx D x k ka kf kr kl N0 c m0 γ d) : RoReg D x c m0 γ d (gotAddr "memcpy", 8) ∧
    WordAt d (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 (Kraken.label! "memcpy").toBitVec.toNat := by
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C.ghost.1.2.2.1 _ hgm
  refine ⟨⟨g1.1, g2, show 0 < 8 by decide, fun q hq hj => ?_, fun q hq => .inl (.inr ⟨"memcpy", by decide, hq⟩)⟩, ?_⟩
  · refine (C.facts (jWr_stk hj)).2.2.2 _ hgm _ hq ?_
    rw [BarFix.at_off]
    exact BarFix.self q
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact g1

theorem Cx.ro_cell (C : Cx D x k ka kf kr kl N0 c m0 γ d) : RoReg D x c m0 γ d (cellOf D c, scratchCellBytes) :=
  ⟨C.cell_map, C.cell_nw, show 0 < scratchCellBytes by decide, fun _ hq => C.cell_stk hq, fun _ hq =>
      rd1_wr (wr_lift (jWr_cell hq))⟩

/-- **A region of the claim's stack**, the first one of a walk. -/
@[expose] def StkReg (D : Disp) (m0 : MachineData) (d : DataMem) (p : BitVec 64 × Nat) : Prop :=
  (Mapped d p.1 p.2 ∧ NoWrap p.1 p.2) ∧ 0 < p.2 ∧ ∀ q, InRange p.1 p.2 q → scratchRet m0 D.S q

theorem Cx.stk_fr (C : Cx D x k ka kf kr kl N0 c m0 γ d) : StkReg D m0 d (fr m0 0, 328) :=
  ⟨C.frame_reg, show 0 < 328 by decide, fun _ hq => C.frame_stk hq⟩

/-- **The environment of a walk** that writes the first region only. -/
theorem wf_ro {m : MachineData} {b : BitVec 64 × Nat} (hb : StkReg D m0 m.dmem b) {rs : List (BitVec 64 × Nat)}
    (h : ∀ p ∈ rs, RoReg D x c m0 γ m.dmem p) {ro : List Nat} (hro : ∀ r, 0 < r → r ≤ rs.length → r ∈ ro)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (wenv m (b :: rs) ro vars ret).WFRo :=
  wenv_wf1 (fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hb.1) fun hp => ⟨(h p hp).map, (h p hp).nw⟩) hro
    fun p hp => apart_of hb.2.1 (h p hp).pos fun q h1 h2 => (h p hp).off q h2 (hb.2.2 q h1)

theorem rd_ro {b : BitVec 64 × Nat} (hb : StkReg D m0 d b) {rs : List (BitVec 64 × Nat)}
    (h : ∀ p ∈ rs, RoReg D x c m0 γ d p) : ∀ p ∈ b :: rs, ∀ q, InRange p.1 p.2 q → Rd1 D x c m0 γ q := fun p hp q hq =>
  (List.mem_cons.mp hp).elim (fun e => rd1_wr (wr1_stk (hb.2.2 q (e ▸ hq)))) fun hp => (h p hp).rd q hq

omit [Host] in
theorem wr_ro {b : BitVec 64 × Nat} (hb : StkReg D m0 d b) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    (hro : ∀ r, 0 < r → r ≤ rs.length → r ∈ ro) : ∀ (r : Nat) (p : BitVec 64 × Nat), (b :: rs)[r]? = some p → r ∉ ro →
      ∀ q, InRange p.1 p.2 q → Wr1 D x c m0 γ q := fun r p hp hr q hq => by
  have hl := (List.getElem?_eq_some_iff.mp hp).1
  rw [List.length_cons] at hl
  obtain rfl : r = 0 := Classical.byContradiction fun h => hr (hro r (by omega) (by omega))
  cases hp
  exact wr1_stk (hb.2.2 q hq)

/-- The claim's stack below its frame, for a callee. -/
theorem Cx.low (C : Cx D x k ka kf kr kl N0 c m0 γ d)
    (hq : InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q) : scratchRet m0 D.S q :=
  fr_low C.pre.stack (Nat.le_trans (by omega) C.at_.roomRt) hq

/-! ## `memcpy` -/

/-- **`memcpy` of `n` bytes** from the claim's lines to its rows. `n` can be 0. -/
theorem Cx.memcpy (C : Cx D x k ka kf kr kl N0 c m0 γ s.data.dmem) (hpc : s.pc = Kraken.label! "memcpy")
    (hsp : rspOf s.data = fr m0 0) (hdf : s.data.df = false) {a b : BitVec 64} {n : Nat} (hdi : reg s.data .rdi = a)
    (hsi : reg s.data .rsi = b) (hdx : (reg s.data .rdx).toNat = n) (hW : ∀ q, InRange a n q → x.W c q)
    (hS : ∀ i < n, InWords (γ.tok c.worker) (b + BitVec.ofNat 64 i)) (ha : NoWrap a n) (hb : NoWrap b n)
    (h1 : Apart a n b n) (h2 : Apart a n (fr m0 0) 8) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s2 => s2.pc = retOf s.data ∧
      rspOf s2.data = fr m0 8 ∧ s2.data.df = false ∧ (∀ r, calleeSaved r = true → reg s2.data r = reg s.data r) ∧
      Copied s.data.dmem s2.data.dmem a b n ∧ SameOutside s.data.dmem s2.data.dmem (fun q => InRange a n q ∨
        InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q) ∧ Kept s.data.dmem s2.data.dmem) s := by
  have h0 := C.pre.stack
  have hroom : D.rt.budget + 320 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  have hstkS : ∀ q, scratchRet s.data D.rt.budget q →
      InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q := fun q hq => by
    unfold scratchRet at hq
    rwa [hsp] at hq
  have hstk : ∀ q, scratchRet s.data D.rt.budget q → scratchRet m0 D.S q := fun q hq => C.low (hstkS q hq)
  have hsok : StackOk s.data D.rt.budget := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
    refine ⟨by rw [hsp, e0]; omega, by rw [hsp, e0]; omega, fun i hi => C.stk_map (C.low ?_)⟩
    rw [hsp]
    exact ProverAsm.Runtime.inRange_ofLt hi
  have smp : Mapped s.data.dmem b n := fun t ht => (C.facts (jWr_tok (hS t ht))).2.1
  have hpre : MemcpyPre s.data ∧ StackOk s.data D.rt.budget ∧ CallRule s.data ∧
      (∀ p, InRange (reg s.data .rsi) (reg s.data .rdx).toNat p ∨ scratchRet s.data D.rt.budget p →
        Rd1 D x c m0 γ p) ∧
      ∀ p, InRange (reg s.data .rdi) (reg s.data .rdx).toNat p ∨ scratchRet s.data D.rt.budget p →
        Wr1 D x c m0 γ p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok, .of_sub C.pre.align (hsp.trans (fr_zero m0)) (by decide) hdf,
      fun p hp => ?_, fun p hp => ?_⟩
    · show Mapped s.data.dmem (reg s.data .rdi) (reg s.data .rdx).toNat
      rw [hdi, hdx]
      exact fun t ht => (C.facts1 (.inl (hW _ (ProverAsm.Runtime.inRange_ofLt ht)))).2.1
    · show Mapped s.data.dmem (reg s.data .rsi) (reg s.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s.data .rdi) (reg s.data .rdx).toNat
      rwa [hdi, hdx]
    · show NoWrap (reg s.data .rsi) (reg s.data .rdx).toNat
      rwa [hsi, hdx]
    · show Apart (reg s.data .rdi) (reg s.data .rdx).toNat (reg s.data .rsi) (reg s.data .rdx).toNat
      rwa [hdi, hsi, hdx]
    · show Apart (reg s.data .rdi) (reg s.data .rdx).toNat (rspOf s.data) 8
      rwa [hdi, hdx, hsp]
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        have h := hS _ hp
        rw [BarFix.at_off] at h
        exact rd1_wr (wr1_tok h)
      · exact rd1_wr (wr1_stk (hstk p hp))
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact .inl (hW p hp)
      · exact wr1_stk (hstk p hp)
  have hcall := X64.memcpyR_claim (Rd := Rd1 D x c m0 γ) (Wr := Wr1 D x c m0 γ) (Nat.le_refl D.rt.budget) s.data hpre
  have es : (⟨s.data, Kraken.label! "memcpy"⟩ : MachineState) = s := by
    show _ = (⟨s.data, s.pc⟩ : MachineState)
    rw [hpc]
  rw [es] at hcall
  refine Eventually.monoR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun t ht h' => (C.w_off (hW _ (ProverAsm.Runtime.inRange_ofLt ht))).1 (hstk _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  refine ⟨hpc2, ?_, hdf2, hsv, hcp, hso.mono fun q hq => hq.imp_right fun h => hstkS q (BarFix.toRet h), hk2⟩
  rw [hsp2, hsp]
  exact fr_add m0 0 8

/-! ## The second part of a line -/

omit [Host] in
/-- A part of a line, as a region. -/
theorem part_nw {a : BitVec 64} (ha : a.toNat + 64 ≤ 2 ^ 64) {e : Nat} (he : e ≤ 64) :
    ((a + BitVec.ofNat 64 e).toNat = a.toNat + e ∨ e = 64 ∧ (a + BitVec.ofNat 64 e).toNat = 0) ∧
      NoWrap (a + BitVec.ofNat 64 e) (64 - e) := by
  have e1 : (a + BitVec.ofNat 64 e).toNat = (a.toNat + e) % 2 ^ 64 := by
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]
  have h : (a + BitVec.ofNat 64 e).toNat = a.toNat + e ∨ e = 64 ∧ (a + BitVec.ofNat 64 e).toNat = 0 := by
    rw [e1]
    omega
  exact ⟨h, by unfold NoWrap; omega⟩

/-- **From a line's first `memcpy` to the second one's return.** `row` is the row's number in its coset. -/
theorem line_run (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) {j : Nat} (hj : j < 8)
    (hpc : st.pc = Host.addrOf (k + (lineW j).mid)) {a b base pos : BitVec 64} {row : Nat}
    (H : Half j m0 a b base pos st.data) (hr : WordAt st.data.dmem (fr m0 264) 8 (BitVec.ofNat 64 row).toNat)
    (h8 : a.toNat % 8 = 0) (ha : a.toNat + 64 ≤ 2 ^ 64) (hb : b.toNat + 64 ≤ 2 ^ 64)
    (hW : ∀ q, InRange a 64 q → x.W c q) (hS : ∀ i < 64, InWords (γ.tok c.worker) (b + BitVec.ofNat 64 i)) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s =>
      s.pc = Host.addrOf (k + (lineW j).ret) ∧ Full D j m0 a b base pos row st.data.dmem s.data) st := by
  obtain ⟨h, hh, hh8, hal⟩ := headOf_lt a h8
  obtain ⟨v1, v2, v3⟩ := part_vals h hh
  have hroom : D.rt.budget + 320 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  -- the lines, the frame and the lines of the scratch are apart
  have ab : Apart a 64 b 64 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun t ht h' =>
    (C.w_off (hW _ h')).2.1 (hS t ht)
  have af : Apart (fr m0 0) 328 a 64 := C.frame_apart (by decide) fun q hq => (C.w_off (hW q hq)).1
  have bf : Apart (fr m0 0) 328 b 64 := C.frame_apart (by decide) fun q hq => C.tok_stk (by
    have h := hS _ hq
    rwa [BarFix.at_off] at h)
  have bn : ∀ i < 64, ¬ InRange a 64 (b + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 D.S (b + BitVec.ofNat 64 i) :=
      fun i hi =>
    ⟨fun h' => (C.w_off (hW _ h')).2.1 (hS i hi), C.tok_stk (hS i hi)⟩
  -- the bytes that the code has moved at the call, and the ones that are left
  obtain ⟨e, he⟩ : ∃ e, e = if h = 0 then 64 else 8 * h := ⟨_, rfl⟩
  have he64 : e ≤ 64 := by rw [he]; split <;> omega
  -- the call, and what it leaves
  have tail : ∀ s1 : MachineState, s1.pc = Kraken.label! "memcpy" → retOf s1.data = Host.addrOf (k + (lineW j).ret) →
      rspOf s1.data = fr m0 0 → s1.data.df = false → reg s1.data .rdi = a + BitVec.ofNat 64 e →
      reg s1.data .rsi = b + BitVec.ofNat 64 e → (reg s1.data .rdx).toNat = 64 - e →
      (j ≠ 7 → reg s1.data .rbx = (Kraken.label! "memcpy").toBitVec ∧ reg s1.data .rbp = base ∧
        reg s1.data .r12 = pos) → (j = 7 → reg s1.data .rbx = BitVec.ofNat 64 (row + 1)) →
      Copied st.data.dmem s1.data.dmem a b e → Kept st.data.dmem s1.data.dmem →
      SameOutside st.data.dmem s1.data.dmem (fun q => InRange a 64 q ∨ scratchRet m0 D.S q) →
      (∀ o, 8 ≤ o → o < 328 → s1.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o)) →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s =>
        s.pc = Host.addrOf (k + (lineW j).ret) ∧ Full D j m0 a b base pos row st.data.dmem s.data) s1 := by
    intro s1 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
    have C1 := C.move1 t11 (t12.mono fun q hq => hq.elim (fun hq => .inl (hW q hq)) wr1_stk)
    obtain ⟨a1, a2⟩ := part_nw ha he64
    obtain ⟨b1, b2⟩ := part_nw hb he64
    have sub : ∀ q, InRange (a + BitVec.ofNat 64 e) (64 - e) q → InRange a 64 q := fun q hq =>
      ProverX64V3Clmul.Ntt.GatheredRun.part_in (by omega) hq
    refine (C1.memcpy t1 t3 t4 t5 t6 t7 (fun q hq => hW q (sub q hq)) (fun i hi => ?_) a2 b2 ?_ ?_).monoR ?_
    · rw [ProverAsm.Runtime.add_ofNat_add]
      exact hS _ (by omega)
    · unfold Apart at ab ⊢
      omega
    · unfold Apart at af ⊢
      omega
    · rintro s2 ⟨u1, u2, u3, u4, u5, u6, u7⟩
      have fk : ∀ o, 8 ≤ o → o < 328 → s2.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o o1 o2 =>
        (u6 _ fun h' => h'.elim (fun h' => (C.w_off (hW _ (sub _ h'))).1 (C.fr_stk o2))
          (fr_off_low C.pre.stack hroom o1 o2)).trans (t13 o o1 o2)
      refine ⟨u1.trans t2, u2, u3, fun h' => ?_, fun h' => (u4 _ rfl).trans (t9 h'), fun i hi => ?_,
        fun q hq => u7 q (t11 q hq), fun q hq => ?_, fk⟩
      · obtain ⟨w1, w2, w3⟩ := t8 h'
        exact ⟨(u4 _ rfl).trans w1, (u4 _ rfl).trans w2, (u4 _ rfl).trans w3⟩
      · by_cases hie : i < e
        · refine (u6 _ fun h' => ?_).trans (t10 i hie)
          rcases h' with h' | h'
          · rcases a1 with a1 | ⟨a1, -⟩
            · rw [NativeRustcX64.Sym.inRange_iff (by rw [a1]; omega), a1, toNat_add_ofNat _ _ (by omega)] at h'
              omega
            · rw [a1] at h'
              exact Nat.not_lt_zero _ h'
          · exact (C.w_off (hW _ (ProverAsm.Runtime.inRange_ofLt hi))).1 (C.low h')
        · have h' := u5 (i - e) (by omega)
          rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add, show e + (i - e) = i by omega] at h'
          refine h'.trans (t12 _ fun h' => h'.elim (bn i hi).1 (bn i hi).2)
      · exact (u6 q fun h' => hq (h'.imp (sub q) C.low)).trans (t12 q hq)
  -- the first walk
  have hg := C.ro_got
  have hrs : ∀ p ∈ [(gotAddr "memcpy", 8)], RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact hg.1
  have hro : ∀ r, 0 < r → r ≤ [(gotAddr "memcpy", 8)].length → r ∈ [1] := fun r h1 h2 => by
    rw [List.mem_singleton]
    simp only [List.length_cons, List.length_nil] at h2
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 328), (gotAddr "memcpy", 8)] [1] (fun _ => 0)
    (Host.addrOf (k + (lineW j).ret)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_fr hrs hro
  have hv : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 328) := by rw [hE]; rfl
  have r0 : (Sym.ptr 0 0).eval E = fr m0 0 := by
    rw [hE]
    exact (ofInt_zero _).symm
  have r8 : (Sym.ptr 0 8).eval E = fr m0 8 := by
    rw [hE]
    exact fr_add m0 0 8
  have lg : E.load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    rw [hE]
    exact load_addr hg.2
  have lr : E.load 0 264 8 = BitVec.ofNat 64 row := by
    rw [hE]
    refine load_addr ?_
    show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 264) 8 _
    rw [fr_add]
    exact hr
  have hm : Match E sM st.data := by
    rw [hE]
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, trivial⟩ ⟨rfl, trivial⟩ trivial
        trivial
  have hfull : (fullV (lineW j)).eval E = BitVec.ofNat 64 (if h = 0 then 64 else 0) := by
    show BinOp.apply .and .W64 (E.regs (lineW j).r) (BitVec.ofNat 64 64) = _
    rw [hv, H.r, hh8, v1]
  have hcnt : ∀ {E' : Env}, E'.regs (lineW j).r = BitVec.ofNat 64 (64 - 8 * h) →
      ((Sym.bin .and .W32 (.reg (lineW j).r) (.lit 56)).eval E').toNat = 64 - e := fun {E'} hr' => by
    show (BinOp.apply .and .W32 (E'.regs (lineW j).r) (BitVec.ofNat 64 56)).toNat = _
    rw [hr', v3, he]
    split
    · rfl
    · exact toNat_ofNat_lt (by omega)
  have hsum : ∀ {E' : Env} {f : Sym} {r : Reg64} {w : BitVec 64}, f.eval E' =
      BitVec.ofNat 64 (if h = 0 then 64 else 0) →
      E'.regs (lineW j).h = BitVec.ofNat 64 (8 * h) → E'.regs r = w →
      (Sym.bin .add .W64 (.bin .or .W64 f (.reg (lineW j).h)) (.reg r)).eval E' = w + BitVec.ofNat 64 e := by
    intro E' f r w h1 h2 h3
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (f.eval E') (E'.regs (lineW j).h)) (E'.regs r) = _
    rw [h1, h2, h3, v2, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, he]
  obtain ⟨S0, S1, hw, ⟨a1, a2⟩, a3, a4⟩ := wM_ok hj
  have hbr : ∀ b', (SBool.cmp .eq .W64 (fullV (lineW j)) (.lit 0)).eval E = b' → (b' = true ↔ h ≠ 0) := by
    rintro b' rfl
    show (low .W64 ((fullV (lineW j)).eval E) == low .W64 (BitVec.ofNat 64 0)) = true ↔ _
    rw [hfull]
    by_cases h0 : h = 0
    · rw [ite_eq_left h0]
      exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h0 h'⟩
    · rw [ite_eq_right h0]
      exact ⟨fun _ => h0, fun _ => by decide⟩
  subst hE
  refine Eventually.bindR (toRun (go C.at_.code hw hwf ⟨rfl, trivial, trivial⟩ (rd_ro C.stk_fr hrs) (wr_ro C.stk_fr hro)
    hpc hm (R := fun s => (h ≠ 0 ∧ Match (wenv st.data [(fr m0 0, 328), (gotAddr "memcpy", 8)] [1] (fun _ => 0)
      (Host.addrOf (k + (lineW j).ret)).toBitVec) S0 s.data ∧ s.pc = Kraken.label! "memcpy" ∧
      retOf s.data = Host.addrOf (k + (lineW j).ret)) ∨ (h = 0 ∧ Match (wenv st.data [(fr m0 0, 328),
        (gotAddr "memcpy", 8)] [1] (fun _ => 0) (Host.addrOf (k + (lineW j).ret)).toBitVec) S1 s.data ∧
        s.pc = Host.addrOf (k + (lineW j).str))) ⟨?_, ?_, trivial⟩)) fun s1 hs1 => ?_
  · rintro s ⟨hm', ⟨hc, -⟩, hpc'⟩
    refine .done _ (.inl ⟨(hbr _ hc).mp rfl, hm', hpc'.1.trans ?_, hpc'.2⟩)
    show Int64.ofBitVec (Env.load _ 1 0 8) = _
    rw [lg]
    exact Int64.ofBitVec_toBitVec _
  · rintro s ⟨hm', ⟨hc, -⟩, hpc'⟩
    refine .done _ (.inr ⟨Classical.byContradiction fun h' => ?_, hm', hpc'⟩)
    exact Bool.false_ne_true ((hbr _ hc).mpr h')
  rcases hs1 with ⟨hne, hm', hpc1, hret⟩ | ⟨h0, hm', hpc1⟩
  · -- no line to stream
    obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm' hwf hb0 a1
    have he' : e = headOf a := by rw [he, ite_eq_right hne, hh8]
    have rg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ callRs (lineW j) (fullV (lineW j)) ++ keepL j 1 →
        reg s1.data r = v.eval _ := fun hin => regs_get hm' a2 hin
    refine tail s1 hpc1 hret ((rg (r := .rsp) (v := .ptr 0 0) (by simp [callRs])).trans r0) (hm'.df.trans H.df)
      ((rg (r := .rdi) (by simp [callRs])).trans (hsum hfull ((hv _).trans (by rw [H.h, hh8])) ((hv _).trans H.d)))
      ((rg (r := .rsi) (by simp [callRs])).trans (hsum hfull ((hv _).trans (by rw [H.h, hh8])) ((hv _).trans H.s)))
      ((congrArg BitVec.toNat (rg (r := .rdx) (v := .bin .and .W32 (.reg (lineW j).r) (.lit 56))
          (by simp [callRs]))).trans (hcnt ((hv _).trans (by rw [H.r, hh8]))))
      (fun h7 => ⟨(rg (r := .rbx) (v := .load 1 0 8) (by simp [keepL, h7])).trans lg,
        (rg (r := .rbp) (v := .reg .rbp) (by simp [keepL, h7])).trans ((hv _).trans (H.keep h7).1),
        (rg (r := .r12) (v := .reg .r12) (by simp [keepL, h7])).trans ((hv _).trans (H.keep h7).2)⟩)
      (fun h7 => (rg (r := .rbx) (v := .bin .add .W64 (.load 0 264 8) (.lit 1)) (by simp [keepL, h7])).trans ?_)
      (fun i hi => ?_) u1 (fun q hq => u2 q fun h' => hq (.inr (C.frame_stk h'))) fun o o1 o2 => ?_
    · show BinOp.apply .add .W64 (Env.load _ 0 264 8) (BitVec.ofNat 64 1) = _
      rw [lr, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
    · refine (u2 _ fun h' => ?_).trans (H.copied i (by omega))
      exact (C.w_off (hW _ (ProverAsm.Runtime.inRange_ofLt (by omega)))).1 (C.frame_stk h')
    · have h' := u4 o o2 (by omega) fun w hw => absurd hw List.not_mem_nil
      rwa [fr_add, Nat.zero_add] at h'
  · -- the streamed line
    have hd1 : ∀ q, s1.data.dmem.get? q = st.data.dmem.get? q := same_leaf hm' hwf a3
    have he' : e = 64 := by rw [he, ite_eq_left h0]
    have hk1 : Kept st.data.dmem s1.data.dmem := fun q hq => by rw [hd1]; exact hq
    have C1 := C.move hk1 fun q _ => hd1 q
    have hg1 := C1.ro_got
    have rg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ ([(.rsp, .ptr 0 8), (.rax, fullV (lineW j)),
        ((lineW j).d, .reg (lineW j).d), ((lineW j).h, .reg (lineW j).h), ((lineW j).s, .reg (lineW j).s),
        ((lineW j).r, .reg (lineW j).r)] : List (Reg64 × Sym)) ++ keepM j →
        reg s1.data r = v.eval _ := fun hin => regs_get hm' a4 hin
    have g1 : reg s1.data (lineW j).d = a :=
      (rg (r := (lineW j).d) (v := .reg (lineW j).d) (by simp)).trans ((hv _).trans H.d)
    have g2 : reg s1.data (lineW j).h = BitVec.ofNat 64 (8 * h) :=
      (rg (r := (lineW j).h) (v := .reg (lineW j).h) (by simp)).trans ((hv _).trans (by rw [H.h, hh8]))
    have g3 : reg s1.data (lineW j).s = b :=
      (rg (r := (lineW j).s) (v := .reg (lineW j).s) (by simp)).trans ((hv _).trans H.s)
    have g4 : reg s1.data (lineW j).r = BitVec.ofNat 64 (64 - 8 * h) :=
      (rg (r := (lineW j).r) (v := .reg (lineW j).r) (by simp)).trans ((hv _).trans (by rw [H.r, hh8]))
    have g5 : reg s1.data .rax = BitVec.ofNat 64 (if h = 0 then 64 else 0) :=
      (rg (r := .rax) (v := fullV (lineW j)) (by simp)).trans hfull
    have g6 : rspOf s1.data = fr m0 8 := (rg (r := .rsp) (v := .ptr 0 8) (by simp)).trans r8
    have g7 : j ≠ 7 → reg s1.data .rbp = base ∧ reg s1.data .r12 = pos := fun h7 =>
      ⟨(rg (r := .rbp) (v := .reg .rbp) (by simp [keepM, h7])).trans ((hv _).trans (H.keep h7).1),
        (rg (r := .r12) (v := .reg .r12) (by simp [keepM, h7])).trans ((hv _).trans (H.keep h7).2)⟩
    have g8 : s1.data.df = false := hm'.df.trans H.df
    clear rg hbr hsum hcnt
    obtain ⟨F, hF⟩ : ∃ F, F = wenv s1.data [(fr m0 0, 328), (a, 64), (b, 64), (gotAddr "memcpy", 8)] [2, 3]
      (fun _ => 0) (Host.addrOf (k + (lineW j).ret)).toBitVec := ⟨_, rfl⟩
    have amap : Mapped s1.data.dmem a 64 := fun t ht =>
      (C1.facts1 (.inl (hW _ (ProverAsm.Runtime.inRange_ofLt ht)))).2.1
    have bmap : Mapped s1.data.dmem b 64 := fun t ht => (C1.facts (jWr_tok (hS t ht))).2.1
    have gf : Apart (fr m0 0) 328 (gotAddr "memcpy") 8 := C.frame_apart (by decide) hg.1.off
    have ag : Apart a 64 (gotAddr "memcpy") 8 := apart_of (by decide) (by decide) fun q h1 h2 =>
      (C.at_.out (hW q h1)).2.2.2.2.1 (.inr ⟨"memcpy", by decide, h2⟩)
    have hwf2 : F.WFRo := by
      rw [hF]
      refine Env.wf_of_ro ⟨C1.frame_reg, ⟨amap, by unfold NoWrap; omega⟩, ⟨bmap, by unfold NoWrap; omega⟩,
        ⟨hg1.1.map, hg1.1.nw⟩, trivial⟩ fun r r' y y' m m' hr' hne h1 h2 => ?_
      have h3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
      have h3' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
      have h4 : r = 0 ∨ r = 1 := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with e' | e' | e' | e'
        · exact .inl e'
        · exact .inr e'
        · exact absurd (by rw [e']; simp [wenv]) hr'
        · exact absurd (by rw [e']; simp [wenv]) hr'
      rcases h4 with rfl | rfl
      · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h1 <;> cases h2
        · exact af
        · exact bf
        · exact gf
      · rcases (show r' = 0 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h1 <;> cases h2
        · unfold Apart at af ⊢
          omega
        · exact ab
        · exact ag
    have fv : ∀ r, F.regs r = reg s1.data r := fun r => by rw [hF]; rfl
    have fb0 : F.regions[0]? = some (fr m0 0, 328) := by rw [hF]; rfl
    have fb1 : F.regions[1]? = some (a, 64) := by rw [hF]; rfl
    have fE0 : F.mem0 = s1.data.dmem := by rw [hF]; rfl
    have fdE : F.df = s1.data.df := by rw [hF]; rfl
    have g2' : reg s1.data (lineW j).h = 0#64 := by rw [g2, h0]
    have la : (lineW j).a.eval F = a := by
      rcases lineW_a hj with e' | e' <;> rw [e']
      · show BinOp.apply .add .W64 (F.regs _) (F.regs _) = _
        rw [fv, fv, g1, g2', ProverX64V3Clmul.Trace.add_apply, BitVec.add_zero]
      · show BinOp.apply .add .W64 (F.regs _) (F.regs _) = _
        rw [fv, fv, g1, g2', ProverX64V3Clmul.Trace.add_apply, BitVec.zero_add]
    have hm2 : Match F (sN (lineW j).h (lineW j).s (lineW j).a) s1.data := by
      have l2 : (Sym.bin .add .W64 (.reg (lineW j).s) (.reg (lineW j).h)).eval F = b := by
        show BinOp.apply .add .W64 (F.regs _) (F.regs _) = _
        rw [fv, fv, g3, g2', ProverX64V3Clmul.Trace.add_apply, BitVec.add_zero]
      have l3 : (Sym.bin .add .W64 (.lit 32) (lineW j).a).eval F = a + BitVec.ofInt 64 32 := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 32) ((lineW j).a.eval F) = _
        rw [la, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]
        rfl
      have l4 : (Sym.bin .add .W64 (.reg (lineW j).s) (.bin .add .W64 (.reg (lineW j).h) (.lit 32))).eval F =
          b + BitVec.ofInt 64 32 := by
        show BinOp.apply .add .W64 (F.regs _) (BinOp.apply .add .W64 (F.regs _) (BitVec.ofNat 64 32)) = _
        rw [fv, fv, g3, g2', ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, BitVec.zero_add]
        rfl
      have l1 := la
      rw [hF] at l1 l2 l3 l4 ⊢
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨g6.trans (fr_add m0 0 8).symm, trivial⟩ ⟨rfl, trivial⟩
        ⟨?_, trivial⟩ ⟨l1.trans (ofInt_zero _), l3, l2.trans (ofInt_zero _), l4, trivial⟩
      show (BinOp.apply .and .W64 (a + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ProverX64V3Clmul.Ntt.Transpose.and31 (by omega)]
      exact Nat.one_pos
    have lg2 : F.load 3 0 8 = (Kraken.label! "memcpy").toBitVec := by
      rw [hF]
      exact load_addr hg1.2
    have lr2 : F.load 0 264 8 = BitVec.ofNat 64 row := by
      rw [hF]
      refine load_addr ?_
      show WordAt s1.data.dmem (fr m0 0 + BitVec.ofNat 64 264) 8 _
      rw [fr_add]
      exact hr.of_agree fun i _ => hd1 _
    obtain ⟨S2, hw2, ok, a6⟩ := wN_ok hj
    simp only [streamOk, Bool.and_eq_true] at ok
    obtain ⟨⟨o1, o2⟩, o3⟩ := ok
    have r02 : (Sym.ptr 0 0).eval F = fr m0 0 := by
      rw [hF]
      exact (ofInt_zero _).symm
    have fRd : ∀ p ∈ [(fr m0 0, 328), (a, 64), (b, 64), (gotAddr "memcpy", 8)], ∀ q, InRange p.1 p.2 q →
        Rd1 D x c m0 γ q := fun p hp q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact rd1_wr (wr1_stk (C.frame_stk hq))
      · exact rd1_wr (.inl (hW q hq))
      · have h' := hS _ hq
        rw [BarFix.at_off] at h'
        exact rd1_wr (wr1_tok h')
      · exact hg.1.rd q hq
    have fWr : ∀ (r : Nat) (p : BitVec 64 × Nat), [(fr m0 0, 328), (a, 64), (b, 64), (gotAddr "memcpy", 8)][r]? =
        some p →
        r ∉ [2, 3] → ∀ q, InRange p.1 p.2 q → Wr1 D x c m0 γ q := fun r p hp hr' q hq => by
      rcases r with _ | _ | _ | _ | r
      · cases hp
        exact wr1_stk (C.frame_stk hq)
      · cases hp
        exact .inl (hW q hq)
      · exact absurd (by simp) hr'
      · exact absurd (by simp) hr'
      · simp at hp
    refine Eventually.bindR (toRun (P := fun s => Match F S2 s.data ∧ s.pc = Kraken.label! "memcpy" ∧
      retOf s.data = Host.addrOf (k + (lineW j).ret)) (by
        subst hF
        refine go C.at_.code hw2 hwf2 ⟨rfl, trivial⟩ fRd fWr hpc1 hm2 ⟨?_, trivial⟩
        rintro s ⟨hm3, -, hpc3⟩
        refine .done _ ⟨hm3, hpc3.1.trans ?_, hpc3.2⟩
        show Int64.ofBitVec (Env.load _ 3 0 8) = _
        rw [lg2]
        exact Int64.ofBitVec_toBitVec _)) fun s2 ⟨hm3, hpc3, hret3⟩ => ?_
    have rg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ callRs (lineW j) (.reg .rax) ++ keepL j 3 →
        reg s2.data r = v.eval F := fun hin => regs_get hm3 a6 hin
    have hsum : ∀ {r : Reg64} {w : BitVec 64}, reg s1.data r = w →
        (Sym.bin .add .W64 (.bin .or .W64 (.reg .rax) (.reg (lineW j).h)) (.reg r)).eval F =
          w + BitVec.ofNat 64 e := by
      intro r w h3
      show BinOp.apply .add .W64 (BinOp.apply .or .W64 (F.regs .rax) (F.regs (lineW j).h)) (F.regs r) = _
      rw [fv, fv, fv, g5, g2, h3, v2, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, he]
    have hk2 : Kept s1.data.dmem s2.data.dmem := by
      have h' := hm3.kept_ro hwf2
      rwa [fE0] at h'
    refine tail s2 hpc3 hret3 ((rg (r := .rsp) (v := .ptr 0 0) (by simp [callRs])).trans r02)
      (hm3.df.trans (fdE.trans g8)) ((rg (r := .rdi) (by simp [callRs])).trans (hsum g1))
      ((rg (r := .rsi) (by simp [callRs])).trans (hsum g3))
      ((congrArg BitVec.toNat (rg (r := .rdx) (v := .bin .and .W32 (.reg (lineW j).r) (.lit 56))
          (by simp [callRs]))).trans ?_)
      (fun h7 => ⟨(rg (r := .rbx) (v := .load 3 0 8) (by simp [keepL, h7])).trans lg2,
        (rg (r := .rbp) (v := .reg .rbp) (by simp [keepL, h7])).trans ((fv _).trans (g7 h7).1),
        (rg (r := .r12) (v := .reg .r12) (by simp [keepL, h7])).trans ((fv _).trans (g7 h7).2)⟩)
      (fun h7 => (rg (r := .rbx) (v := .bin .add .W64 (.load 0 264 8) (.lit 1)) (by simp [keepL, h7])).trans ?_)
      (fun i hi => ?_) (fun q hq => hk2 q (hk1 q hq)) (fun q hq => ?_) fun o o1' o2' => ?_
    · show (BinOp.apply .and .W32 (F.regs (lineW j).r) (BitVec.ofNat 64 56)).toNat = _
      rw [fv, g4, v3, ite_eq_left h0, he']
      rfl
    · show BinOp.apply .add .W64 (F.load 0 264 8) (BitVec.ofNat 64 1) = _
      rw [lr2, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
    · -- the line's bytes
      have hi : i < 64 := by omega
      have h' := hm3.mem 1 a 64 fb1 i hi
      unfold memByte at h'
      have hwr := ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp o1 (i / 8) (List.mem_range.mpr (by omega)))
        (i % 8) (by omega)
      rw [show 8 * (i / 8) + i % 8 = i by omega] at hwr
      rw [hwr] at h'
      have h2 : s2.data.dmem.get? (a + BitVec.ofNat 64 i) =
          some (Sym.byteOf (F.load 2 (8 * (i / 8) : Nat) 8) (i % 8)) :=
        h'
      rw [byteOf_load (by omega) (by decide), show 8 * (i / 8) + i % 8 = i by omega] at h2
      have fb2 : F.base 2 = b := by rw [hF]; rfl
      rw [fb2, fE0] at h2
      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (bmap i hi)
      rw [h2, ← hd1, hv']
      rfl
    · refine ((ProverX64V3Clmul.Trace.get?_of_unwritten (q := q) hm3 hwf2 o2 fun r hr' y sz hb' hin => hq ?_).trans
        (by rw [fE0])).trans (hd1 q)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [fb0] at hb'
        cases hb'
        exact .inr (C.frame_stk hin)
      · rw [fb1] at hb'
        cases hb'
        exact .inl hin
    · have h' := keep_byte hm3 fb0 o3 o2' fun ab hab => by
        rw [List.mem_singleton.mp hab]
        simp only
        omega
      rw [fr_add, Nat.zero_add, fE0] at h'
      exact h'.trans (hd1 _)

end

end

#guard_axioms Cx.memcpy
#guard_axioms line_run

end ProverX64V3Clmul.Ntt.Rebuild
