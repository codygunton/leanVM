module

public import ProverAsm.Runtime.X64.Eprint.FmtTo
public import ProverAsm.Runtime.X64.Fmt.NumCode
import all ProverAsm.Runtime.X64.Fmt.Num
import all ProverAsm.Runtime.X64.Eprint.NumToWalks
import ProverAsm.Heavy

/-!
# `<usize as Display>::fmt` for the writer of `stderr`

The function writes the number's digits on its stack and calls `Formatter::pad_integral` with them. `usizeArg` is a `usize` as an argument of a
message, and `usize_argSpec` its contract, from the one of `pad_integral` (`PadIntPre`). The digits' values are not said.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverAsm.Runtime.X64.Fmt.Disp (padIntSym)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- `<usize as Display>::fmt`. -/
def usizeFmtLabel : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"

/-- **The `usize` at `p` as an argument.** The function reads it and the table of the pairs of digits. -/
def usizeArg [Kraken.Labels] (p : BitVec 64) : Arg where
  val := p
  fn := usizeFmtLabel
  foot q := InRange p 8 q ∨ InRange (addrOf fmtDigitsLabel) 200 q
  Is d := (Mapped d p 8 ∧ NoWrap p 8) ∧ Mapped d (addrOf fmtDigitsLabel) 200 ∧ NoWrap (addrOf fmtDigitsLabel) 200
  frame d d' h hf := by
    refine ⟨⟨fun i hi ↦ ?_, h.1.2⟩, fun i hi ↦ ?_, h.2.2⟩
    · rw [hf _ (.inl (inRange_at h.1.2 hi))]
      exact h.1.1 i hi
    · rw [hf _ (.inr (inRange_at h.2.2 hi))]
      exact h.2.1 i hi

/-- **The entry of `Formatter::pad_integral`** for a number that is not negative, with no prefix: the `Formatter` at RDI, the digits at R8,
R9 bytes. -/
def PadIntPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (top : Nat) (m : MachineData) : Prop :=
  WriterAt rt S σ a m ∧ (rspOf m).toNat ≤ top ∧ FormatterAt σ S a m (reg m .rdi) ∧ reg m .rsi = 1#64 ∧ reg m .rcx = 0#64 ∧
    TextAt σ S a m (reg m .r8) (reg m .r9).toNat

end

namespace NumTo

open ProverX64V3Clmul.Runtime.FmtUsize (code jumpTargets)
open ProverAsm.Runtime.X64.Fmt.Num (fUsize usize_sem r_eval div_pair sub32 mul32 lit32 z16_eval iU_eval)

public section

/-- The words on the frame. -/
@[expose] def svs (m0 : MachineData) : List (Nat × BitVec 64) := [(32, reg m0 .rbx), (40, reg m0 .rbp), (48, (retOf m0).toBitVec)]

variable [Host] {rt : Runtime} {S Sa : Nat} {σ0 σ : RtState} {a e N : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The state in the function's body.** -/
structure Nu (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BitVec 64) (m0 : MachineData) (N : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  st : St 48 (svs m0) rt S σ0 a m0 σ m
  keep : KeepW a m0.dmem m.dmem
  rsp : reg m .rsp = base 48 m0 + 8#64
  rbp : reg m .rbp = base 48 m0 + 40#64
  rdi : reg m .rdi = addrOf fmtDigitsLabel
  rsi : reg m .rsi = reg m0 .rsi
  r8 : reg m .r8 = N
  rs : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg m r = reg m0 r

/-- The variables of a walk: the number and what is left of it. -/
@[expose] def vars (N v : BitVec 64) (j : Nat) : BitVec 64 := if j = 21 then v else N

omit [Host] in
private theorem svs_off [Kraken.Labels] : ∀ q ∈ svs m0, q.1 ≤ 48 ∧ 32 ≤ q.1 := fun q hq ↦ by
  simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp only <;> omega

omit [Host] in
private theorem i1_val [Kraken.Labels] {env : Env} : (i1.eval env).toNat < 100 ∧ (i2.eval env).toNat < 100 := by
  have hr := r_eval (env := env) usize_sem (env.vars 21).isLt
  have hr' : ((ProverAsm.Runtime.X64.Fmt.Num.rE fUsize).eval env).toNat < 10000 := by rw [hr]; exact Nat.mod_lt _ (by decide)
  have h1 : (i1.eval env).toNat = ((ProverAsm.Runtime.X64.Fmt.Num.rE fUsize).eval env).toNat / 100 := by
    show (BinOp.apply .shr .W32 (BinOp.apply .mul .W32 ((ProverAsm.Runtime.X64.Fmt.Num.rE fUsize).eval env) (BitVec.ofNat 64 5243))
      (BitVec.ofNat 64 19)).toNat = _
    rw [ProverAsm.Runtime.X64.Fmt.Num.shr32 _ (by decide), mul32, lit32 (by decide), ← div_pair hr']
    omega
  have h2 : ((Sym.bin .sub .W32 (ProverAsm.Runtime.X64.Fmt.Num.rE fUsize) (.bin .mul .W32 i1 (.lit 100))).eval env).toNat =
      ((ProverAsm.Runtime.X64.Fmt.Num.rE fUsize).eval env).toNat % 100 := by
    show (BinOp.apply .sub .W32 ((ProverAsm.Runtime.X64.Fmt.Num.rE fUsize).eval env) (BinOp.apply .mul .W32 (i1.eval env) (BitVec.ofNat 64 100))).toNat = _
    rw [sub32, mul32, h1, lit32 (by decide)]
    omega
  refine ⟨by rw [h1]; omega, ?_⟩
  rw [show i2 = ProverAsm.Runtime.X64.Fmt.Num.z16 _ from rfl, z16_eval (by rw [h2]; omega), h2]
  exact Nat.mod_lt _ (by decide)

omit [Host] in
private theorem okW_spec {φ : Leaf → Bool} {j : Nat} {o : Option (List Leaf)} (h : okW φ j o = true) :
    ∃ lv, o = some lv ∧ rets j lv = true ∧ (∀ lf ∈ lv, φ lf = true) ∧ lv.all (fun lf ↦ writesWithin lf.S (limS [(0, 32)] [])) = true := by
  cases o with
  | none => cases h
  | some lv =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h3 := List.all_eq_true.mp h2
    exact ⟨lv, rfl, h1, fun lf hl ↦ ((Bool.and_eq_true _ _).mp (h3 lf hl)).1, List.all_eq_true.mpr fun lf hl ↦ ((Bool.and_eq_true _ _).mp (h3 lf hl)).2⟩

section
variable (H : WriterBase rt S σ0 a m0) (hS : 48 ≤ S) (hd : TextAt σ0 S a m0 (addrOf fmtDigitsLabel) 200)
include H hS hd

/-- **A round of the loop**: four digits. -/
private theorem stepL (hp : NativeRustcX64.Placed code k) {j : Nat} (hj : j ∈ [20, 16, 12, 8, 4]) {v : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 14)) (h : Nu rt S σ0 a m0 N σ st.data) (hax : reg st.data .rax = BitVec.ofNat 64 j) (hcx : reg st.data .rcx = v)
    (h9 : reg st.data .r9 = 3777893186295716171#64) {R : MachineState → Prop}
    (cont : ∀ st' (w : BitVec 64), Nu rt S σ0 a m0 N σ st'.data → reg st'.data .rax = BitVec.ofNat 64 (j - 4) → w.toNat = v.toNat / 10000 →
      (st'.pc = Host.addrOf (k + 14) ∧ reg st'.data .rcx = w ∧ reg st'.data .r9 = 3777893186295716171#64 ∧ 9999999 < v.toNat ∨
        st'.pc = Host.addrOf (k + 35) ∧ reg st'.data .rdx = w ∧ v.toNat ≤ 9999999) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hw, hret, hok, hlim⟩ := okW_spec (ckL j hj)
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  refine H.walk (fl := [(0, 32)]) (ws := []) (rs := [(addrOf fmtDigitsLabel, 200)]) (wl := []) hS (by decide) h.st hp hw hpc (List.nil_sublist _)
    (fun r hr ↦ ?_) (vars N v) 0 hret nofun hlim rfl ⟨h.rsp, h.rbp, h.rdi.trans hz0, h.r8, hax, hcx, h9, trivial⟩ ⟨rfl, trivial⟩
    ⟨i1_val.1, i1_val.2, trivial⟩ trivial trivial fun lf hlf st1 h1 hs hr ↦ ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact WriterBase.read_text h.st.run (by decide) hd
  have hr' := hr (H.step_os hS (by decide) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep hS (by decide) h.st (List.nil_sublist _) hr' nofun
  have h2 := hok lf hlf
  simp only [okL, same, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := h2
  have hq : ((fUsize.qE).eval (envS 48 m0 [] [(addrOf fmtDigitsLabel, 200)] st.data (vars N v) (Host.addrOf (k + 0)).toBitVec)).toNat = v.toNat / 10000 :=
    usize_sem.q v.isLt
  have hN : Nu rt S σ0 a m0 N σ st1.data := ⟨H.step hS (by decide) h.st (List.nil_sublist _) hr' (h1.1.df.trans h.st.df) fun q hq ↦
    .inl ⟨hq, above (svs_off q hq).2, (svs_off q hq).1⟩, h.keep.trans hk, h1.1.regs .rsp _ g3, h1.1.regs .rbp _ g4,
    (h1.1.regs .rdi _ g6).trans hz0.symm, (h1.1.regs .rsi _ g2).trans h.rsi, h1.1.regs .r8 _ g5, fun r hr ↦ (h1.1.regs r _ (g1 r hr)).trans (h.rs r hr)⟩
  have hlc : ∀ b, lf.conds = [(fUsize.loopC, b)] → b = decide (9999999 < v.toNat) := fun b hb ↦ by
    have h3 := h1.2.1
    rw [hb] at h3
    exact h3.1.symm.trans (usize_sem.loop v.isLt)
  refine cont st1 _ hN (h1.1.regs .rax _ g7) hq ?_
  have hst := h1.2.2
  rcases g8 with ⟨⟨⟨g8, g9⟩, g10⟩, g11⟩ | ⟨⟨g8, g9⟩, g10⟩
  · refine .inl ⟨?_, h1.1.regs .rcx _ g10, h1.1.regs .r9 _ g11, of_decide_eq_true (hlc _ g8).symm⟩
    rw [g9] at hst
    exact hst
  · refine .inr ⟨?_, h1.1.regs .rdx _ g10, Nat.le_of_not_lt (of_decide_eq_false (hlc _ g8).symm)⟩
    rw [g9] at hst
    exact hst

omit H hS hd [Host] in
private theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ x ∈ l, P x
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hx => allOf_mem h.2 _ hx

omit H hS hd [Host] in
private theorem and15 [Kraken.Labels] {env : Env} {x : Sym} : ((Sym.bin .and .W32 x (.lit 15)).eval env).toNat < 16 := by
  show ((((x.eval env).setWidth 32 &&& (BitVec.ofNat 64 15).setWidth 32).setWidth 64 : BitVec 64)).toNat < 16
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show ((BitVec.ofNat 64 15).setWidth 32).toNat = 15 by decide]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- **After the loop**: at most three digits, and the call of `pad_integral`. -/
private theorem stepT (hp : NativeRustcX64.Placed code k) {j : Nat} (hj : j ∈ [20, 16, 12, 8, 4, 0]) {v : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 35)) (h : Nu rt S σ0 a m0 N σ st.data) (hax : reg st.data .rax = BitVec.ofNat 64 j) (hdx : reg st.data .rdx = v)
    (hv : v.toNat < 1000) (h0 : j = 0 → v.toNat = 0 ∧ N.toNat ≠ 0) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) (i : Nat), i ≤ 20 → st'.pc = Kraken.label! padIntSym → retOf st'.data = Host.addrOf (k + 70) → St 48 (svs m0) rt S σ0 a m0 σ st'.data →
      KeepW a m0.dmem st'.data.dmem → reg st'.data .rsp = base 48 m0 → reg st'.data .rdi = reg m0 .rsi → reg st'.data .rsi = 1#64 → reg st'.data .rcx = 0#64 →
      reg st'.data .r8 = base 48 m0 + BitVec.ofNat 64 (12 + i) → reg st'.data .r9 = BitVec.ofNat 64 (20 - i) → (∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st'.data r = reg m0 r) →
        Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hw, hret, hok, hlim⟩ := okW_spec (ckT j hj)
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  have hU : ∀ {env : Env}, env.vars 21 = v → (iU.eval env).toNat < 100 := fun {env} he ↦ by
    rw [show iU = ProverAsm.Runtime.X64.Fmt.Num.iUE fUsize from rfl, iU_eval usize_sem (by rw [he]; exact hv)]
    exact Nat.mod_lt _ (by decide)
  refine H.walk (fl := [(0, 32)]) (ws := []) (rs := [(addrOf fmtDigitsLabel, 200)]) (wl := []) hS (by decide) h.st hp hw hpc (List.nil_sublist _)
    (fun r hr ↦ ?_) (vars N v) 70 hret nofun hlim rfl ⟨h.rsp, h.rbp, h.rdi.trans hz0, h.r8, hax, hdx, trivial⟩ ⟨rfl, trivial⟩
    ⟨hU rfl, and15, and15, trivial⟩ trivial trivial fun lf hlf st1 h1 hs hr ↦ ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact WriterBase.read_text h.st.run (by decide) hd
  have hr' := hr (H.step_os hS (by decide) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep hS (by decide) h.st (List.nil_sublist _) hr' nofun
  have h2 := hok lf hlf
  simp only [okT, same, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h2
  have hst := h1.2.2
  rw [g2] at hst
  rcases g7 with ⟨i, hi, g8, g9⟩ | ⟨g8, c, hc, g9⟩
  · refine cont st1 i (by omega) hst.1 hst.2 (H.step hS (by decide) h.st (List.nil_sublist _) hr' (h1.1.df.trans h.st.df) fun q hq ↦
      .inl ⟨hq, above (svs_off q hq).2, (svs_off q hq).1⟩) (h.keep.trans hk) ((h1.1.regs .rsp _ g3).trans hz0.symm) ((h1.1.regs .rdi _ g4).trans h.rsi)
      (h1.1.regs .rsi _ g5) (h1.1.regs .rcx _ g6) ((h1.1.regs .r8 _ g8).trans ?_) (h1.1.regs .r9 _ g9) fun r hr ↦ (h1.1.regs r _ (g1 r hr)).trans (h.rs r hr)
    show base 48 m0 + BitVec.ofInt 64 ((12 + i : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
  · obtain ⟨hv0, hN0⟩ := h0 g8
    have h3 := allOf_mem h1.2.1 c hc
    refine absurd h3 ?_
    rcases g9 with (rfl | rfl) | rfl
    · rw [usize_sem.t v.isLt, show ((envS 48 m0 [] [(addrOf fmtDigitsLabel, 200)] st.data (vars N v) (Host.addrOf (k + 70)).toBitVec).vars 21).toNat = 0 from hv0]
      decide
    · rw [usize_sem.z 20 N.isLt, show (envS 48 m0 [] [(addrOf fmtDigitsLabel, 200)] st.data (vars N v) (Host.addrOf (k + 70)).toBitVec).vars 20 = N from rfl,
        decide_eq_false hN0]
      decide
    · rw [usize_sem.z 21 v.isLt, show ((envS 48 m0 [] [(addrOf fmtDigitsLabel, 200)] st.data (vars N v) (Host.addrOf (k + 70)).toBitVec).vars 21).toNat = 0 from hv0]
      decide

/-- **The loop to its end.** -/
private theorem loop (hp : NativeRustcX64.Placed code k) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) (j : Nat) (w : BitVec 64), j ∈ [20, 16, 12, 8, 4, 0] → st'.pc = Host.addrOf (k + 35) → Nu rt S σ0 a m0 N σ st'.data →
      reg st'.data .rax = BitVec.ofNat 64 j → reg st'.data .rdx = w → w.toNat < 1000 → (j = 0 → w.toNat = 0) → Eventually (step1 Host.exe) R st') :
    ∀ j ∈ [20, 16, 12, 8, 4], ∀ (v : BitVec 64) (st : MachineState), v.toNat < 10 ^ j → st.pc = Host.addrOf (k + 14) → Nu rt S σ0 a m0 N σ st.data →
      reg st.data .rax = BitVec.ofNat 64 j → reg st.data .rcx = v → reg st.data .r9 = 3777893186295716171#64 → Eventually (step1 Host.exe) R st := by
  intro j
  induction j using Nat.strongRecOn with | _ j ih =>
  intro hj v st hv hpc h hax hcx h9
  refine stepL H hS hd hp hj hpc h hax hcx h9 fun st1 w g1 g2 g3 g4 ↦ ?_
  have hj' := hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  have hw : w.toNat < 10 ^ (j - 4) := by
    rw [g3]
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases g4 with ⟨g4, g5, g6, g7⟩ | ⟨g4, g5, g6⟩
  · have hj4 : j - 4 ∈ [20, 16, 12, 8, 4] := by
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · have hw : w.toNat < 1 := hw
        omega
    refine ih (j - 4) ?_ hj4 w st1 hw g4 g1 g2 g5 g6
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  · refine cont st1 (j - 4) w ?_ g4 g1 g2 g5 (by omega) fun h ↦ ?_
    · rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [h] at hw
      exact Nat.lt_one_iff.mp hw

end

end

end NumTo

public section

open ProverX64V3Clmul.Runtime.FmtUsize (code) in
/-- **`<usize as Display>::fmt` as an argument's function**, if `pad_integral` gives `WriterPost`. -/
theorem usize_argSpec [Host] {rt : Runtime} {S Sa k : Nat} {a e p : BitVec 64} {top : Nat} {E : Nat → Kept → MachineState → Prop}
    (hS : 48 + Sa ≤ S) (hp : NativeRustcX64.Placed code k)
    (hpad : ∀ σ, Through E padIntSym (PadIntPre rt Sa σ a top) (WriterPost rt Sa σ e a)) : ArgSpec E rt S e a top (usizeArg p) :=
  fun σ m ⟨HA, htop, hdi, hf, ⟨hv, hdm⟩, hfoot⟩ n F hret ↦ by
  have H := HA.toWriterBase
  have hS' : 48 ≤ S := by omega
  have hd : TextAt σ S a m (addrOf fmtDigitsLabel) 200 := ⟨hdm.2, fun i hi ↦ hfoot _ (.inr (inRange_at hdm.2 hi))⟩
  have hn : TextAt σ S a m p 8 := ⟨hv.2, fun i hi ↦ hfoot _ (.inl (inRange_at hv.2 hi))⟩
  have hR0 := H.call.1.1.1
  have h0 := H.start hS'
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  -- from the code after the loop to the return
  have tail : ∀ (st : MachineState) (N : BitVec 64) (j : Nat) (w : BitVec 64), j ∈ [20, 16, 12, 8, 4, 0] → st.pc = Host.addrOf (k + 35) → NumTo.Nu rt S σ a m N σ st.data →
      reg st.data .rax = BitVec.ofNat 64 j → reg st.data .rdx = w → w.toNat < 1000 → (j = 0 → w.toNat = 0 ∧ N.toNat ≠ 0) → Eventually (step1 Host.exe) (E n F) st := by
    intro st N j w hj hpc h hax hdx hw hj0
    refine NumTo.stepT H hS' hd hp hj hpc h hax hdx hw hj0 fun st1 i hi g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 ↦ ?_
    have hsp1 : (rspOf st1.data).toNat = (rspOf m).toNat - 48 := by
      rw [show rspOf st1.data = _ from g5]
      exact toNat_sub_of_le (Nat.le_trans hS' hR0)
    have hr9 : (reg st1.data .r9).toNat = 20 - i := by
      rw [g10, BitVec.toNat_ofNat]
      omega
    have hfr := fun o (ho : o < 48 + 8) ↦ (H.frame hS' ho).1
    have hrw := H.call.1.1.2.1
    rw [show st1 = ⟨st1.data, Kraken.label! padIntSym⟩ from congrArg (fun q ↦ (⟨st1.data, q⟩ : MachineState)) g1]
    refine hpad σ st1.data ⟨⟨H.callee hS (by decide) g3.run g5 g3.df, g4.1 _ HA.error, g4.2 _ HA.borrow⟩, by omega, ?_, g7, g8, ?_⟩ n F
      fun n1 F1 r hF hr1 ⟨⟨σ', q1, q2, q3, q4⟩, q5, q6, q7, q8⟩ ↦ ?_
    · rw [g6]
      have ht := hf.text
      refine ⟨H.read_word g3.run hf.writer fun i hi ↦ ht.2 i (by omega), H.read_word g3.run hf.table fun i hi ↦ ?_,
        H.read_word g3.run hf.options fun i hi ↦ ?_, H.callee_text hS g3.run g5 ht⟩
      · rw [show reg m .rsi + 8#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
        exact ht.2 (8 + i) (by omega)
      · rw [show reg m .rsi + 16#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
        exact ht.2 (16 + i) (by omega)
    · rw [g9, hr9]
      refine ⟨?_, fun i' hi' ↦ ?_⟩
      · have := hfr (12 + i) (by omega)
        unfold NoWrap
        omega
      · rw [addr_add]
        exact H.callee_frame hS g3.run g5 (by omega) (by omega)
    · have hst2 := H.called hS g3 g5 (fun _ h ↦ h) q1 q2 q3 q4 q6 q5 fun q hq ↦ (NumTo.svs_off q hq).1
      have hreg := q1.1.1
      refine H.walk (fl := [(0, 32)]) (ws := []) (rs := [(addrOf fmtDigitsLabel, 200)]) (wl := []) hS' (by decide) hst2 hp NumTo.w70 (hr1.1.trans g2) (List.nil_sublist _)
        (fun r hr ↦ ?_) (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl ⟨hr1.2.trans (by
          rw [show rspOf st1.data = _ from g5]
          rfl), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial fun lf hlf st3 h3 hs hr ↦ ?_
      · obtain rfl := List.mem_singleton.mp hr
        exact WriterBase.read_text hst2.run (by decide) hd
      obtain rfl := List.mem_singleton.mp hlf
      have hr' := hr (H.step_os hS' (by decide) hs (List.nil_sublist _) nofun)
      have hk := H.step_keep hS' (by decide) hst2 (List.nil_sublist _) hr' nofun
      have hax3 : reg st3.data .rax = reg r.data .rax := h3.1.regs .rax _ rfl
      refine hret n1 F1 st3 hF (hst2.back h3 rfl rfl (by simp [NumTo.svs])) (WriterBase.post (H.step (sv' := []) hS' (by decide) hst2 (List.nil_sublist _) hr'
        (h3.1.df.trans q5) nofun).run (fun r' hr' ↦ ?_) (h3.1.df.trans q5) (hk.2 _ q7) ?_)
      · cases r' <;> cases hr'
        · exact (h3.1.regs .rbx _ rfl).trans (hst2.load (q := (32, reg m .rbx)) (by simp [NumTo.svs]))
        · exact (h3.1.regs .rbp _ rfl).trans (hst2.load (q := (40, reg m .rbp)) (by simp [NumTo.svs]))
        · exact (h3.1.regs .r12 _ rfl).trans ((hreg .r12 rfl).trans (g11 .r12 (by simp)))
        · exact (h3.1.regs .r13 _ rfl).trans ((hreg .r13 rfl).trans (g11 .r13 (by simp)))
        · exact (h3.1.regs .r14 _ rfl).trans ((hreg .r14 rfl).trans (g11 .r14 (by simp)))
        · exact (h3.1.regs .r15 _ rfl).trans ((hreg .r15 rfl).trans (g11 .r15 (by simp)))
      · rw [hax3]
        exact q8.imp (fun h ↦ ⟨h.1, hk.1 _ h.2⟩) fun ⟨h1, ⟨w, h2, h3⟩, h4⟩ ↦ ⟨h1, ⟨w, h2, hk.1 _ h3⟩, h4⟩
  rw [show Kraken.label! (usizeArg p).fn = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (fl := [(0, 48)]) (ws := []) (rs := [(addrOf fmtDigitsLabel, 200), (p, 8)]) (wl := []) hS' (by decide) h0 hp NumTo.w0 rfl
    (List.nil_sublist _) (fun r hr ↦ ?_) (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl ⟨by
      show rspOf m = rspOf m - 48#64 + 48#64
      rw [BitVec.sub_add_cancel], hdi.trans hz0, trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial fun lf hlf st1 h1 hs hr ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact WriterBase.read_text h0.run (by decide) hd
    · exact WriterBase.read_text h0.run (by decide) hn
  have hr' := hr (H.step_os hS' (by decide) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep hS' (by decide) h0 (List.nil_sublist _) hr' nofun
  generalize hN : (Sym.load 2 0 8).eval (envS 48 m [] [(addrOf fmtDigitsLabel, 200), (p, 8)] m (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) = N
  have w1 : ∀ {S1 : SState}, Match (envS 48 m [] [(addrOf fmtDigitsLabel, 200), (p, 8)] m (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) S1 st1.data → ∀ (o : Nat) (r : Reg64),
      o + 8 ≤ 56 → (∀ i < 8, findWrite 0 (o + i) S1.mem = some (.reg r, i)) → WordAt st1.data.dmem (base 48 m + BitVec.ofNat 64 o) 8 (reg m r).toNat := fun hm o r ho hw ↦
    word_written hm (r := 0) (o := o) (n := 8) (b := base 48 m) (sz := 56) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hst : ∀ {S1 : SState}, Match (envS 48 m [] [(addrOf fmtDigitsLabel, 200), (p, 8)] m (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
      (∀ i < 8, findWrite 0 (32 + i) S1.mem = some (.reg .rbx, i)) → (∀ i < 8, findWrite 0 (40 + i) S1.mem = some (.reg .rbp, i)) →
        St 48 (NumTo.svs m) rt S σ a m σ st1.data := fun hm h2 h3 ↦
    H.step hS' (by decide) h0 (List.nil_sublist _) hr' (hm.df.trans h0.df) fun q hq ↦ by
      simp only [NumTo.svs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inr (w1 hm 32 .rbx (by decide) h2)
      · exact .inr (w1 hm 40 .rbp (by decide) h3)
      · exact .inl ⟨.head _, above (Nat.le_refl _), Nat.le_refl _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h2 := h1.2.1.1
    beta_reduce at h2
    rw [ult64, hN, decide_eq_true_eq] at h2
    have h2 : N.toNat < 1000 := h2
    exact tail st1 N 20 N (.head _) h1.2.2 ⟨hst h1.1 (by decide +kernel) (by decide +kernel), hk, h1.1.regs .rsp _ rfl, h1.1.regs .rbp _ rfl, h1.1.regs .rdi _ rfl,
      h1.1.regs .rsi _ rfl, (h1.1.regs .r8 _ rfl).trans hN, fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h1.1.regs .r12 _ rfl
        · exact h1.1.regs .r13 _ rfl
        · exact h1.1.regs .r14 _ rfl
        · exact h1.1.regs .r15 _ rfl⟩ (h1.1.regs .rax _ rfl) ((h1.1.regs .rdx _ rfl).trans hN) h2 nofun
  · have h2 := h1.2.1.1
    beta_reduce at h2
    rw [ult64, hN, decide_eq_false_iff_not] at h2
    have h2 : ¬ N.toNat < 1000 := h2
    refine NumTo.loop H hS' hd hp (N := N) (fun st' j w g1 g2 g3 g4 g5 g6 g7 ↦ tail st' N j w g1 g2 g3 g4 g5 g6 fun h ↦ ⟨g7 h, by omega⟩) 20 (.head _) N st1
      (Nat.lt_of_lt_of_le N.isLt (by decide)) h1.2.2 ⟨hst h1.1 (by decide +kernel) (by decide +kernel), hk, h1.1.regs .rsp _ rfl, h1.1.regs .rbp _ rfl, h1.1.regs .rdi _ rfl,
      h1.1.regs .rsi _ rfl, (h1.1.regs .r8 _ rfl).trans hN, fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h1.1.regs .r12 _ rfl
        · exact h1.1.regs .r13 _ rfl
        · exact h1.1.regs .r14 _ rfl
        · exact h1.1.regs .r15 _ rfl⟩ (h1.1.regs .rax _ rfl) ((h1.1.regs .rcx _ rfl).trans hN) (h1.1.regs .r9 _ rfl)

end

#guard_axioms usize_argSpec

end ProverAsm.Runtime.Eprint
