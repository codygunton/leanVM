module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body.Setup
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Eval
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Keeps
public import ProverX64V3Clmul.Execute.DigitArith
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Tests
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the loop: one iteration

Over the iteration's piece `X` (`LoopAt`):

- `dig_eval`: the code's digit, `from = st + digit_bits · j`, `n >>> from` masked;
- `head_pwE`: from the head, the hint read again and the digit's word in R13 (`1` past `127` or
  for the digit `0`, else `g_pow`'s loop, `GPowLoop.pow_run`) at `pwE`;
- `pwE_ens`: `ensure(bb + j)`, the word at `192(%rsp)`, to `Put.ens`;
- `iter_run`: from the head, `put(bb + j, digit j)` done at `Put.exit` (or a stop entry), the page
  table's bound dead from the segment's own cells in its pages;
- `exit_next`: from `Put.exit`, `j + 1`: the head again while `j + 1 < ndigits`, else the bits'
  base's `u32` at `808(%rsp)` and the hint loop's next hint (`fin`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN PX AtP LPre Stepped gE regions_eq
  cut_rsp stepped_keep frame_leaf ens_leaf trunc_eval)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (same_of_nil)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body (IterW frame_num)
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body (cell_eval usedT_eval)
open ProverX64V3Clmul.Execute.GPowLoop (powAcc_lane)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_zero)
open ProverX64V3Clmul.Execute.DigitArith (shr128_lo shr128_hi notMask_apply and_mask_apply eq0_apply
  bit6_apply mul64_apply big_apply)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E K g ofK)

public section

/-- A lane's bits from its number. -/
theorem lane_bv (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## The digit -/

section
variable [Kraken.Labels] {env : Env}

/-- **The code's digit** at a cut whose ghosts are the loop's (`LGh`) and whose region 2 holds
`digit_bits` at `16`: `from`, the past-`127` test, and for `from < 128` the digit and its test
for `0`. -/
theorem dig_eval {D : DL} {q : BitVec 64} {j : Nat} (hl : LGh D q j env.vars)
    (h16 : env.load 2 16 4 = BitVec.ofNat 64 D.db) (hst : D.st < 2 ^ 32) (hj : j < 2 ^ 32)
    (hdb : D.db ≤ 64) (hn : D.n < 2 ^ 128) :
    frS.eval env = BitVec.ofNat 64 (D.st + D.db * j) ∧
    bigC.eval env = decide (127 < D.st + D.db * j) ∧
    (D.st + D.db * j < 128 →
      digS.eval env = BitVec.ofNat 64 (D.n >>> (D.st + D.db * j) &&& (2 ^ D.db - 1)) ∧
      zeroDC.eval env = decide (D.n >>> (D.st + D.db * j) &&& (2 ^ D.db - 1) = 0)) := by
  set fr := D.st + D.db * j with hfr_def
  have hfrl : fr < 2 ^ 64 := by
    have : D.db * j ≤ 64 * 2 ^ 32 := Nat.mul_le_mul hdb (by omega)
    omega
  have hfr : frS.eval env = BitVec.ofNat 64 fr := by
    show BinOp.apply .add .W64 (env.vars 53)
      (BinOp.apply .mul .W64 (env.load 2 16 4) (env.vars 50)) = _
    rw [hl.st, h16, hl.j, mul64_apply, ObsKit.add64]
  have hmask : 2 ^ D.db - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hdb; omega
  have hdvl : D.n >>> fr &&& (2 ^ D.db - 1) < 2 ^ 64 :=
    lt_of_le_of_lt Nat.and_le_right hmask
  have hdig : fr < 128 → digS.eval env = BitVec.ofNat 64 (D.n >>> fr &&& (2 ^ D.db - 1)) := by
    intro hf
    have hsh : shrS.eval env = BitVec.ofNat 64 ((D.n >>> fr) % 2 ^ 64) := by
      show (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (frS.eval env) (BitVec.ofNat 64 64))
          (BitVec.ofNat 64 0) then
        TernOp.apply .shrd .W64 (env.vars 54) (env.vars 55) (frS.eval env)
        else BinOp.apply .shr .W64 (env.vars 55) (frS.eval env)) = _
      rw [hfr, hl.n0, hl.n1, bit6_apply hf]
      by_cases h64 : fr < 64
      · simp only [h64, decide_true, ↓reduceIte]
        exact shr128_lo _ _ h64
      · simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact shr128_hi _ _ hn (by omega) hf
    show BinOp.apply .and .W64 (UnOp.apply .not .W64 (env.vars 56)) (shrS.eval env) = _
    have hnot : UnOp.apply .not .W64 (BitVec.ofNat 64 (maskV D.db)) =
        BitVec.ofNat 64 (2 ^ D.db - 1) := notMask_apply ⟨D.db, by omega⟩
    rw [hl.mask, hsh, hnot, and_mask_apply (Nat.mod_lt _ (by decide)) hdb]
    congr 1
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hdb)]
  refine ⟨hfr, ?_, fun hf ↦ ⟨hdig hf, ?_⟩⟩
  · show (!CmpOp.apply .ult .W64 (frS.eval env) (BitVec.ofNat 64 127) &&
      !CmpOp.apply .eq .W64 (frS.eval env) (BitVec.ofNat 64 127)) = _
    rw [hfr]
    exact big_apply hfrl
  · show CmpOp.apply .eq .W64 (digS.eval env) (BitVec.ofNat 64 0) = _
    rw [hdig hf, eq0_apply hdvl]

end

/-- A one-byte word from a four-byte one below `256`. -/
theorem wordAt_byte0 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) (hv : v < 256) :
    WordAt d a 1 v :=
  wordAt_of_digits (by simpa using hv) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    exact get?_of_wordAt h (by decide)

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {D : DL} {j : Nat}

/-- **The iteration's facts** (`Put.PPre`): the loop's, the word's zero high lanes. -/
theorem LoopAt.ppre (H : HFrame X.d) (L : LoopAt X D j) : Put.PPre X where
  toHFrame := H
  ex := L.exOk
  tlt := by
    have := L.bbLt; have := L.jlt; rw [L.t]
    unfold maxCells at *; omega
  frIn := PutKit.frIn_of H (by decide)
  osOk := by decide
  v1 := by rw [L.v]; rfl
  v2 := by rw [L.v]; rfl

/-! ## From the head to the digit's word -/

/-- **The digit's word, its first lane**: `g^0`'s `1`, or `g^dv`'s from `g_pow`'s loop. -/
theorem lane_zero (L : LoopAt X D j)
    (h : 128 ≤ D.st + D.db * j ∨ D.n >>> (D.st + D.db * j) &&& (2 ^ D.db - 1) = 0) :
    X.v.c0.lane.toBitVec = BitVec.ofNat 64 1 := by
  have e := powAcc_lane 0
  rw [powAcc_zero] at e
  rw [← lane_bv, L.v]
  refine (?_ : _ = BitVec.ofNat 64 (ofK (g ^ 0)).c0.lane.toNat).trans e
  unfold digitF digit
  rcases h with h | h
  · simp only [h, ↓reduceIte]
  · by_cases hb : 128 ≤ D.st + D.db * j
    · simp only [hb, ↓reduceIte]
    · simp only [hb, ↓reduceIte, h]

theorem lane_pow (L : LoopAt X D j) (hf : D.st + D.db * j < 128) :
    X.v.c0.lane.toBitVec =
      powAcc 1#64 2#64 (D.n >>> (D.st + D.db * j) &&& (2 ^ D.db - 1)) := by
  rw [← powAcc_lane, ← lane_bv, L.v]
  unfold digitF digit
  simp only [show ¬ 128 ≤ D.st + D.db * j by omega, ↓reduceIte]

/-- `g_pow`'s loop's state's base, the frame from `R - 8`. -/
theorem pw_base0 {R : BitVec 64} {d : MachineData} :
    (pw.envAt k (gp R) d).base 0 = R - 8#64 := by
  simp [Env.base, pw_regions]

/-- **From the head to the digit's word in R13** (`pwE`). -/
theorem head_pwE (hp : On ρ k X.d) (H : HFrame X.d) (L : LoopAt X D j) :
    Eventually ρ.tr (fun st ↦ AtP k X pwE (PH X) st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + 4016)⟩ := by
  have B := L.ppre H
  have hA := head_at (k := k) H L
  have hg : Gh X (gE X) := hA.p.1
  have hl := L.lgh hg
  -- The head to the hint (no writes).
  refine hp.walk hA (run_cut hp hA.p) wHd ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hokH, hcovH, hmemH⟩ := ok_HdH
  have hd1 : st1.data.dmem = X.d.m0.dmem := hm1.dmem_eq_ro hA.wf hmemH
  have hA1 : At2 k X.d.m0 8 (Out X.d) NoH hH (PH X) (gOf [] (hd.envAt k (gE X) X.d.m0)) st1 :=
    hintF_leafH B.toLPre L.hint (A := hd) (B := hH) (restA := []) rfl rfl (j := 57) (n := 24)
      ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA id rfl (σ := []) (lim := []) (fun _ _ ↦ rfl)
      (by rw [ObsKit.gOf_nk rfl]; exact hl.q) hokH (by rw [List.append_nil]; exact hcovH)
      (fun _ h ↦ by cases h) hm1 hpc1 id
  set g1 := gOf [] (hd.envAt k (gE X) X.d.m0) with hg1
  have hg1' : Gh X g1 := hA1.p.1
  have hl1 := L.lgh hg1'
  -- The hint's `digit_bits` and the digit.
  have hb2 : (hH.envAt k g1 st1.data).base 2 = X.d.q := by
    rw [PutKit.base2 (k := k) (B := hH) (j := 57) (n := 24) rfl]; exact hl1.q
  have h16 : (hH.envAt k g1 st1.data).load 2 16 4 = BitVec.ofNat 64 D.db :=
    Arith.Put.load_word (r := 2) (o := 16) (n := 4) hb2 (by
      show WordAt st1.data.dmem (X.d.q + BitVec.ofNat 64 16) 4 D.db
      rw [hd1]; exact L.dbW)
  have hj32 : j < 2 ^ 32 := by have := L.jlt; have := L.nd32; omega
  obtain ⟨hfr, hbig, hdig⟩ := dig_eval (env := hH.envAt k g1 st1.data) hl1 h16 L.st32 hj32 L.dbLe
    L.nlt
  -- `R13` the word `1`: to `pwE`.
  have one_ : ∀ {S : SState} {st2 : MachineState}, edgeOk2 σ1 hH pwE 2 S [] = true →
      hH.dirty.all (covered σ1 [] hH pwE) = true → Match (hH.envAt k g1 st1.data) S st2.data →
      st2.pc = Host.addrOf (k + pwE.i) → X.v.c0.lane.toBitVec = BitVec.ofNat 64 1 →
      AtP k X pwE (PH X) st2 := fun hok hcov hm hpc hv ↦ by
    have hg' : Gh X (gOf σ1 (hH.envAt k g1 st1.data)) := by
      refine hg1'.of_eq (fun i _ ↦ ?_) L.exOk
      by_cases hi : i = 30
      · subst hi
        exact (show (Sym.lit 1).eval (hH.envAt k g1 st1.data) = _ from rfl).trans
          (hv.symm.trans hg1'.v0.symm)
      · exact ObsKit.gOf_nk (by simp only [σ1, List.lookup, beq_eq_false_iff_ne.2 hi])
    exact ⟨_, frame_leaf B.toLPre (A := hH) (B := pwE) (restA := [(57, 24)]) rfl rfl hA1 id rfl
      (σ := σ1) (lim := []) (p := 2) hok (by rw [List.append_nil]; exact hcov)
      (fun _ h ↦ by cases h) hg' hm hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) id⟩
  refine hp.walk hA1 (On.hintC hg1' hl1.q hp rfl (by decide) _) wH ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st2 ⟨hm2, hcd, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hcd, hpc2⟩ ↦ ?_,
      fun st2 ⟨hm2, hcd, hpc2⟩ ↦ ?_, trivial⟩
  · -- `from` past `127`.
    have h' : bigC.eval (hH.envAt k g1 st1.data) = true := hcd.1
    rw [hbig] at h'
    exact .done _ (.inl (one_ ok_HBig.1 ok_HBig.2.1 hm2 hpc2
      (lane_zero L (.inl (by have := of_decide_eq_true h'; omega)))))
  · -- The digit `0`.
    have hb' : bigC.eval (hH.envAt k g1 st1.data) = false := hcd.2.1
    rw [hbig] at hb'
    have hf : D.st + D.db * j < 128 := by have := of_decide_eq_false hb'; omega
    have hz : zeroDC.eval (hH.envAt k g1 st1.data) = true := hcd.1
    rw [(hdig hf).2] at hz
    exact .done _ (.inl (one_ ok_HZero.1 ok_HZero.2.1 hm2 hpc2
      (lane_zero L (.inr (of_decide_eq_true hz)))))
  · -- `g_pow`'s loop.
    have hb' : bigC.eval (hH.envAt k g1 st1.data) = false := hcd.2.1
    rw [hbig] at hb'
    have hf : D.st + D.db * j < 128 := by have := of_decide_eq_false hb'; omega
    have hz : zeroDC.eval (hH.envAt k g1 st1.data) = false := hcd.1
    rw [(hdig hf).2] at hz
    have hne0 := of_decide_eq_false hz
    set dv := D.n >>> (D.st + D.db * j) &&& (2 ^ D.db - 1) with hdv
    have hdvl : dv < 2 ^ 64 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) L.dbLe
      exact lt_of_le_of_lt Nat.and_le_right (by omega)
    obtain ⟨hokP, hcovP, hrax, hrcx, hrdx, hr13, hmemP⟩ := ok_HPow
    have hd2 : st2.data.dmem = X.d.m0.dmem := (hm2.dmem_eq_ro hA1.wf hmemP).trans hd1
    have hA2 : At2 k X.d.m0 8 (Out X.d) NoH pwH (PH X) (gOf [] (hH.envAt k g1 st1.data)) st2 :=
      frame_leaf B.toLPre (A := hH) (B := pwH) (restA := [(57, 24)]) rfl rfl hA1 id rfl (σ := [])
        (lim := []) (p := 2) hokP (by rw [List.append_nil]; exact hcovP) (fun _ h ↦ by cases h)
        (hg1'.over L.exOk fun _ _ ↦ rfl) hm2 hpc2 (fresh2_none (by decide))
        (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) id
    obtain ⟨hg2, hdf2, hst2⟩ := hA2.p
    have hr2 : rspOf st2.data = X.d.R := cut_rsp (B := pwH) (rest := []) rfl rfl hA2 hg2
    have hQ : ∀ (m m' : MachineData) (S : SState),
        (m.dmem = X.d.m0.dmem ∧ rspOf m = X.d.R) → Match (pw.envAt k (gp X.d.R) m) S m' →
        S.mem = [] → S.reg .rsp = some (.ptr 0 8) →
        m'.dmem = m.dmem ∧ rspOf m' = rspOf m ∧ m'.df = m.df ∧
          (m'.dmem = X.d.m0.dmem ∧ rspOf m' = X.d.R) := fun m m' S hI hm hmem hrsp ↦ by
      have hwf := (pw_at (k := k) H L.c27 hI.1 hI.2).1
      have hd : m'.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
      have hr : rspOf m' = rspOf m := by
        show m'.regs.get64 .rsp = _
        rw [hm.regs .rsp _ hrsp]
        show (pw.envAt k (gp X.d.R) m).base 0 + BitVec.ofInt 64 8 = rspOf m
        rw [pw_base0, hI.2]
        exact BitVec.sub_add_cancel _ _
      exact ⟨hd, hr, hm.df, hd.trans hI.1, hr.trans hI.2⟩
    have hrax' : reg st2.data .rax = BitVec.ofNat 64 dv :=
      (hm2.regs .rax _ hrax).trans (hdig hf).1
    refine (GPowLoop.pow_runR (S0 := pw.S) (P := powD) (E := fun m ↦ pw.envAt k (gp X.d.R) m)
      (I := fun m ↦ m.dmem = X.d.m0.dmem ∧ rspOf m = X.d.R) powD_walks
      (fun hr hret hpc hI cont ↦
        have hin := On.frameL (B := pw) (g := gp X.d.R) hp rfl (l := FrameAddress.spillLabel) (by simp [lookupLabels, FrameAddress.spillLabel]) rfl rfl (by decide) _
        walkE hp.ok hp.code hr (pw_at H L.c27 hI.1 hI.2).1 hret (hin.rd _ _) (hin.wr _ _) hpc (pw_at H L.c27 hI.1 hI.2).2 cont)
      (fun _ _ ↦ rfl) hQ dv st2 ⟨hd2, hr2⟩ hpc2 hne0 hdvl hrax'
      (hm2.regs .rcx _ hrcx)).monoR fun st3 ⟨hpc3, hd3, hr3, hdf3, hres3, hks3⟩ ↦
      .inl ⟨gOf [] (hH.envAt k g1 st1.data), ?_⟩
    have h13 : reg st3.data .r13 = X.v.c0.lane.toBitVec := by
      have e : reg st3.data .r13 = powAcc (reg st2.data .r13) (reg st2.data .rdx) dv := hres3
      have a : reg st2.data .r13 = 1#64 := hm2.regs .r13 _ hr13
      have b : reg st2.data .rdx = 2#64 := hm2.regs .rdx _ hrdx
      rw [e, a, b, lane_pow L hf]
    have hreg : ∀ x ∈ [Reg64.rbp, .rdi, .r15],
        st3.data.regs.get64 x = st2.data.regs.get64 x := fun x hx ↦ hks3 x hx
    refine retarget hA2 rfl rfl rfl rfl rfl (by decide) hpc3 (hd3) (fun p hp ↦ ?_)
      ⟨hg2, hdf3.trans hdf2, stepped_keep H hst2 hr2 (by rw [hd3]; exact fun _ h ↦ h)
        (fun p ↦ by rw [hd3]) rfl fun _ h ↦ h⟩
    simp only [pwH, Put.mkCut, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf st3.data = _
      rw [hr3, hr2]
      show X.d.R = (pwH.envAt k _ st3.data).base 0 + BitVec.ofInt 64 8
      rw [(PutKit.base_rs (k := k) (B := pwH) (rest := []) rfl).1, hg2.base]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact (hreg .rbp (by simp)).trans (hA2.m.regs .rbp (.var 50) (by decide))
    · exact (hreg .rdi (by simp)).trans (hA2.m.regs .rdi (.ptr 1 0) (by decide))
    · exact (hreg .r15 (by simp)).trans (hA2.m.regs .r15 (.var 15) (by decide))
    · exact h13.trans hg2.v0.symm

/-- **`ensure(bb + j)`** and the word at `192(%rsp)`: from `pwE` to `Put.ens`. -/
theorem pwE_ens (hp : On ρ k X.d) (H : HFrame X.d) (L : LoopAt X D j) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH pwE (PH X) g st) :
    Eventually ρ.tr (AtP k X Put.ens (PN X Put.fr)) st := by
  have B := L.ppre H
  obtain ⟨hg, -, -⟩ := hA.p
  have hl := L.lgh hg
  have hc : X.t < 2 ^ 28 := B.tlt
  have htj : X.t = D.bb + j := L.t
  refine hp.walk hA (run_cut hp hA.p) wSt ⟨trivial, trivial⟩ ⟨fun st' hl' ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl'
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have e : ∀ i, gOf σE (pwE.envAt k g st.data) i = (sv σE i).eval (pwE.envAt k g st.data) :=
    fun _ ↦ rfl
  have hcell : (Sym.bin .add .W64 (.var 52) (.var 50)).eval (pwE.envAt k g st.data) =
      BitVec.ofNat 64 (D.bb + j) := cell_eval hl.bb hl.j
  have h33 : gOf σE (pwE.envAt k g st.data) 33 = BitVec.ofNat 64 X.t := by
    rw [e, htj]; exact trunc_eval hcell (by omega)
  have h47 : gOf σE (pwE.envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    rw [e, htj]; exact usedT_eval hl.bb hl.j hg.used (by omega) hu
  have hg' : Gh X (gOf σE (pwE.envAt k g st.data)) := by
    refine hg.of_eq (fun i hi ↦ ?_) B.ex
    by_cases h3 : i = 31 ∨ i = 32 ∨ i = 33
    · rcases h3 with rfl | rfl | rfl
      · refine (BitVec.eq_of_toNat_eq ?_).trans hg.v1.symm
        rw [show X.v.c1.lane.toBitVec.toNat = X.v.c1.lane.toNat from rfl, B.v1]; rfl
      · refine (BitVec.eq_of_toNat_eq ?_).trans hg.v2.symm
        rw [show X.v.c2.lane.toBitVec.toNat = X.v.c2.lane.toNat from rfl, B.v2]; rfl
      · exact h33.trans hg.t.symm
    · have h47' : i ≠ 47 := by
        rcases (show i ∈ PutKit.keptGh ∨ 50 ≤ i from hi) with hi | hi
        · intro h; subst h; simp [PutKit.keptGh] at hi
        · omega
      rw [e]
      simp only [sv, σE, List.lookup, beq_eq_false_iff_ne.2 (show i ≠ 31 by omega),
        beq_eq_false_iff_ne.2 (show i ≠ 32 by omega), beq_eq_false_iff_ne.2 (show i ≠ 33 by omega),
        beq_eq_false_iff_ne.2 h47', Option.getD_none]
      rfl
  exact .done _ (ens_leaf B.toLPre (A := pwE) (B := Put.ens) (limF := [(0, 200, 224)]) rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl (by simp [Put.ens, Put.mkCut, Put.usedW]) hA id ok_St.1 ok_St.2
    (by decide) hg' h47 hm hpc)

/-- **One iteration's `put`**: from the head, `put(bb + j, digit j)` done at `Put.exit`, or a stop
entry. -/
theorem iter_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE ρ X.d.rt X.d.S) (H : HFrame X.d) (L : LoopAt X D j) :
    Eventually ρ.tr (fun st ↦ AtP k X Put.exit (PX X Put.fr) st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + 4016)⟩ :=
  (head_pwE hp H L).bindR fun _ h ↦ h.elim
    (fun ⟨_, hE⟩ ↦ (pwE_ens hp H L hE).bindR fun _ hN ↦
      Put.put_run hp hO hG hSp (L.ppre H) hN)
    fun h ↦ .done _ (.inr h)

/-! ## `j + 1` -/

/-- **After an iteration**, at `st`: RSP `R`, the direction flag clear, R15 kept; at the head
with `j + 1` in RBP while `j + 1 < ndigits` (`put` done, the frame kept outside `IterW`), else
at the hint loop's next hint with the bits' base's `u32` written (`fin`). -/
@[expose] def IterOut (k : Nat) (X : PCtx) (D : DL) (j : Nat) (st : MachineState) : Prop :=
  (j + 1 < D.nd ∧ st.pc = Host.addrOf (k + 4016) ∧
    reg st.data .rbp = BitVec.ofNat 64 (j + 1) ∧ rspOf st.data = X.d.R ∧ st.data.df = false ∧
    Stepped X Put.fr (X.d.s.put X.t X.v) (fun _ ↦ True) st.data ∧
    reg st.data .r15 = reg X.d.m0 .r15 ∧
    (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
    (∀ i < hintBytes, st.data.dmem.get? (X.d.q + BitVec.ofNat 64 i) =
      X.d.m0.dmem.get? (X.d.q + BitVec.ofNat 64 i))) ∨
  (j + 1 = D.nd ∧ st.pc = Host.addrOf (k + 250) ∧ AtP k X fin (PX X Put.fr) st)

omit [Host] in
theorem fin_dirty : ∀ x ∈ Put.dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

/-- **From `Put.exit`**: `j + 1`, to the head or the hint loop's next hint (`IterOut`). -/
theorem exit_next (hp : On ρ k X.d) (H : HFrame X.d) (L : LoopAt X D j) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH Put.exit (PX X Put.fr) g st) :
    Eventually ρ.tr (IterOut k X D j) st := by
  have B := L.ppre H
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 2 ^ 32 := by have := L.jlt; have := L.nd32; omega
  have hreg := regions_eq (k := k) (B := Put.exit) (rest := []) rfl hg (d := st.data)
  have hb0 : (Put.exit.envAt k g st.data).base 0 = X.d.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have hN := frame_num (X := X) H
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- The frame at `exit`, outside the iteration's writes, as at the head.
  have hkeep : ∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p := by
    intro p hp hn
    have hpF : X.d.R.toNat - 8 ≤ p.toNat ∧ p.toNat < X.d.R.toNat - 8 + 2808 := by
      have := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
      rw [show (frameReg X.d.R).1 = X.d.R - 8#64 from rfl, e8] at this
      exact this
    have hR : ∀ (o n : Nat), o + n ≤ 2800 → 0 < n → X.d.R.toNat + o ≤ p.toNat →
        p.toNat < X.d.R.toNat + o + n → InRange (X.d.R + BitVec.ofNat 64 o) n p :=
      fun o n h1 h2 h3 h4 ↦ by
        have e : (X.d.R + BitVec.ofNat 64 o).toNat = X.d.R.toNat + o :=
          ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
        exact ⟨h3, h4⟩
    refine hA.frame p fun h ↦ ?_
    rcases h with ⟨q, hq, b, sz, hb, hq1, hq2⟩ | h | h | h
    · rw [hreg] at hb
      simp only [Put.exit, Put.mkCut, Put.dirtyRs, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
        dsimp only at hq1 hq2 <;> (try rw [e8] at hq1 hq2)
      · exact hn (.inl ((ProverX64V3Clmul.Runtime.inRange_iff
          (by rw [e8]; omega)).2 ⟨by rw [e8]; omega, by rw [e8]; omega⟩))
      · exact hn (.inr (hR 192 24 (by decide) (by decide) (by omega) (by omega)))
      · have hap : Apart (X.d.R - 8#64) 2808 X.d.sa 272 := H.frame.seg _ List.mem_cons_self
        unfold Apart at hap
        rw [e8] at hap
        omega
    · exact h
    · obtain ⟨i, hi, hpi⟩ := addr_of_range (b := X.d.R - 8#64) (n := 2808) (a := p)
        (by rw [e8]; omega) (by rw [e8]; omega)
      rw [hpi] at h
      exact FrameAddress.out_frame H i hi h
    · have hm : (X.d.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
  have hhint : ∀ i < hintBytes, st.data.dmem.get? (X.d.q + BitVec.ofNat 64 i) =
      X.d.m0.dmem.get? (X.d.q + BitVec.ofNat 64 i) := fun i hi ↦
    hint_sameH H L.hint (B := Put.exit) (rest := []) rfl fin_dirty hA hg.base hg.sa hi
  obtain ⟨hnil, hrsp, hrbp, hr15⟩ := ok_XH
  have eC : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 51)).eval
      (Put.exit.envAt k g st.data) = decide (j + 1 = D.nd) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1)) (g 51) = _
    rw [hl.j, hl.nd, ObsKit.add64, Arith.Put.eq64 (by omega) (by have := L.nd32; omega)]
  refine hp.walk hA (run_cut hp hA.p) wX ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- The last digit: the bits' base's `u32`, the next hint.
    have h : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 51)).eval
        (Put.exit.envAt k g st.data) = true := hcd.1
    rw [eC] at h
    exact .done _ (.inr ⟨of_decide_eq_true h, hpc, _, frame_leaf B.toLPre (A := Put.exit) (B := fin)
      (restA := []) rfl rfl hA id (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 (σ := [])
      (lim := [(0, 816, 820)]) (p := 2) ok_XF.1 ok_XF.2 (by decide) (hg.over B.ex fun _ _ ↦ rfl)
      hm hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) id⟩)
  · -- The head again.
    have h : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 51)).eval
        (Put.exit.envAt k g st.data) = false := hcd.1
    rw [eC] at h
    have hne : j + 1 ≠ D.nd := of_decide_eq_false h
    have hsame := same_of_nil hA.wf hm hnil
    refine .done _ (.inl ⟨by have := L.jlt; omega, hpc, ?_, ?_, hm.df.trans hdf,
      stepped_keep H hst (cut_rsp (B := Put.exit) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf)
        hsame (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 fun _ h ↦ h, ?_,
      fun p hp hn ↦ (hsame p).trans (hkeep p hp hn), fun i hi ↦ (hsame _).trans (hhint i hi)⟩)
    · show st'.data.regs.get64 .rbp = _
      rw [hm.regs .rbp _ hrbp]
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [hl.j, ObsKit.add64]
    · show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp]
      show (Put.exit.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
      rw [hb0]
      exact BitVec.sub_add_cancel _ _
    · show st'.data.regs.get64 .r15 = _
      rw [hm.regs .r15 _ hr15]
      exact hA.fixed.regs .r15

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body
