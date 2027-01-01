module

public import ProverX64V3Clmul.Ntt.BuiltRows.Layers
public import ProverX64V3Clmul.Ntt.BuiltRows.Entry
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the copies, and the end of a task

- `copy_start`: from `run_layers`' return to the loop. The code divides the words of the output's part by the lanes.
- `copy_turn`, `copy_rows`: the loop. Each turn copies one live row from the worker's lines to the output by `memcpy`.
- `rows_run`: from `run_layers`' return to the task's end.
- `back_run`: the code gives the borrow back. Then it goes to the head for the next task, or it returns.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep

set_option Elab.async false

@[expose] public section

/-- **At row `j` of the loop of copies**, from the memory `d`: the first `j` live rows are in the output. -/
structure CRow [Host] (D : Disp) (x : BrArgs) (k ka kf kr N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (i : Nat) (p : BitVec 64) (d : DataMem) (j : Nat) (m : MachineData) : Prop where
  cx : Cx D x k ka kf kr N0 c m0 γ m.dmem
  rsp : rspOf m = fr m0 8
  df : m.df = false
  rbx : reg m .rbx = BitVec.ofNat 64 (x.part i).live.length
  rsi : reg m .rsi = BitVec.ofNat 64 x.words
  r12 : reg m .r12 = BitVec.ofNat 64 (8 * x.lanes)
  r13 : reg m .r13 = BitVec.ofNat 64 j
  r14 : reg m .r14 = (x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes))
  r15 : reg m .r15 = BitVec.ofNat 64 x.lanes
  frame : Frame (laidW x m0 i (cellOf D c) p) m0 m.dmem
  kept : Kept d m.dmem
  same : SameOutside d m.dmem fun q => InRange (x.part i).dst (8 * (j * x.lanes)) q ∨ scratchRet m0 D.S q
  rows : ∀ j' < j, ∀ h : j' < (x.part i).live.length, ∀ l < x.lanes,
    BytesAt m.dmem (off (x.part i).dst (8 * (j' * x.lanes + l))) (x.row i (x.part i).live[j'] l).toBytes

/-- **The end of a task** (22): its rows are in the output, and the scratch is borrowed still. -/
structure Done [Host] (D : Disp) (x : BrArgs) (k ka kf kr N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (i : Nat) (p : BitVec 64) (d : DataMem) (s : MachineState) : Prop where
  cx : Cx D x k ka kf kr N0 c m0 γ s.data.dmem
  pc : s.pc = Host.addrOf (k + 22)
  rsp : rspOf s.data = fr m0 8
  df : s.data.df = false
  frame : Frame (laidW x m0 i (cellOf D c) p) m0 s.data.dmem
  kept : Kept d s.data.dmem
  same : SameOutside d s.data.dmem fun q => InRange (x.part i).dst (x.outLen i) q ∨ scratchRet m0 D.S q
  good : x.Good i s.data.dmem

/-- The bytes that a claim's code reads and writes from the copies on. -/
abbrev Rd1 [Kraken.Labels] (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jRd D True (fun _ => x.R) x.W c m0 γ
abbrev Wr1 (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jWr D True x.W c m0 γ

end

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

theorem rd1_wr (h : Wr1 D x c m0 γ q) : Rd1 D x c m0 γ q := .inr (.inr h)

omit [Host] in
theorem wr1_stk (h : scratchRet m0 D.S q) : Wr1 D x c m0 γ q := .inr (.inl h)

/-! ## The claim after the copies -/

theorem Cx.foot1 (C : Cx D x k ka kf kr N0 c m0 γ d) : FootOk D x.W c γ where
  rows q hq := by
    obtain ⟨h1, h2, h3, h4, -⟩ := C.at_.out C.co hq
    refine ⟨h1, h2, h3, Classical.byContradiction fun hn => h4 ?_⟩
    exact .inr (.inr (.inr (.inr (.inr (.inl hn)))))
  cells := C.at_.cells
  hands := C.hands

/-- Each byte of the job's footprint. -/
theorem Cx.facts1 (C : Cx D x k ka kf kr N0 c m0 γ d) (hq : Wr1 D x c m0 γ q) :
    ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts C.at_.entryOk C.foot1 C.co C.pre.stk C.ghost C.solid hq

/-- A byte that the claims share is not in the job's footprint. -/
theorem Cx.off_foot1 (C : Cx D x k ka kf kr N0 c m0 γ d) (hq : x.R q) : ¬ Wr1 D x c m0 γ q := fun h =>
  h.elim (fun h => (C.at_.out C.co h).2.2.2.2.1 hq) fun h => C.off_foot hq (.inr h)

/-- **The claim after writes in its footprint and in its part of the output.** -/
theorem Cx.move1 (C : Cx D x k ka kf kr N0 c m0 γ d) {d' : DataMem} (hk : Kept d d')
    (hs : SameOutside d d' (Wr1 D x c m0 γ)) : Cx D x k ka kf kr N0 c m0 γ d' where
  at_ := C.at_
  co := C.co
  pre := C.pre
  words q hq := (hs q (C.off_foot1 hq)).trans (C.words q hq)
  solid q h1 h2 := ⟨hk q (C.solid q h1 h2).1, (C.solid q h1 h2).2⟩
  hands := C.hands
  ghost := LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts1 h).2.2.1 hq) hk
    fun l hl j hj => hs _ fun h => (C.facts1 h).2.2.2 l hl j hj (BarFix.self _)

/-- Task `i`'s part of the output. -/
theorem Cx.dst_w (C : Cx D x k ka kf kr N0 c m0 γ d) (hlo : c.start ≤ i) (hi : i < c.stop)
    (hq : InRange (x.part i).dst (x.outLen i) q) : x.W c q ∧ ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q ∧
      ¬ InRange (cellOf D c) scratchCellBytes q := by
  have hw : x.W c q := ⟨i, hlo, hi, hq⟩
  obtain ⟨h1, -, h3, -, -, h6⟩ := C.at_.out C.co hw
  exact ⟨hw, fun h => h1 (C.loc h), fun h => h3 (C.hands _ h), h6 _ C.co.2.2⟩

omit [Host] in
/-- Row `j` in task `i`'s part of the output. -/
theorem row_out {j : Nat} (hj : j < (x.part i).live.length) :
    8 * (j * x.lanes) + 8 * x.lanes = 8 * ((j + 1) * x.lanes) ∧ 8 * ((j + 1) * x.lanes) ≤ x.outLen i := by
  have h : (j + 1) * x.lanes ≤ (x.part i).live.length * x.lanes := Nat.mul_le_mul_right x.lanes hj
  have e : (j + 1) * x.lanes = j * x.lanes + x.lanes := Nat.succ_mul _ _
  unfold BrArgs.outLen
  omega

/-! ## From `run_layers` to the loop -/

/-- The number of rows. -/
theorem rowsI_eval {env : Env} {a : Sym} {L : Nat} (hl : env.load 0 (x.v.n 88 96) 8 = BitVec.ofNat 64 L)
    (ha : a.eval env = BitVec.ofNat 64 L) (h0 : 0 < L) (hL : L < 2 ^ 64) :
    (rowsI x.v a).eval env = BitVec.ofNat 64 L ∧ (cNoRowI x.v a).eval env = false := by
  have h : (rowsI x.v a).eval env = BitVec.ofNat 64 L := by
    show (if (SBool.cmp .ult .W64 (.load 0 (x.v.n 88 96) 8) a).eval env then env.load 0 (x.v.n 88 96) 8
      else a.eval env) = _
    rw [hl, ha, ite_self]
  refine ⟨h, ?_⟩
  show (low .W64 (BinOp.apply .and .W64 ((rowsI x.v a).eval env) ((rowsI x.v a).eval env)) ==
    low .W64 (BitVec.ofNat 64 0)) = false
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_ofNat_lt hL, BitVec.toNat_ofNat] at this
  omega

/-- **From `run_layers`' return to the loop of copies.** The part of the output has one row for each live row. -/
theorem copy_start (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (Z : Rowed k D x c m0 i line len st)
    (hi : i < c.stop) : Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s =>
      s.pc = Host.addrOf (k + x.v.n 231 210) ∧
        CRow D x k ka kf kr N0 c m0 γ i line.1 st.data.dmem 0 s.data) st := by
  have hsh := C.at_.shape
  have hc := C.task_lt hi
  have T := hsh.task i hc
  have P := C.at_.words.part i hc
  have hN := C.low_room
  have h0 := C.pre.stack
  have hw61 := Shape.words_le hsh
  have hn0 := hsh.pos
  have hlan : x.lanes ≤ x.words := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hL0 := T.some
  have hdl : (x.part i).live.length * x.lanes < 2 ^ 64 := T.dst ▸ P.dstLen.1
  have hL64 := P.liveLen.1
  have han : (x.aLanes, 8) ∈ x.rs := env_rs (by simp)
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(lowB m0, 216), (x.aLanes, 8)] [1]
    (fun j => if j = 0 then BitVec.ofNat 64 (x.part i).live.length else 0) 0 := ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact C.low_reg
      · rw [List.mem_singleton.mp hp]
        exact (C.region han).1
    · simp only [List.length_cons, List.length_nil] at h2
      rw [List.mem_singleton]
      omega
    · rw [List.mem_singleton.mp hp]
      exact apart_of (by decide) (by simp) fun q h1 h2 => (C.region han).2 q h2 (low_in h0 hN h1)
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ laidW x m0 i (cellOf D c) line.1 → E.load 0 (48 + o) 8 = v := fun h =>
    Frame.loadLow (by rw [hE0]; exact Z.frame) (by rw [hE]; rfl) h
  have l1 : E.load 0 144 8 = x.aLanes := fl (o := 96) (by simp [laidW, bodyW, capW])
  have l2 : E.load 0 136 8 = BitVec.ofNat 64 ((x.part i).live.length * x.lanes) := by
    rw [← T.dst]
    exact fl (o := 88) (by simp [laidW, bodyW, capW])
  have l3 : E.load 0 (x.v.n 88 96) 8 = BitVec.ofNat 64 (x.part i).live.length := by
    rw [show x.v.n 88 96 = 48 + x.v.n 40 48 by cases x.v <;> rfl]
    exact fl (by simp [laidW, bodyW, capW])
  have l4 : E.load 0 72 8 = BitVec.ofNat 64 x.words := fl (o := 24) (by simp [laidW, bodyW, capW])
  have l5 : E.load 1 0 8 = BitVec.ofNat 64 x.lanes := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aLanes) (r := 8) han C.at_.words.lanes (by decide))
  have hm : Match E sI st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨Z.rsp, trivial⟩ trivial trivial ⟨l1.trans (ofInt_zero _), trivial⟩
  have e1 : (BitVec.ofNat 64 ((x.part i).live.length * x.lanes)).toNat = (x.part i).live.length * x.lanes :=
    toNat_ofNat_lt hdl
  have e2 : (BitVec.ofNat 64 x.lanes).toNat = x.lanes := toNat_ofNat_lt (by omega)
  have hq : (x.part i).live.length * x.lanes / x.lanes = (x.part i).live.length := Nat.mul_div_cancel _ hn0
  have hr : (x.part i).live.length * x.lanes % x.lanes = 0 := Nat.mul_mod_left _ _
  have hv0 : E.vars 0 = BitVec.ofNat 64 (x.part i).live.length := by rw [hE]; rfl
  have hv1 : E.vars 1 = 0 := by rw [hE]; rfl
  have hRd : ∀ p ∈ [(lowB m0, 216), (x.aLanes, 8)], ∀ q, InRange p.1 p.2 q → Rd1 D x c m0 γ q := fun p hp q hq => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact rd1_wr (wr1_stk (low_in h0 hN hq))
    · rw [List.mem_singleton.mp hp] at hq
      exact rd_lift (rd_region han hq)
  have hWr : ∀ (r : Nat) (p : BitVec 64 × Nat), [(lowB m0, 216), (x.aLanes, 8)][r]? = some p → r ∉ [1] →
      ∀ q, InRange p.1 p.2 q → Wr1 D x c m0 γ q := fun r p hp hr q hq => by
    rcases r with _ | _ | r
    · cases hp
      exact wr1_stk (low_in h0 hN hq)
    · exact absurd (List.mem_singleton_self _) hr
    · simp at hp
  obtain ⟨S0, S1, hw, ⟨a1, a2, a3⟩, hfin⟩ := wI_ok x.v
  -- from a division's results to the loop
  have fin : ∀ (w : Bool) (st2 : MachineState), st2.pc = Host.addrOf (k + if w then x.v.n 214 194 else x.v.n 220 199) →
      Match E (afterDiv 0 1 S1) st2.data →
      (if w then Sym.var 0 else .un .trunc .W32 (.var 0)).eval E = BitVec.ofNat 64 (x.part i).live.length →
      Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s =>
        s.pc = Host.addrOf (k + x.v.n 231 210) ∧
          CRow D x k ka kf kr N0 c m0 γ i line.1 st.data.dmem 0 s.data) st2 := by
    intro w st2 hpc2 hm2 ha
    obtain ⟨L0, L1, hw2, -, m1, r1⟩ := hfin w
    obtain ⟨hrows, hnone⟩ := rowsI_eval l3 ha hL0 hL64
    subst hE
    refine go C.at_.code hw2 hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc2 hm2 ⟨?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hnone.symm.trans h1) Bool.false_ne_true
    · rintro s ⟨hm', -, hpc'⟩
      have hsame : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := same_leaf hm' hwf m1
      have hk : Kept st.data.dmem s.data.dmem := fun q hq => by rw [hsame]; exact hq
      refine .done _ ⟨hpc', C.move hk fun q _ => hsame q, (regs_get hm' r1 (r := .rsp) (v := .ptr 0 56) (by simp)).trans
        (low_fr m0 8), hm'.df.trans Z.df, (regs_get hm' r1 (r := .rbx) (v := rowsI x.v _) (by simp)).trans hrows,
        (regs_get hm' r1 (r := .rsi) (v := .load 0 72 8) (by simp)).trans l4,
        (regs_get hm' r1 (r := .r12) (v := .bin .mul .W64 (.load 1 0 8) (.lit 8)) (by simp)).trans ?_,
        regs_get hm' r1 (r := .r13) (v := .lit 0) (by simp),
        (regs_get hm' r1 (r := .r14) (v := .reg .r14) (by simp)).trans (Z.r14.trans ?_),
        (regs_get hm' r1 (r := .r15) (v := .load 1 0 8) (by simp)).trans l5,
        Frame.keep Z.frame (fun _ hw => laidW_at hw) fun o _ _ => hsame _, hk, fun q _ => hsame q,
        fun j' h => absurd h (Nat.not_lt_zero _)⟩
      · show BinOp.apply .mul .W64 (Env.load _ 1 0 8) (BitVec.ofNat 64 8) = _
        rw [l5, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
      · rw [Nat.zero_mul]
        exact (BitVec.add_zero _).symm
  have hpc := Z.pc
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial, trivial⟩ hRd hWr hpc hm ⟨?_, ?_, ?_, trivial⟩
  · -- there is a lane
    rintro s ⟨-, ⟨h1, -⟩, -⟩
    exfalso
    have h1 : (low .W64 (BinOp.apply .and .W64 (Env.load _ 1 0 8) (Env.load _ 1 0 8)) ==
      low .W64 (BitVec.ofNat 64 0)) = true := h1
    rw [l5] at h1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    rw [e2, BitVec.toNat_ofNat] at this
    omega
  · -- the 32-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, ⟨hs, -⟩, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs : (low .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (Env.load _ 0 136 8) (Env.load _ 1 0 8))
      (BitVec.ofNat 64 32)) == low .W64 (BitVec.ofNat 64 0)) = true := hs
    have h32 : (x.part i).live.length * x.lanes < 2 ^ 32 ∧ x.lanes < 2 ^ 32 := by
      rw [l2, l5] at hs
      have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
      simp only [BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
      have := congrArg BitVec.toNat hs
      change ((BitVec.ofNat 64 ((x.part i).live.length * x.lanes) ||| BitVec.ofNat 64 x.lanes) >>> 32).toNat =
        (0#64).toNat at this
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, e1, e2, Nat.shiftRight_eq_div_pow] at this
      have h1 : (x.part i).live.length * x.lanes ≤ (x.part i).live.length * x.lanes ||| x.lanes := Nat.left_le_or
      have h2 : x.lanes ≤ (x.part i).live.length * x.lanes ||| x.lanes := by rw [Nat.or_comm]; exact Nat.left_le_or
      simp at this
      omega
    have hL32 : (x.part i).live.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) h32.1
    have h15 : m1.regs.get64 .r15 = BitVec.ofNat 64 x.lanes := (hm1.regs _ _ a2).trans l5
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 ((x.part i).live.length * x.lanes) := (hm1.regs _ _ a1).trans l2
    have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv => by
      rw [toNat_low, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code (code_219 x.v)) hm1
      (by rw [hm1.regs _ _ a3]; rfl) (by
        rw [h15]
        intro h
        have := congrArg BitVec.toNat h
        rw [hlow _ h32.2] at this
        exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hn0))
      (by rw [hv0, udivW, hax, h15, hlow _ h32.1, hlow _ h32.2, hq])
      (by
        rw [hv1, umodW, hax, h15, hlow _ h32.1, hlow _ h32.2, hr]
        rfl)) fun st2 ⟨hpc2, hm2⟩ => ?_
    refine fin false st2 (hpc2.trans (by cases x.v <;> rfl)) hm2 ?_
    show UnOp.apply .trunc .W32 (Env.vars _ 0) = _
    rw [hv0]
    simp only [UnOp.apply]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ext, hlow _ hL32, toNat_ofNat_lt hL64]
  · -- the 64-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, -, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have h15 : m1.regs.get64 .r15 = BitVec.ofNat 64 x.lanes := (hm1.regs _ _ a2).trans l5
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 ((x.part i).live.length * x.lanes) := (hm1.regs _ _ a1).trans l2
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code (code_213 x.v)) hm1
      (by rw [hm1.regs _ _ a3]; rfl) (by
        rw [h15, low_W64]
        intro h
        have := congrArg BitVec.toNat h
        rw [e2] at this
        exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hn0))
      (by rw [hv0, udivW, hax, h15, low_W64, low_W64, e1, e2, hq])
      (by
        rw [hv1, umodW, hax, h15, low_W64, low_W64, e1, e2, hr]
        rfl)) fun st2 ⟨hpc2, hm2⟩ => ?_
    exact fin true st2 (hpc2.trans (by cases x.v <;> rfl)) hm2 hv0

/-! ## The loop -/

/-- **One row**, with its call of `memcpy`: then the next row, or the end of the task. -/
theorem copy_turn {d : DataMem} (hlo : c.start ≤ i) (hi : i < c.stop) (ht : γ.tok c.worker = lineTok line)
    (hfit : x.words ≤ 8 * line.2)
    (hlines : ∀ r ∈ (x.part i).live, ∀ l < x.lanes,
      BytesAt d (off line.1 (8 * (r * x.lanes + l))) (x.row i r l).toBytes)
    (hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64) {j : Nat}
    (hj : j < (x.part i).live.length) (hpc : st.pc = Host.addrOf (k + x.v.n 231 210))
    (A : CRow D x k ka kf kr N0 c m0 γ i line.1 d j st.data) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s =>
      CRow D x k ka kf kr N0 c m0 γ i line.1 d (j + 1) s.data ∧
        (j + 1 < (x.part i).live.length → s.pc = Host.addrOf (k + x.v.n 231 210)) ∧
        (j + 1 = (x.part i).live.length → s.pc = Host.addrOf (k + 22))) st := by
  have C := A.cx
  have hsh := C.at_.shape
  have hc := C.task_lt hi
  have T := hsh.task i hc
  have P := C.at_.words.part i hc
  have h0 := C.pre.stack
  have hn0 := hsh.pos
  have hw61 := Shape.words_le hsh
  have hroom : D.rt.budget + 160 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  have hrlt := T.row _ (List.getElem_mem hj)
  obtain ⟨r, hr⟩ : ∃ r, r = (x.part i).live[j] := ⟨_, rfl⟩
  rw [← hr] at hrlt
  -- the row in the sub-block
  have hrow : r * x.lanes + x.lanes ≤ x.words := by
    have h := Nat.mul_le_mul_right x.lanes hrlt
    rw [Nat.succ_mul] at h
    unfold BrArgs.words
    rwa [Nat.mul_comm x.lanes]
  -- the lines are not at the null address
  have hlne : 0 < line.1.toNat := by
    have hb : lineBlock line ∈ γ.tok c.worker := by rw [ht]; exact mem_lineTok.2 ⟨rfl, by omega⟩
    have h3 : line.1 ≠ 0 := (C.ghost.1.2.1.2.2 _ (C.ghost.2.1 _ C.co.2.2 _ hb)).2.2.1
    exact Nat.pos_of_ne_zero fun h => h3 (BitVec.eq_of_toNat_eq h)
  have hout := row_out (x := x) (i := i) hj
  have honw : (x.part i).dst.toNat + x.outLen i ≤ 2 ^ 64 := C.at_.outNw i hc
  have hlp : ((x.part i).lp, 8 * (x.part i).live.length) ∈ x.rs := part_rs hc (.inr (by simp [BrArgs.taskRs]))
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C.ghost.1.2.2.1 _ hgm
  have hgo : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ scratchRet m0 D.S q := fun q hq hj => by
    refine (C.facts (jWr_stk hj)).2.2.2 _ hgm _ hq ?_
    rw [BarFix.at_off]
    exact BarFix.self q
  -- the entry of the list
  have hent : ∀ q, InRange ((x.part i).lp + BitVec.ofNat 64 (8 * j)) 8 q →
      InRange (x.part i).lp (8 * (x.part i).live.length) q := fun q hq => by
    have h8 : (q - ((x.part i).lp + BitVec.ofNat 64 (8 * j))).toNat < 8 := hq
    rw [← BarFix.at_off ((x.part i).lp + BitVec.ofNat 64 (8 * j)) q, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_ofLt (by omega)
  have hlpr := C.region hlp
  have hlpn : (x.part i).lp.toNat + 8 * (x.part i).live.length ≤ 2 ^ 64 := hlpr.1.2
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 168), (gotAddr "memcpy", 8),
    ((x.part i).lp + BitVec.ofNat 64 (8 * j), 8)] [1, 2] (fun _ => 0) (Host.addrOf (k + x.v.n 246 225)).toBitVec :=
    ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact C.frame_reg
      · exact ⟨g1.1, g2⟩
      · refine ⟨fun t ht => LocalJob.mapped_at hlpr.1.1 (hent _ (ProverAsm.Runtime.inRange_ofLt ht)), ?_⟩
        show ((x.part i).lp + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    · simp only [List.length_cons, List.length_nil] at h2
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact C.frame_apart (show 0 < 8 by decide) hgo
      · exact C.frame_apart (show 0 < 8 by decide) fun q hq => hlpr.2 q (hent q hq)
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hv : ∀ g, E.regs g = reg st.data g := fun g => by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ laidW x m0 i (cellOf D c) line.1 → E.load 0 o 8 = v := fun h => by
    rw [hE]
    exact A.frame.load rfl h
  have l1 : E.load 0 56 8 = (x.part i).lp := fl (by simp [laidW, bodyW, capW])
  have l2 : E.load 0 (x.v.n 48 104) 8 = line.1 := fl (by simp [laidW])
  have l3 : E.load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    rw [hE]
    refine load_addr ?_
    show WordAt st.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact g1
  have l4 : E.load 2 0 8 = BitVec.ofNat 64 r := by
    rw [hE, hr]
    refine ProverX64V3Clmul.Trace.eval_load ?_
    have h := ProverAsm.Bus.X64.wordAt_of_usizeAt (C.usize (P.live j hj) hlp
      (show 8 * j + 8 ≤ 8 * (x.part i).live.length by omega))
    show WordAt st.data.dmem ((x.part i).lp + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h
  have hlive : liveI.eval E = (x.part i).lp + BitVec.ofNat 64 (8 * j) := by
    show BinOp.apply .add .W64 (E.load 0 56 8) (BinOp.apply .mul .W64 (E.regs .r13) (BitVec.ofNat 64 8)) = _
    rw [l1, hv, A.r13, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
  have hm0 : Match E sK st.data := by
    rw [hE] at hlive ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_add m0 0 8).symm, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨hlive.trans (ofInt_zero _), trivial⟩
  have hrowE : rowI.eval E = BitVec.ofNat 64 (r * x.lanes) := by
    show BinOp.apply .mul .W64 (E.load 2 0 8) (E.regs .r15) = _
    rw [l4, hv, A.r15, ProverX64V3Clmul.Trace.mul_apply]
  have hrest : (Sym.bin .sub .W64 (.reg .rsi) rowI).eval E = BitVec.ofNat 64 (x.words - r * x.lanes) := by
    show BinOp.apply .sub .W64 (E.regs .rsi) (rowI.eval E) = _
    rw [hrowE, hv, A.rsi, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega)]
  have hlow : cRowLowI.eval E = false := by
    show (low .W64 (E.regs .rsi)).ult (low .W64 (rowI.eval E)) = false
    rw [low_W64, low_W64, hrowE, hv, A.rsi]
    show decide ((BitVec.ofNat 64 x.words).toNat < (BitVec.ofNat 64 (r * x.lanes)).toNat) = false
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  have hpast : cRowPastI.eval E = false := by
    show ((!(low .W64 (E.regs .r15)).ult (low .W64 ((Sym.bin .sub .W64 (.reg .rsi) rowI).eval E))) &&
      !(low .W64 (E.regs .r15) == low .W64 ((Sym.bin .sub .W64 (.reg .rsi) rowI).eval E))) = false
    rw [low_W64, low_W64, hrest, hv, A.r15, ← Bool.not_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    rintro ⟨h6, h7⟩
    have h6 : decide ((BitVec.ofNat 64 x.lanes).toNat < (BitVec.ofNat 64 (x.words - r * x.lanes)).toNat) = false := h6
    have h6 := of_decide_eq_false h6
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at h6
    rw [show x.words - r * x.lanes = x.lanes by omega, beq_self_eq_true] at h7
    cases h7
  -- the accesses
  have hRd : ∀ p ∈ [(fr m0 0, 168), (gotAddr "memcpy", 8), ((x.part i).lp + BitVec.ofNat 64 (8 * j), 8)],
      ∀ q, InRange p.1 p.2 q → Rd1 D x c m0 γ q := fun p hp q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact rd1_wr (wr1_stk (C.frame_stk hq))
    · exact .inl (.inr ⟨"memcpy", by decide, hq⟩)
    · exact .inl (.inl ⟨_, hlp, hent q hq⟩)
  obtain ⟨S0, S1, S2, hw, ok, hrs⟩ := wK_ok x.v
  have hb0 : E.regions[0]? = some (fr m0 0, 168) := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hrun : Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s => Match E S2 s.data ∧
      s.pc = Kraken.label! "memcpy" ∧ retOf s.data = Host.addrOf (k + x.v.n 246 225)) st := by
    subst hE
    refine go C.at_.code hw hwf ⟨trivial, trivial, rfl, trivial⟩ hRd (fun r p hp hr q hq => ?_) hpc hm0
      ⟨?_, ?_, ?_, trivial⟩
    · rcases r with _ | _ | _ | r
      · cases hp
        exact wr1_stk (C.frame_stk hq)
      · exact absurd (by simp) hr
      · exact absurd (by simp) hr
      · simp at hp
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hlow.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hpast.symm.trans h1) (by decide)
    · rintro s ⟨hm, -, hpc'⟩
      refine .done _ ⟨hm, hpc'.1.trans ?_, hpc'.2⟩
      show Int64.ofBitVec (Env.load _ 1 0 8) = _
      rw [l3]
      exact Int64.ofBitVec_toBitVec _
  refine (toRun hrun).bindR fun s1 ⟨hm, hpc1, hret⟩ => ?_
  obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm hwf hb0 ok
  rw [hE0] at u1 u2 u4
  have hsp : rspOf s1.data = fr m0 0 := by
    refine (regs_get hm hrs List.mem_cons_self).trans ?_
    rw [hE]
    exact (ofInt_zero _).symm
  have C1 := C.move u1 (u2.mono fun q hq => jWr_stk (C.frame_stk hq))
  have hdi : reg s1.data .rdi = (x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes)) :=
    (regs_get hm hrs (r := .rdi) (v := .reg .r14) (by simp)).trans ((hv _).trans A.r14)
  have hsi : reg s1.data .rsi = line.1 + BitVec.ofNat 64 (8 * (r * x.lanes)) := by
    refine (regs_get hm hrs (r := .rsi)
      (v := .bin .add .W64 (.load 0 (x.v.n 48 104) 8) (.bin .mul .W64 rowI (.lit 8))) (by simp)).trans ?_
    show BinOp.apply .add .W64 (E.load 0 (x.v.n 48 104) 8) (BinOp.apply .mul .W64 (rowI.eval E) (BitVec.ofNat 64 8)) = _
    rw [l2, hrowE, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm _ 8]
  have hdx : (reg s1.data .rdx).toNat = 8 * x.lanes := by
    rw [show reg s1.data .rdx = BitVec.ofNat 64 (8 * x.lanes) from
      (regs_get hm hrs (r := .rdx) (v := .reg .r12) (by simp)).trans ((hv _).trans A.r12)]
    exact toNat_ofNat_lt (by omega)
  -- the row in the output, and in the lines
  have din : ∀ q, InRange ((x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes))) (8 * x.lanes) q →
      InRange (x.part i).dst (8 * ((j + 1) * x.lanes)) q := fun q hq => by
    have h8 : (q - ((x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes)))).toNat < 8 * x.lanes := hq
    rw [← BarFix.at_off ((x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes))) q, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_ofLt (by omega)
  have dw : ∀ q, InRange ((x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes))) (8 * x.lanes) q →
      x.W c q ∧ ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q ∧
        ¬ InRange (cellOf D c) scratchCellBytes q := fun q hq =>
    C.dst_w hlo hi (Nat.lt_of_lt_of_le (din q hq) hout.2)
  have lw : ∀ t < 8 * x.lanes, InWords (γ.tok c.worker)
      (line.1 + BitVec.ofNat 64 (8 * (r * x.lanes)) + BitVec.ofNat 64 t) := fun t htt => lines_words ht (by
    rw [ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    unfold lineBytes
    omega)
  have hstkS : ∀ q, scratchRet s1.data D.rt.budget q →
      InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q := fun q hq => by
    unfold scratchRet at hq
    rwa [hsp] at hq
  have hstk : ∀ q, scratchRet s1.data D.rt.budget q → scratchRet m0 D.S q := fun q hq => fr_low h0 hroom (hstkS q hq)
  have hsok : StackOk s1.data D.rt.budget := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
    refine ⟨by rw [hsp, e0]; omega, by rw [hsp, e0]; omega, fun i hi => C1.stk_map (fr_low h0 hroom ?_)⟩
    rw [hsp]
    exact ProverAsm.Runtime.inRange_ofLt hi
  have hpos : 0 < 8 * x.lanes := by omega
  have smp : Mapped s1.data.dmem (line.1 + BitVec.ofNat 64 (8 * (r * x.lanes))) (8 * x.lanes) := fun t htt =>
    (C1.facts (jWr_tok (lw t htt))).2.1
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data D.rt.budget ∧ CallRule s1.data ∧
      (∀ p, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data D.rt.budget p →
        Rd1 D x c m0 γ p) ∧
      ∀ p, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data D.rt.budget p →
        Wr1 D x c m0 γ p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok,
      .of_sub C.pre.align (hsp.trans (fr_zero m0)) (by decide) (hm.df.trans (hdE.trans A.df)), fun p hp => ?_, fun p hp => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact fun t htt => u1 _ (C.facts1 (.inl (dw _ (ProverAsm.Runtime.inRange_ofLt htt)).1)).2.1
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos hpos fun t htt h' => (dw _ h').2.2.1 (lw t htt)
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange hpos (by decide) fun t htt h' => (dw _ h').2.1 ?_
      rw [fr_add]
      exact C.fr_stk (by omega)
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        have h := lw _ hp
        rw [BarFix.at_off] at h
        exact rd1_wr (wr_lift (jWr_tok h))
      · exact rd1_wr (wr1_stk (hstk p hp))
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact .inl (dw p hp).1
      · exact wr1_stk (hstk p hp)
  have hcall := X64.memcpyR_claim (Rd := Rd1 D x c m0 γ) (Wr := Wr1 D x c m0 γ) (Nat.le_refl D.rt.budget) s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.bindR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun t htt h' => (dw _ (ProverAsm.Runtime.inRange_ofLt htt)).2.1 (hstk _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  -- memory over the turn
  have hall : SameOutside st.data.dmem s2.data.dmem fun q =>
      InRange ((x.part i).dst + BitVec.ofNat 64 (8 * (j * x.lanes))) (8 * x.lanes) q ∨ scratchRet m0 D.S q :=
    fun q hq => (hso q fun h' => hq (h'.imp_right fun h' => hstk q (BarFix.toRet h'))).trans
      (u2 q fun h' => hq (.inr (C.frame_stk h')))
  have hkall : Kept st.data.dmem s2.data.dmem := fun q hq => hk2 q (u1 q hq)
  have C2 : Cx D x k ka kf kr N0 c m0 γ s2.data.dmem := C.move1 hkall fun q hq => hall q fun h' =>
    hq (h'.elim (fun h' => .inl (dw q h').1) wr1_stk)
  -- the frame
  have hfr : ∀ o, 8 ≤ o → o < 168 → s2.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h8 ho => by
    have e := u4 o ho (by omega) fun w hw => absurd hw List.not_mem_nil
    rw [fr_add, Nat.zero_add] at e
    refine (hso _ fun h' => ?_).trans e
    rcases h' with h' | h'
    · exact (dw _ h').2.1 (C.fr_stk ho)
    · exact fr_off_low h0 hroom h8 ho (hstkS _ (BarFix.toRet h'))
  have hF2 : Frame (laidW x m0 i (cellOf D c) line.1) m0 s2.data.dmem :=
    Frame.keep A.frame (fun _ hw => laidW_at hw) hfr
  have hreg : ∀ g, calleeSaved g = true → (g, Sym.reg g) ∈ [(Reg64.rsp, Sym.ptr 0 0), (.rdi, .reg .r14),
      (.rsi, .bin .add .W64 (.load 0 (x.v.n 48 104) 8) (.bin .mul .W64 rowI (.lit 8))), (.rdx, .reg .r12),
      (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .bin .add .W64 (.reg .r13) (.lit 1)), (.r14, .reg .r14),
      (.r15, .reg .r15)] → reg s2.data g = reg st.data g := fun g h1 h2 =>
    (hsv g h1).trans ((regs_get hm hrs h2).trans (hv g))
  have h13 : reg s2.data .r13 = BitVec.ofNat 64 (j + 1) := by
    refine (hsv .r13 rfl).trans ((regs_get hm hrs (r := .r13) (v := .bin .add .W64 (.reg .r13) (.lit 1))
      (by simp)).trans ?_)
    show BinOp.apply .add .W64 (E.regs .r13) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hv, A.r13, ← BitVec.ofNat_add]
  have hbx : reg s2.data .rbx = BitVec.ofNat 64 (x.part i).live.length := (hreg .rbx rfl (by simp)).trans A.rbx
  -- the test, and the next turn
  have hwf2 : (wenv s2.data [(fr m0 0, 168)] [0] (fun _ => 0) 0).WFRo :=
    wenv_wf1 (rs := []) (fun p hp => by rw [List.mem_singleton] at hp; rw [hp]; exact C2.frame_reg)
      (fun r h1 h2 => absurd h2 (by simp only [List.length_nil]; omega)) fun p hp => absurd hp List.not_mem_nil
  have hm2 : Match (wenv s2.data [(fr m0 0, 168)] [0] (fun _ => 0) 0) sL s2.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨(hsp2.trans (by rw [hsp])).trans (by rfl), trivial⟩ trivial trivial trivial
  obtain ⟨S3, hw3, m3, r3⟩ := wL_ok x.v
  have hcond : cMoreI.eval (wenv s2.data [(fr m0 0, 168)] [0] (fun _ => 0) 0) =
      decide (j + 1 < (x.part i).live.length) := by
    show (low .W64 (reg s2.data .r13)).ult (low .W64 (reg s2.data .rbx)) = _
    rw [low_W64, low_W64, h13, hbx]
    show decide ((BitVec.ofNat 64 (j + 1)).toNat < (BitVec.ofNat 64 (x.part i).live.length).toNat) = _
    have := P.liveLen.1
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  have fin : ∀ s3 : MachineState, Match (wenv s2.data [(fr m0 0, 168)] [0] (fun _ => 0) 0) S3 s3.data →
      CRow D x k ka kf kr N0 c m0 γ i line.1 d (j + 1) s3.data := fun s3 hm3 => by
    have hd3 : ∀ p, s3.data.dmem.get? p = s2.data.dmem.get? p := same_leaf hm3 hwf2 m3
    have hk3 : Kept s2.data.dmem s3.data.dmem := fun q hq => by rw [hd3]; exact hq
    refine ⟨C2.move hk3 fun q _ => hd3 q, (regs_get hm3 r3 List.mem_cons_self).trans (fr_add m0 0 8), hm3.df.trans hdf2,
      (regs_get hm3 r3 (r := .rbx) (v := .reg .rbx) (by simp)).trans hbx,
      (regs_get hm3 r3 (r := .rsi) (v := .load 0 24 8) (by simp)).trans
        (hF2.load rfl (o := 24) (v := BitVec.ofNat 64 x.words) (by simp [laidW, bodyW, capW])),
      (regs_get hm3 r3 (r := .r12) (v := .reg .r12) (by simp)).trans ((hreg .r12 rfl (by simp)).trans A.r12),
      (regs_get hm3 r3 (r := .r13) (v := .reg .r13) (by simp)).trans h13,
      (regs_get hm3 r3 (r := .r14) (v := .bin .add .W64 (.reg .r12) (.reg .r14)) (by simp)).trans ?_,
      (regs_get hm3 r3 (r := .r15) (v := .reg .r15) (by simp)).trans ((hreg .r15 rfl (by simp)).trans A.r15),
      Frame.keep hF2 (fun _ hw => laidW_at hw) fun o _ _ => hd3 _, fun q hq => hk3 q (hkall q (A.kept q hq)),
      fun q hq => (hd3 q).trans ((hall q fun h' => hq (h'.imp_left (din q))).trans (A.same q fun h' => hq ?_)),
      fun j' hj' h l hl => ?_⟩
    · show BinOp.apply .add .W64 (reg s2.data .r12) (reg s2.data .r14) = _
      rw [ProverX64V3Clmul.Trace.add_apply, (hreg .r12 rfl (by simp)).trans A.r12,
        (hreg .r14 rfl (by simp)).trans A.r14, BitVec.add_comm, ProverAsm.Runtime.add_ofNat_add, hout.1]
    · exact h'.imp_left fun h' => Nat.lt_of_lt_of_le h' (by omega)
    · by_cases e : j' = j
      · -- the row copied
        subst e
        intro t htt
        have ht8 : t < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at htt
        have hsrc := hlines r (by rw [hr]; exact List.getElem_mem hj) l hl t (by
          rwa [ProverAsm.Commit.X64.Keep.length_toBytes])
        have hcpt := hcp (8 * l + t) (by omega)
        have ea : off (x.part i).dst (8 * (j' * x.lanes + l)) + BitVec.ofNat 64 t =
            (x.part i).dst + BitVec.ofNat 64 (8 * (j' * x.lanes)) + BitVec.ofNat 64 (8 * l + t) := by
          rw [off, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add, Nat.mul_add, Nat.add_assoc]
        have eb : off line.1 (8 * (r * x.lanes + l)) + BitVec.ofNat 64 t =
            line.1 + BitVec.ofNat 64 (8 * (r * x.lanes)) + BitVec.ofNat 64 (8 * l + t) := by
          rw [off, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add, Nat.mul_add, Nat.add_assoc]
        rw [eb] at hsrc
        have hlq := lw (8 * l + t) (by omega)
        have hold : s1.data.dmem.get? (line.1 + BitVec.ofNat 64 (8 * (r * x.lanes)) + BitVec.ofNat 64 (8 * l + t)) =
            d.get? (line.1 + BitVec.ofNat 64 (8 * (r * x.lanes)) + BitVec.ofNat 64 (8 * l + t)) := by
          refine (u2 _ fun h' => C.tok_stk hlq (C.frame_stk h')).trans (A.same _ fun h' => h'.elim (fun h' => ?_)
            (C.tok_stk hlq))
          exact (C.dst_w hlo hi (Nat.lt_of_lt_of_le h' (by omega))).2.2.1 hlq
        rw [ea, hd3, hcpt, hold, hsrc]
        simp only [hr]
      · -- a row behind
        have hlt : j' < j := by omega
        have ho := row_out (x := x) (i := i) h
        have hle : 8 * ((j' + 1) * x.lanes) ≤ 8 * (j * x.lanes) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlt)
        intro t htt
        have ht8 : t < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at htt
        refine ((hd3 _).trans (hall _ fun h' => ?_)).trans (A.rows j' hlt h l hl t htt)
        have ein : InRange (x.part i).dst (8 * (j * x.lanes))
            (off (x.part i).dst (8 * (j' * x.lanes + l)) + BitVec.ofNat 64 t) := by
          rw [off, ProverAsm.Runtime.add_ofNat_add]
          exact ProverAsm.Runtime.inRange_ofLt (by omega)
        rcases h' with h' | h'
        · rw [NativeRustcX64.Sym.inRange_iff (by omega)] at ein
          rw [NativeRustcX64.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)] at h'
          omega
        · exact (C.dst_w hlo hi (Nat.lt_of_lt_of_le ein (by omega))).2.1 h'
  refine toRun (go C.at_.code hw3 hwf2 ⟨trivial, trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_)
    (hpc2.trans hret) hm2 ⟨?_, ?_, trivial⟩)
  · rw [List.mem_singleton.mp hp] at hq
    exact rd1_wr (wr1_stk (C.frame_stk hq))
  · have := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at this
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  · rintro s3 ⟨hm3, ⟨h1, -⟩, hpc3⟩
    have h1 : cMoreI.eval _ = true := h1
    rw [hcond, decide_eq_true_iff] at h1
    exact .done _ ⟨fin s3 hm3, fun _ => hpc3, fun h => absurd h1 (by omega)⟩
  · rintro s3 ⟨hm3, ⟨h1, -⟩, hpc3⟩
    have h1 : cMoreI.eval _ = false := h1
    rw [hcond, decide_eq_false_iff_not] at h1
    exact .done _ ⟨fin s3 hm3, fun h => absurd h h1, fun _ => hpc3⟩

/-- **The loop of copies**, from its row `j` to the task's end. -/
theorem copy_rows {d : DataMem} (hlo : c.start ≤ i) (hi : i < c.stop) (ht : γ.tok c.worker = lineTok line)
    (hfit : x.words ≤ 8 * line.2)
    (hlines : ∀ r ∈ (x.part i).live, ∀ l < x.lanes,
      BytesAt d (off line.1 (8 * (r * x.lanes + l))) (x.row i r l).toBytes)
    (hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64) :
    ∀ (n j : Nat) (st : MachineState), n + j + 1 = (x.part i).live.length →
      st.pc = Host.addrOf (k + x.v.n 231 210) → CRow D x k ka kf kr N0 c m0 γ i line.1 d j st.data →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
        (Done D x k ka kf kr N0 c m0 γ i line.1 d) st := by
  intro n
  induction n with
  | zero =>
    intro j st hj hpc A
    refine (copy_turn hlo hi ht hfit hlines hlnw (by omega) hpc A).monoR fun s ⟨B, _, h⟩ => ?_
    have e : j + 1 = (x.part i).live.length := by omega
    have eL : x.outLen i = 8 * ((j + 1) * x.lanes) := by rw [e]; rfl
    exact ⟨B.cx, h e, B.rsp, B.df, B.frame, B.kept, by rw [eL]; exact B.same,
      fun j' h l hl => B.rows j' (by omega) h l hl⟩
  | succ n ih =>
    intro j st hj hpc A
    refine (copy_turn hlo hi ht hfit hlines hlnw (by omega) hpc A).bindR fun s ⟨B, h, _⟩ => ?_
    exact ih (j + 1) s (by omega) (h (by omega)) B

/-- **From `run_layers`' return to the task's end.** -/
theorem rows_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hlo : c.start ≤ i) (hi : i < c.stop)
    (ht : γ.tok c.worker = lineTok line) (Z : Rowed k D x c m0 i line len st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
      (Done D x k ka kf kr N0 c m0 γ i line.1 st.data.dmem) st := by
  have hL := (C.at_.shape.task i (C.task_lt hi)).some
  have hle := Z.scr.2.2.2.1.2
  have hen := Z.enough
  refine (toRun (copy_start C Z hi)).bindR fun s ⟨hpc, A⟩ => ?_
  exact copy_rows hlo hi ht (by omega) Z.rows Z.scr.2.2.2.2.2.2.1
    ((x.part i).live.length - 1) 0 s (by omega) hpc A

/-! ## The end of a task -/

/-- **From a task's end**: the borrow is given back, and there is a next task, or none. -/
theorem back_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop) (hpc : st.pc = Host.addrOf (k + 22))
    (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false) {p : BitVec 64}
    (hF : Frame (laidW x m0 i (cellOf D c) p) m0 st.data.dmem)
    (hscr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe)
      (fun s => Kept st.data.dmem s.data.dmem ∧
        SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧
        s.data.df = false ∧ ScratchAt s.data.dmem (cellOf D c) line ∧
        ((i + 1 < c.stop ∧ s.pc = Host.addrOf (k + 30) ∧ rspOf s.data = fr m0 8 ∧
            reg s.data .rbx = BitVec.ofNat 64 (i + 1) ∧ reg s.data .r13 = x.e ∧ reg s.data .r15 = cellOf D c) ∨
          (i + 1 = c.stop ∧ s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧
            ∀ r, calleeSaved r = true → reg s.data r = reg m0 r))) st := by
  have hstop : c.stop < 2 ^ 64 := by rw [← C.pre.hi]; exact (reg m0 .rdx).isLt
  have hap : Apart (fr m0 0) 168 (cellOf D c) scratchCellBytes := C.frame_apart (by decide) fun q => C.cell_stk
  have hwf : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).WFRo :=
    wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ hap
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ laidW x m0 i (cellOf D c) p →
      (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 0 o 8 = v :=
    fun h => hF.load rfl h
  have hm : Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sM st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      exact hrsp.trans (fr_add m0 0 8).symm
    · exact (fl (o := 16) (v := cellOf D c) (by simp [laidW, bodyW, capW, headW])).trans (ofInt_zero _)
  -- the flag that the code writes is 0
  have lflag : (Sym.bin .add .W64 (.load 1 0 8) (.lit 1)).eval
      (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) = BitVec.ofNat 64 0 := by
    have e : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
        BitVec.ofNat 64 (2 ^ 64 - 1) := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)
      rw [BitVec.add_zero]
      exact hscr.1)
    show BinOp.apply .add .W64 (Env.load _ 1 0 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, e]
    decide
  have lnext : (nextI x.v).eval (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) =
      BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (Env.load _ 0 (x.v.n 80 40) 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, fl (o := x.v.n 80 40) (v := BitVec.ofNat 64 i) (by simp [laidW, bodyW]),
      ← BitVec.ofNat_add]
  have hlast : (cLastI x.v).eval (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) =
      decide (i + 1 = c.stop) := by
    show (low .W64 ((nextI x.v).eval _) == low .W64 (Env.load _ 0 72 8)) = _
    rw [low_W64, low_W64, lnext, fl (o := 72) (v := reg m0 .rdx) (by simp [laidW, bodyW, capW, headW, proW]),
      C.pre.stop, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  -- what both leaves write
  have wr : ∀ {S : SState} {s : MachineState},
      Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) S s.data →
      S.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] →
      ProverX64V3Clmul.Trace.writesIn [1] S = true → Kept st.data.dmem s.data.dmem ∧
        SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧ s.data.df = false ∧
        ScratchAt s.data.dmem (cellOf D c) line := by
    intro S s hm hmem hin1
    have hb1 : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
        some (cellOf D c, scratchCellBytes) := rfl
    have hk : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    refine ⟨hk, fun q hq => ?_, hm.df.trans hdf, ScratchF.scratchAt (len := len) ?_⟩
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten (rs := [1]) hm hwf hin1 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    · refine hscr.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_) ?_
      · refine ProverX64V3Clmul.Ntt.GatheredRun.keep_byte (ws := [(0, 8)]) hm hb1 (by rw [hmem]; decide) hj ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega
      · have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb1 (o := 0) (by decide)
          (ProverX64V3Clmul.Runtime.wroteAt_get (r := 1) (n := 8) (v := .bin .add .W64 (.load 1 0 8) (.lit 1))
            (by rw [hmem]; decide)))
        rw [lflag, BitVec.add_zero] at h
        exact h
  obtain ⟨S0, S1, hw, ⟨m1, i1, r1⟩, m2, i2, r2⟩ := wM_ok x.v
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp _ q hq => ?_) hpc hm
    ⟨?_, ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_wr (jWr_cell hq)
  · rcases r with _ | _ | r
    · cases hp
      exact jWr_stk (C.frame_stk hq)
    · cases hp
      exact jWr_cell hq
    · simp at hp
  · -- the return
    rintro s ⟨hm', ⟨hc, -⟩, hpc'⟩
    obtain ⟨w1, w2, w3, w4⟩ := wr hm' m1 i1
    have hc : (cLastI x.v).eval _ = true := hc
    rw [hlast, decide_eq_true_iff] at hc
    refine .done _ ⟨w1, w2, w3, w4, .inr ⟨hc, ?_, ?_, fun r hr => ?_⟩⟩
    · rw [hpc']
      show Int64.ofBitVec (Env.load _ 0 160 8) = _
      refine ProverX64V3Clmul.Ntt.HandOver.ret_load ?_ hF.ret fun j hj => ?_
      · show fr m0 0 + BitVec.ofNat 64 160 = _
        rw [fr_add]
        exact fr_top m0
      · rw [← hF.ret j hj]
        have h := C.stk_map (C.fr_stk (o := 160 + j) (by omega))
        rwa [← fr_add, fr_top] at h
    · refine (regs_get hm' r1 (r := .rsp) (v := .ptr 0 168) (by simp)).trans ?_
      show fr m0 0 + BitVec.ofNat 64 168 = _
      rw [fr_add, show 0 + 168 = 160 + 8 from rfl, ← fr_add, fr_top]
    · have l : ∀ {r : Reg64} {o : Nat}, (r, Sym.load 0 o 8) ∈ [(Reg64.rsp, Sym.ptr 0 168), (.rbx, .load 0 112 8),
          (.r12, .load 0 120 8), (.r13, .load 0 128 8), (.r14, .load 0 136 8), (.r15, .load 0 144 8),
          (.rbp, .load 0 152 8)] → (o, reg m0 r) ∈ laidW x m0 i (cellOf D c) p → reg s.data r = reg m0 r :=
        fun h1 h2 => (regs_get hm' r1 h1).trans (fl h2)
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact l (o := 112) (by simp) (by simp [laidW, bodyW, capW, headW, proW])
      · exact l (o := 152) (by simp) (by simp [laidW, bodyW, capW, headW, proW])
      · exact l (o := 120) (by simp) (by simp [laidW, bodyW, capW, headW, proW])
      · exact l (o := 128) (by simp) (by simp [laidW, bodyW, capW, headW, proW])
      · exact l (o := 136) (by simp) (by simp [laidW, bodyW, capW, headW, proW])
      · exact l (o := 144) (by simp) (by simp [laidW, bodyW, capW, headW, proW])
  · -- the head
    rintro s ⟨hm', ⟨hc, -⟩, hpc'⟩
    obtain ⟨w1, w2, w3, w4⟩ := wr hm' m2 i2
    have hc : (cLastI x.v).eval _ = false := hc
    rw [hlast, decide_eq_false_iff_not] at hc
    exact .done _ ⟨w1, w2, w3, w4, .inl ⟨by omega, hpc', (regs_get hm' r2 List.mem_cons_self).trans (fr_add m0 0 8),
      (regs_get hm' r2 (r := .rbx) (v := nextI x.v) (by simp)).trans lnext,
      (regs_get hm' r2 (r := .r13) (v := .load 0 64 8) (by simp)).trans (fl (by simp [laidW, bodyW, capW, headW])),
      (regs_get hm' r2 (r := .r15) (v := .load 0 16 8) (by simp)).trans
        (fl (by simp [laidW, bodyW, capW, headW]))⟩⟩

end

end

#guard_axioms rows_run
#guard_axioms back_run

end ProverX64V3Clmul.Ntt.BuiltRows
