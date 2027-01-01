module

public import ProverX64V3Clmul.Ntt.Transform.HiWalk
public import ProverX64V3Clmul.Ntt.Transform.HaPost
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the inline loop: from directive 1356 to 1414

- `Call.inlCtx`: the loop as a run of `HandOver.loop`: one claim of all tasks, on this thread.
- `Call.HandSet.inlOk`: the loop's hypotheses, from `hand_over`'s setup and the sink's contract for a call alone
  (`SinkSpec`), which is a premise of `TransformSpecOnce`.
- `Call.HandSet.inline`: from 1356 to a stop, or to 1414 with the loop's exit (`HandOver.Exit`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.HandOver (HoArgs)

set_option Elab.async false

@[expose] public section

/-- **The stack that the loop writes**: the return address's slot at the frame's base, and the sink's `Ss` bytes. -/
def Call.InlStk [Kraken.Labels] (c : Call) (Ss : Nat) (q : BitVec 64) : Prop :=
  InRange (c.fbase - BitVec.ofNat 64 Ss) (Ss + 8) q

/-- **The inline loop**, from the machine `m` at 1356: one claim of all tasks. -/
def Call.inlCtx [Kraken.Labels] (c : Call) (Ss : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (m : MachineData) :
    HandOver.Ctx :=
  { toHoArgs := c.hoArgs Ss, L := inlSite, c := ⟨0, c.a.windowRows / 2 ^ c.a.blockLog c.T, 0⟩, σ0 := σ, lines := ls,
    m0 := m, F := c.fbase, Stk := c.InlStk Ss, mf := m.dmem, r0 := reg m }

end

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop} {m : MachineData} {q : BitVec 64}

/-! ## The bytes -/

/-- The loop's stack, as numbers. -/
theorem Pre.inlStk_iff (hp : Pre c) (hSs : Ss + 624 ≤ c.S) :
    c.InlStk Ss q ↔ c.fbase.toNat - Ss ≤ q.toNat ∧ q.toNat < c.fbase.toNat + 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have e : (c.fbase - BitVec.ofNat 64 Ss).toNat = c.fbase.toNat - Ss := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  unfold Call.InlStk
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e]
  omega

/-- The loop's stack is on the call's stack. -/
theorem Pre.inlStk_stk (hp : Pre c) (hSs : Ss + 624 ≤ c.S) (hq : c.InlStk Ss q) : scratchRet c.m0 c.S q := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have h := (hp.inlStk_iff hSs).mp hq
  exact hp.stk_iff.mpr ⟨by omega, by omega⟩

/-- A byte that the runtime may change from this state on may be released since the entry. -/
theorem Call.LateRt.gone_at {W : BitVec 64 → Prop} (L : c.LateRt W σ ls m.dmem) (h : RtMem σ c.T ls
    m.dmem q) : c.RtGone q :=
  L.gone_of (s := m) (fun _ hq => hq) h

/-- **The job's bytes** are not released, in no GOT slot and in no worker's scratch cell. -/
theorem Pre.job_quiet (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hC : c.j.Composes c.J c.H) (hq : JobByte c.J c.H c.m0.dmem q) :
    ¬ c.RtGone q ∧ GotApart q 1 ∧
      ∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  obtain ⟨⟨o1, o2, o3⟩, -⟩ := S0.job q hq
  have hm : (c.m0.dmem.get? q).isSome := by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact hC.mapped _ _ S0.inv hq
    · exact BarFix.mapped (hp.pre.2.2.1.2.2.1.2.2 b (S0.live b hb)).1 hq
  refine ⟨?_, o2, fun i hi hx => o3 i hi (.inl hx)⟩
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact o1 hx
  · exact ProverAsm.Runtime.not_none_of_some hm hx
  · exact o3 i hi (.inr hx)

/-- **The bytes that the loop only reads** are not released, in no GOT slot, in no scratch cell, data memory, and none
of them is the job's. -/
theorem Pre.rs_quiet (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hin : c.InlShared it) (hv : c.SinkOff it) (hq : InRegions (c.hoArgs Ss).rs q) :
    ¬ c.RtGone q ∧ GotApart q 1 ∧ (∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) ∧
      (c.m0.dmem.get? q).isSome ∧ ¬ JobByte c.J c.H c.m0.dmem q := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  rcases hand_rs_cases hp hq with hq | hq | hq
  · have hst := hp.fr_stk hq.1
    exact ⟨hp.stk_gone hs hst, fun l hl i hi hx => hp.pre.2.2.1.2.2.2.2.2 l hl i hi (by rw [eq_one hx]; exact hst),
      fun i hi hx => hs.scr q (cell_region hi hx) hst, hp.stk_some hst, (S0.stk q hst).2⟩
  · obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := hP.2.2.2.2.2.2.1.slot q hq
    have hm : (c.m0.dmem.get? q).isSome := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hsl, -⟩ := hp.pre
      exact BarFix.mapped hsl.1.1 hq
    exact ⟨not_gone h2 hm h4, h3, fun i hi hx => h4 (cell_region hi hx), hm, fun hx => hx.elim (hv.slot q hq) h6⟩
  · obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
    obtain ⟨-, h2, h3, h4, -, -, h7⟩ := hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
    refine ⟨not_gone h2 h7 h4, h3, fun i hi hx => h4 (cell_region hi hx), h7, ?_⟩
    obtain ⟨-, -, -, -, -, -, hwJ, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, hwH, -⟩ := hp.pre
    have e := ProverAsm.Runtime.eq_add_of_inRange hq
    rintro (hj | ⟨b, hb, hx⟩)
    · refine hwJ _ hq ?_
      show c.J (c.a.w + BitVec.ofNat 64 _)
      rw [← e]
      exact hj
    · refine hwH _ hq b hb ?_
      show InRange b.1 b.2 (c.a.w + BitVec.ofNat 64 _)
      rw [← e]
      exact hx

/-- **The rows that the loop hands the sink** are the block's finished rows. -/
theorem Call.HandWin.rows_eq (h : c.HandWin Ss m.dmem) (hp : Pre c) {i : Nat}
    (hi : i < c.a.windowRows / 2 ^ c.a.blockLog c.T) :
    (c.hoArgs Ss).rows m.dmem i = c.blk (c.a.firstRow + i * 2 ^ c.a.blockLog c.T) := by
  have hn := hp.handNum (Ss := Ss)
  have hd : i * 2 ^ c.a.blockLog c.T + 2 ^ c.a.blockLog c.T ≤ c.a.windowRows := by
    obtain ⟨q, hq⟩ := hn.dvd
    have hq : c.a.windowRows = 2 ^ c.a.blockLog c.T * q := hq
    rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at hi
    rw [hq, Nat.mul_comm (2 ^ c.a.blockLog c.T) q, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  refine List.map_congr_left fun y hy => ?_
  have hy : y < 2 ^ c.a.blockLog c.T * c.a.numNtts := List.mem_range.mp hy
  have hr : i * 2 ^ c.a.blockLog c.T + y / c.a.numNtts < c.a.windowRows :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) _) hd
  have hb := h.rows _ hr (y % c.a.numNtts) (Nat.mod_lt _ hp.num_pos)
  rw [← Nat.add_assoc] at hb
  show K.ofLane (UInt64.ofNat (wordOf m.dmem (off c.a.w (8 * ((c.a.firstRow + i * 2 ^ c.a.blockLog c.T +
    y / c.a.numNtts - c.a.firstRow) * c.a.numNtts + y % c.a.numNtts))) 8)) = codewordAt c.a.N c.a.start c.a.lane
      (c.a.firstRow + i * 2 ^ c.a.blockLog c.T + y / c.a.numNtts) (y % c.a.numNtts)
  rw [Nat.add_assoc c.a.firstRow, Nat.add_sub_cancel_left, ← Nat.add_assoc]
  generalize codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + i * 2 ^ c.a.blockLog c.T + y / c.a.numNtts)
    (y % c.a.numNtts) = v at hb ⊢
  have hw : WordAt m.dmem (off c.a.w (8 * ((i * 2 ^ c.a.blockLog c.T + y / c.a.numNtts) * c.a.numNtts +
      y % c.a.numNtts))) 8 v.lane.toNat :=
    ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨UInt64.toNat_lt _, by
      rw [show v.lane.toNat.toUInt64 = v.lane from UInt64.ofNat_toNat]
      exact hb⟩
  rw [hw.2, UInt64.ofNat_toNat]

/-! ## The loop's hypotheses -/

/-- **The call's stack** is what the loop keeps or writes: no byte of the job, of the runtime or of the scratches. -/
theorem Call.HandSet.stk_safe (h : c.HandSet Ss it ls σ m) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hq : scratchRet c.m0 c.S q) :
    ProverX64V3Clmul.Ntt.HandOver.Safe σ c.T ls m c.J c.H q := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have L := h.late.core
  have hg := hp.stk_gone hs hq
  have hj := (S0.stk q hq).2
  obtain ⟨eH, -⟩ := jobByte_same S0.reads h.win.job
  have eH : c.H m.dmem = c.H c.m0.dmem := eH
  exact ⟨fun hx => hj (.inl hx), fun ho => hg (L.own q ho), L.kept q hg (hp.stk_some hq),
    fun b hb hx => hj (.inr ⟨b, show b ∈ c.H c.m0.dmem by rw [← eH]; exact hb, hx⟩),
    fun i hi hx => hg (L.lines i hi q hx)⟩

/-- **The inline loop's hypotheses.** -/
theorem Call.HandSet.inlOk (h : c.HandSet Ss it ls σ m) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hin : c.InlShared it) (hv : c.SinkOff it) (hSs : Ss + 624 ≤ c.S)
    (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) :
    (c.inlCtx Ss σ ls m).Ok := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have L := h.late.core
  have hn := hp.handNum (Ss := Ss)
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  obtain ⟨eH, -⟩ := jobByte_same S0.reads h.win.job
  have eH : c.H m.dmem = c.H c.m0.dmem := eH
  have rs : ∀ q, InRegions (c.hoArgs Ss).rs q → _ := fun q hq => hp.rs_quiet hP hs hin hv hq
  have safe : ∀ q, scratchRet c.m0 c.S q → _ := fun q hq => h.stk_safe hp hP hs hq
  have fr : ∀ {i : Nat}, i < 632 → scratchRet c.m0 c.S (c.fbase + BitVec.ofNat 64 i) := fun hi =>
    hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  have win : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → InRegions (c.hoArgs Ss).rs q := fun q hq =>
    ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, by simp [HoArgs.rs, Call.hoArgs], hq⟩
  -- the bytes that the loop reads lie above its own frame, or off the stack
  have low : ∀ q, InRegions (c.hoArgs Ss).rs q → c.fbase.toNat + 88 ≤ q.toNat ∨ ¬ scratchRet c.m0 c.S q := by
    intro q hq
    rcases hand_rs_cases hp hq with hq | hq | hq
    · exact .inl hq.2.1
    · exact .inr (hP.2.2.2.2.2.2.1.slot q hq).1
    · exact .inr (hp.window_quiet hin hq).2
  -- the runtime's facts of a byte that is not released
  have off : ∀ q, ¬ c.RtGone q → GotApart q 1 →
      (∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) →
      OffRt σ c.T c.sc.tbs c.sc.off ls q := fun q h1 h2 h3 =>
    ⟨fun ho => h1 (L.own q ho), h2, fun i hi hx => hx.elim (h3 i hi) fun hx => h1 (L.lines i hi q hx)⟩
  obtain ⟨-, inv, ready⟩ := hp.job_ready hC h.win.job
  exact {
    lr := hn.lr
    dvdHeld := hn.dvd
    dvdFirst := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, hm, -⟩ := hp.pre
      exact Nat.dvd_trans hn.dvd (Nat.dvd_of_mod_eq_zero hm)
    fh := hn.fh
    nw := hand_nw hp
    rsJ := fun q hq hj => (rs q hq).2.2.2.2 (.inl hj)
    steps := hst
    seq := SinkSeq.of_composes hC S0.reads (fun q hq hj => (rs q (win q hq)).2.2.2.2 (.inl hj)) hfr
    heapReads := S0.reads
    stop_le := Nat.le_refl _
    inv := by
      obtain ⟨w1, w2, w3, w4, w5⟩ := h.win.words
      refine ⟨w1, w2, w3, w4, fun i hi => ?_, w5, inv, fun b hb i hi hx => ?_⟩
      · obtain ⟨r1, -, -, r4, -⟩ := rs _ (win _ (ProverAsm.Runtime.inRange_ofLt hi))
        exact L.kept _ r1 r4
      · refine (rs _ hx).2.2.2.2 (.inr ⟨b, ?_, ProverAsm.Runtime.inRange_ofLt hi⟩)
        rw [← eH]
        exact hb
    ready := fun i _ hi => by
      obtain ⟨b1, b2, b3⟩ := ready i hi
      rw [Call.blk_length] at b3
      refine ⟨b2, b3, ?_⟩
      show c.j.Pre _ ((c.hoArgs Ss).rows m.dmem i) m.dmem
      rw [h.win.rows_eq hp hi]
      exact b1
    rtAt := L.rt
    tls := L.scratch
    heap := fun b hb => by
      have hb0 : b ∈ c.H c.m0.dmem := by rw [← eH]; exact hb
      have hbl := S0.live b hb0
      have hbm := hp.pre.2.2.1.2.2.1.2.2 b hbl
      have quiet : ∀ q, InRange b.1 b.2 q → _ := fun q hq => hp.job_quiet hP hC (.inr ⟨b, hb0, hq⟩)
      have hself : InRange b.1 b.2 b.1 := by simpa [InRange] using hbm.2.2.2.2.1
      refine ⟨L.live b hbl fun i hi e => (quiet b.1 hself).1 (.inr (.inr ⟨i, hi, by rw [← e]; exact hself⟩)),
        fun q hq => ?_⟩
      obtain ⟨a1, a2, a3⟩ := quiet q hq
      exact off q a1 a2 a3
    offRt := fun q hq => by
      rcases hq with hq | hq
      · obtain ⟨r1, r2, r3, -⟩ := rs q hq
        exact off q r1 r2 r3
      · obtain ⟨a1, a2, a3⟩ := hp.job_quiet hP hC (.inl hq)
        exact off q a1 a2 a3
    fresh := fun q hq => S0.src q (L.gone_at hq)
    fsz8 := (by decide : 8 ≤ 16)
    frNw := by
      show c.fbase.toNat + 16 ≤ 2 ^ 64
      omega
    f16 := by
      show c.fbase.toNat % 16 = 8
      have := hp.align
      omega
    ssF := by
      show Ss ≤ c.fbase.toNat
      omega
    frSafe := fun i hi => safe _ (fr (Nat.lt_of_lt_of_le hi (by decide : 16 ≤ 632)))
    frRs := fun i hi hx => by
      have hi : i < 16 := hi
      rcases low _ (ProverX64V3Clmul.Ntt.HandOver.inRegions_of_tail hx) with hx | hx
      · rw [show (c.inlCtx Ss σ ls m).F = c.fbase from rfl, po_add (by omega)] at hx
        omega
      · exact hx (fr (by omega))
    stkSafe := fun q hq => safe q (hp.inlStk_stk hSs hq)
    stkGot := fun q hq l hl i hi hx => hp.pre.2.2.1.2.2.2.2.2 l hl i hi (by
      rw [eq_one hx]
      exact hp.inlStk_stk hSs hq)
    stkRs := fun q hq hx => by
      have h1 := (hp.inlStk_iff hSs).mp hq
      rcases low q hx with hx | hx
      · omega
      · exact hx (hp.inlStk_stk hSs hq)
    stkCell := fun q hq i hi hx => hs.scr q (cell_region hi hx) (hp.inlStk_stk hSs hq)
    slotStk := fun i hi => (hp.inlStk_iff hSs).mpr (by
      show _ ≤ (c.fbase + BitVec.ofNat 64 i).toNat ∧ (c.fbase + BitVec.ofNat 64 i).toNat < _
      rw [po_add (by omega)]
      omega)
    sinkStk := fun q h1 h2 => (hp.inlStk_iff hSs).mpr ⟨h1, Nat.lt_add_right 8 h2⟩ }

/-! ## The run -/

/-- **`hand_over`'s inline loop**, from directive 1356 to 1414. The sink runs on this thread, once for each block. -/
theorem Call.HandSet.inline (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hin : c.InlShared it) (hv : c.SinkOff it) (hSs : Ss + 624 ≤ c.S)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {s : MachineState}
    (h : c.HandSet Ss it ls σ s.data) (hpc : s.pc = Host.addrOf (k + 1356)) :
    Eventually (step1 Host.exe) (fun st => StpS st ∨ st.pc = Host.addrOf (k + 1414) ∧
      ProverX64V3Clmul.Ntt.HandOver.Exit (c.inlCtx Ss σ ls s.data) st.data) s := by
  have O := h.inlOk hp hP hs hin hv hSs hst hC hfr
  have hdv : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := (hp.handNum (Ss := Ss)).dvd
  have hn : 0 < c.a.windowRows / 2 ^ c.a.blockLog c.T := by
    refine Nat.div_pos (Nat.le_of_dvd ?_ hdv) (Nat.two_pow_pos _)
    rw [h.whole]
    exact Nat.two_pow_pos _
  have henv : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 176) 8 (c.fr 88).toNat :=
    ProverAsm.Bus.X64.wordAt_of_usizeAt h.win.words.1.1
  refine (inl_enter hk hp.fr_nw (fun i hi => ?_) hpc h.rsp henv (by rw [h.tasks]; exact hn)).bind
    fun s1 ⟨p1, p2, p3, p4, p5, p6, p7⟩ => ?_
  · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    exact h.late.core.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
  have hE : (c.inlCtx Ss σ ls s.data).E 0 = s.data.dmem := by simp [HandOver.Ctx.E, Call.inlCtx]
  refine ProverX64V3Clmul.Ntt.HandOver.loop O (ProverX64V3Clmul.Ntt.HandOver.sinkSpecR_of_sinkSpec hsink)
    (fun h0 => absurd h0 (Nat.ne_of_gt (Nat.mul_pos hp.num_pos (Nat.two_pow_pos _)))) inlCode hk _ 0 (fun _ => False) σ s1 (Nat.le_refl _)
    ⟨Nat.le_refl _, hn, p6, ?_, p5, p3, fun r hr => p7 r ?_, fun i _ _ => by rw [p2]; rfl, fun q _ => by rw [p2]; rfl,
      fun q _ => by rw [p2]; rfl, ?_, p4.trans h.df⟩ p1 O.readyE_start
  · refine (p7 .r14 (by simp)).trans ?_
    show reg s.data .r14 = BitVec.ofNat 64 (c.a.windowRows / 2 ^ c.a.blockLog c.T)
    rw [← h.tasks, ProverX64V3Clmul.Trace.ofNat_toNat']
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl <;> simp
  · rw [hE, p2]
    exact ProverX64V3Clmul.Ntt.HandOver.acc_start O.seq.refl O.rtAt O.heapLive fun i hi hpos => (O.tls i hi).2.1 hpos

end

end

#guard_axioms Call.HandSet.inlOk
#guard_axioms Call.HandSet.inline

end ProverX64V3Clmul.Ntt.Transform
