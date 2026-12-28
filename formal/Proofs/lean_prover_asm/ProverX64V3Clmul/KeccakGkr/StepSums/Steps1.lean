module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Kit
public import ProverX64V3Clmul.KeccakGkr.StepSums.Code
public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Heavy

/-!
# `step_sums`' sums trampoline: a claim's tasks

The facts at the cuts of the task loop, and its steps, for both instances and under any step relation that takes the claim's confined steps:
`s15` (the next task or the end), `s21` (the chunk's count of tasks, by one of two divisions), `s41` (the chunk's first element and `memset`),
`s69` (the first group, or no group), `s192` (the return).
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR)

/-! ## The facts -/

@[expose] public section

variable [Kraken.Labels]

/-- In task `t` of the claim. -/
structure AtT (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x g d where
  t1 : x.c.start ≤ t
  t2 : t < x.c.stop
  g50 : g 50 = BitVec.ofNat 64 t

/-- In task `t`'s chunk: its `8` blocks, its first element. -/
structure InT (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends AtT x t g d where
  g51 : g 51 = BitVec.ofNat 64 8
  g52 : g 52 = x.y.elA (x.y.lo t)

/-- The buffer at task `t`'s group `G`, block `b`. -/
abbrev Ctx.Buffer (x : Ctx) (t G b : Nat) (d : MachineData) : Prop := x.y.BufAt x.m0.dmem x.c.start t G b d.dmem

/-- A task's start. -/
def P21 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := AtT x t g d ∧ x.Buffer t 0 0 d

/-- The division's result. -/
def P41 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P21 x t g d ∧ g 60 = BitVec.ofNat 64 x.y.tasks ∧ g 61 = BitVec.ofNat 64 0

/-- `memset` returned. -/
def P69 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := InT x t g d ∧ x.Buffer t 0 0 d

/-- A task done. -/
def P15 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := AtT x t g d ∧ x.Buffer (t + 1) 0 0 d

/-- The claim done. -/
def P192 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := Base x g d ∧ x.Buffer x.c.stop 0 0 d

/-- In task `t`'s group `G`. -/
structure InG (x : Ctx) (t G : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends InT x t g d where
  hG : G < x.y.gs.length
  g45 : g 45 = BitVec.ofNat 64 G
  g53 : g 53 = BitVec.ofNat 64 x.y.gs.length
  g54 : g 54 = x.y.elA (x.y.hi t)
  g55 : g 55 = BitVec.ofNat 64 (512 * t)

/-- A group's start: its entry (region `11`). -/
def P98 (x : Ctx) (t G : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InG x t G g d ∧ g 40 = x.y.gp + BitVec.ofNat 64 (24 * G) ∧ x.Buffer t G 0 d

end

public section

/-! ## Values -/

theorem ev_eq [Kraken.Labels] (env : Env) (a b : Sym) : (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  exact beq_eq_decide _ _

theorem ev_ult [Kraken.Labels] (env : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem toNat_ofNat_of {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem elA_add (y : Layout) (a b : Nat) : y.elA (a + b) = y.elA a + BitVec.ofNat 64 (24 * b) := by
  rw [Layout.elA, Layout.elA, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

variable [Kraken.Labels] {L : Lay} {x : Ctx}

/-- The steps, as whole chunks, below the address space. -/
theorem Ok.nums (h : Ok L x) : x.y.n = 512 * x.y.tasks ∧ 0 < x.y.tasks ∧ 24 * x.y.K * x.y.n < 2 ^ 64 ∧ x.y.n < 2 ^ 64 ∧
    x.y.gs.length < 2 ^ 64 := by
  have h9 := h.env.nLog9; have hn := h.env.n_pos
  obtain ⟨q, hq⟩ := x.y.dvd512 h9
  have ht := x.y.tasks_eq h9 hn
  have hN := h.bufN
  unfold NoWrap at hN
  have h64 := LibcWitness.WordAt.lt64 h.env.np
  have e : x.y.n = 512 * x.y.tasks := by rw [ht, hq, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨e, by omega, ?_, h64, LibcWitness.WordAt.lt64 h.env.gv.2⟩
  have e2 : 24 * x.y.K * x.y.n = 24 * x.y.N := by rw [Layout.N, Nat.mul_assoc]
  have hb : 0 < x.y.buf.toNat ∨ x.y.buf.toNat = 0 := by omega
  rw [e2]
  rcases hb with hb | hb
  · omega
  · -- A buffer from address `0` that ends at `2 ^ 64` would hold the claim's stack.
    refine lt_of_le_of_ne (by omega) fun he ↦ ?_
    refine (h.off (rspOf x.m0) ((h.scrR _).2 ⟨by omega, by omega⟩)).2 ?_
    show (rspOf x.m0 - x.y.buf).toNat < 24 * x.y.N
    rw [he]
    exact (rspOf x.m0 - x.y.buf).isLt

omit [Kraken.Labels] in
/-- The buffer at a cut, across a change of memory off the buffer. -/
theorem buffer_congr {t G b : Nat} {d d' : MachineData} (hd : ∀ q, x.Buf q → d'.dmem.get? q = d.dmem.get? q) (h : x.Buffer t G b d) :
    x.Buffer t G b d' := by
  intro e he i hi
  rw [hd _ (x.y.elReg_buf he (x.y.elReg_of_lt (by rwa [toBytes_length] at hi)))]
  exact h e he i hi

theorem cond1 {env : Env} {c : SBool} {b : Bool} (h : CondsOk env [(c, b)]) : c.eval env = b := h.1

/-! ## Reading a leaf -/

/-- A register among a leaf's checked ones. -/
theorem args_reg {A : Cut2} {S : SState} {rs : List (Reg64 × Sym)} {ws : List Write} (h : argsOk A S rs ws = true) {env : Env} {d : MachineData}
    (hm : Match env S d) {r : Reg64} {v : Sym} (hr : (r, v) ∈ rs) : d.regs.get64 r = v.eval env := by
  unfold argsOk at h
  rw [Bool.and_eq_true] at h
  exact hm.regs r v (beq_iff_eq.mp (List.all_eq_true.mp h.1 _ hr))

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **A leaf that writes only the frame**: the job's facts hold, the buffer is as it was. -/
theorem leafF (h : Ok L x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH A P g st) (hB : Base x g st.data) {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {hi : Nat} (hh : hi ≤ fsz L) (hw : writesWithin S [(0, 0, hi)] = true)
    (e : ∀ j, 18 ≤ j → j < 39 → g' j = g j) : Base x g' st'.data ∧ ∀ q, x.Buf q → st'.data.dmem.get? q = st.data.dmem.get? q :=
  ⟨hB.step hA hm hw (fun _ ha ↦ .inl (h.limF hA.fixed hrs hh ha)) e, fun q hq ↦ hm.sameOutside_within hA.wf hw q fun ha ↦
    (h.off q (LibcWitness.scratch_scratchRet (h.limF hA.fixed hrs hh ha))).2 hq⟩

omit [Host] in
theorem frame_le (L : Lay) : 1664 + L.d ≤ fsz L ∧ 1712 + L.d ≤ fsz L := by unfold fsz; omega

variable {code : List Directive} (C : TrampCode L code)

include C

/-- **The next task**, or the claim's end. -/
theorem s15 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c15 L) (P15 x t) g st) :
    Eventually tr (fun st' ↦ (∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c192 L) (P192 x) g' st') ∨
      (t + 1 < x.c.stop ∧ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c21 L) (P21 x (t + 1)) g' st')) st := by
  have hP := hA.p
  have hB := hP.1.toBase
  have ht2 := hP.1.t2
  have hstop : x.c.stop < 2 ^ 64 := by rw [← h.rdx]; exact BitVec.isLt _
  have g3 : g 3 = BitVec.ofNat 64 x.c.stop := by
    rw [← h.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hA.fixed.regs .rdx
  have e1 : BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by
    rw [hP.1.g50, BitVec.ofNat_add]; simp [BinOp.apply, low_W64, ext_W64]
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.w15 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hc' : BitVec.ofNat 64 (t + 1) = g 3 := e1.symm.trans (of_decide_eq_true ((ev_eq _ _ _).symm.trans hc.1))
    have hs : t + 1 = x.c.stop := ofNat_inj (by omega) hstop (hc'.trans g3)
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf [] ((c15 L).envAt k g st.data)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1
      (edge_lim C.ok_w15_end.1) fun j _ _ ↦ rfl
    exact .done _ (.inl ⟨_, edge (B := c192 L) hA hm hpc C.ok_w15_end (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨hB', hs ▸ buffer_congr hb hP.2⟩⟩)
  · rintro st1 ⟨hm, hc, hpc⟩
    have hc' : BitVec.ofNat 64 (t + 1) ≠ g 3 := fun e ↦ of_decide_eq_false ((ev_eq _ _ _).symm.trans hc.1) (e1.trans e)
    have hs : t + 1 ≠ x.c.stop := fun e ↦ hc' (by rw [g3, e])
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf σNextT ((c15 L).envAt k g st.data)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1
      (edge_lim C.ok_w15.1) fun j h1 h2 ↦ by interval_cases j <;> rfl
    have ht1 := hP.1.t1
    exact .done _ (.inr ⟨by omega, _, edge (B := c21 L) hA hm hpc C.ok_w15 (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨{ hB' with t1 := by omega, t2 := by omega, g50 := e1 }, buffer_congr hb hP.2⟩⟩)

omit [Host] C in
/-- The checks of the divisions' ends, for both layouts. -/
theorem div_ok (hL : L = L1 ∨ L = L2) :
    (EdgeOk [] (c34 L) (c35 L) (afterDiv 60 61 (c34 L).S) (limF L) (limF L) ∧ stFree (some 60) (c34 L).S = true ∧
      stFree (some 61) (c34 L).S = true ∧ (c34 L).S.reg .rdx = some (.lit 0) ∧ (c34 L).S.reg .rax = some (.var 32) ∧
      (c34 L).S.reg .rdi = some (.var 31)) ∧
    EdgeOk [] (c40 L) (c41 L) (afterDiv 60 61 (c40 L).S) (limF L) (limF L) ∧ stFree (some 60) (c40 L).S = true ∧
      stFree (some 61) (c40 L).S = true ∧ (c40 L).S.reg .rdx = some (.lit 0) ∧ (c40 L).S.reg .rax = some (.un .trunc .W32 (.var 32)) ∧
      (c40 L).S.reg .rdi = some (.var 31) := by
  rcases hL with rfl | rfl <;> decide +kernel

omit C in
/-- **A division**, at a cut `A` with the quotient and the remainder at ghosts `60` and `61`, then the cut `B`. -/
theorem divE (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t : Nat} {g : Nat → BitVec 64} {st : MachineState} {A B : Cut2}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH A (P21 x t) g st) (hAr : A.rs = rsB L) (hBr : B.rs = rsB L) (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) (hok : EdgeOk [] A B (afterDiv 60 61 A.S) (limF L) (limF L)) (f60 : stFree (some 60) A.S = true)
    (f61 : stFree (some 61) A.S = true) {w : Width} (hw : w = .W32 ∨ w = .W64)
    (hin : [divDir w .rdi].IsInfixAt Host.prog (k + A.i)) (hdx : low w (st.data.regs.get64 .rdx) = 0)
    (hax : (low w (st.data.regs.get64 .rax)).toNat = x.y.n) (hdi : (low w (st.data.regs.get64 .rdi)).toNat = 512) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH B (P41 x t) g' st') st := by
  have hnt := h.nums.1
  have hr : ∀ j, 60 ≤ j → ∀ p ∈ A.rs, p.1 ≠ j := fun j hj p hp ↦ by
    rw [hAr, rsB_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, 60 ≤ j → P21 x t g d → P21 x t (setG g j v) d := by
    intro g d j v hj hP
    have e : ∀ i < 60, setG g j v i = g i := fun i hi ↦ setG_ne (by omega)
    refine ⟨{ hP.1 with g50 := (e 50 (by decide)).trans hP.1.g50, g18 := ?_, g19 := ?_, g20 := ?_, g21 := ?_, g22 := ?_, g23 := ?_, g24 := ?_,
                        g25 := ?_, g26 := ?_, g30 := ?_, g31 := ?_, g32 := ?_, g33 := ?_, g34 := ?_, g35 := ?_, g36 := ?_, g37 := ?_, g38 := ?_ }, hP.2⟩ <;>
      rw [e _ (by decide)]
    exacts [hP.1.g18, hP.1.g19, hP.1.g20, hP.1.g21, hP.1.g22, hP.1.g23, hP.1.g24, hP.1.g25, hP.1.g26, hP.1.g30, hP.1.g31, hP.1.g32, hP.1.g33,
      hP.1.g34, hP.1.g35, hP.1.g36, hP.1.g37, hP.1.g38]
  have h1 := hA.update (P := P21 x t) (j := 60) (x := BitVec.ofNat 64 x.y.tasks) (by decide) (hr 60 (by decide)) f60 (fun _ ↦ Iff.rfl)
    (hset (by decide) hA.p)
  have h2 := h1.update (P := P21 x t) (j := 61) (x := BitVec.ofNat 64 0) (by decide) (hr 61 (by decide)) f61 (fun _ ↦ Iff.rfl)
    (hset (by decide) h1.p)
  have g60 : setG (setG g 60 (BitVec.ofNat 64 x.y.tasks)) 61 (BitVec.ofNat 64 0) 60 = BitVec.ofNat 64 x.y.tasks :=
    (setG_ne (show (60 : Nat) ≠ 61 by decide)).trans setG_eq
  have g61 : setG (setG g 60 (BitVec.ofNat 64 x.y.tasks)) 61 (BitVec.ofNat 64 0) 61 = BitVec.ofNat 64 0 := setG_eq
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  refine Eventually.thenR hl (step_divAcc (i := 60) (j := 61) hw hin h2.m hdx (fun e ↦ by rw [e] at hdi; simp at hdi) ?_ ?_)
    fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  · rw [udivW, hax, hdi, hnt, Nat.mul_div_cancel_left _ (by decide)]
    exact g60
  · rw [umodW, hax, hdi, hnt, Nat.mul_mod_right]
    exact g61
  · obtain ⟨hB', hb⟩ := leafF h (g' := gOf [] (A.envAt k _ d)) h2 h2.p.1.toBase (ex := []) (by rw [hAr, List.append_nil]) hm1 (frame_le L).1
      (edge_lim hok.1) fun j _ _ ↦ rfl
    refine .done _ ⟨_, edge h2 hm1 (by rw [hpc1, hi, Nat.add_assoc]) hok (fun _ h ↦ .inl h) (fresh2_none (by rw [hBr]; exact Nat.le_refl _))
      (fun q hq ↦ by rw [hBa] at hq; cases hq) hBb ⟨⟨{ hB' with t1 := hA.p.1.t1, t2 := hA.p.1.t2, g50 := h2.p.1.g50 }, buffer_congr hb hA.p.2⟩,
        g60, g61⟩⟩

/-- **The count of tasks**, `n / 512`, from a task's start. -/
theorem s21 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c21 L) (P21 x t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c41 L) (P41 x t) g' st') st := by
  have hP := hA.p
  have hB := hP.1.toBase
  have hn := h.nums
  obtain ⟨⟨o1, f1, f2, r1, r2, r3⟩, o2, f3, f4, r4, r5, r6⟩ := div_ok h.hL
  have hn' : (BitVec.ofNat 64 x.y.n).toNat = x.y.n := toNat_ofNat_of hn.2.2.2.1
  -- a cut with `P21`'s facts, after a leaf of this walk
  have next : ∀ {B : Cut2} {S : SState} {st1 : MachineState}, Match ((c21 L).envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + B.i) →
      EdgeOk [] (c21 L) B S (limF L) (limF L) → B.rs = rsB L → B.aliases = [] → B.bounds = [] →
      At2 k x.m0 (fsz L) (x.Out L) noH B (P21 x t) (gOf [] ((c21 L).envAt k g st.data)) st1 := by
    intro B S st1 hm hpc hok hr ha hb'
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf [] ((c21 L).envAt k g st.data)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1
      (edge_lim hok.1) fun j _ _ ↦ rfl
    exact edge hA hm hpc hok (fun _ h ↦ .inl h) (fresh2_none (by rw [hr]; exact Nat.le_refl _)) (fun q hq ↦ by rw [ha] at hq; cases hq) hb'
      ⟨{ hB' with t1 := hP.1.t1, t2 := hP.1.t2, g50 := hP.1.g50 }, buffer_congr hb hP.2⟩
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.w21 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- the chunks' width is not `0`
    rintro st1 ⟨-, hc, -⟩
    have hc' : BinOp.apply .and .W64 (g 31) (g 31) = BitVec.ofNat 64 0 := of_decide_eq_true ((ev_eq _ _ _).symm.trans hc.1)
    rw [hB.g31] at hc'
    exact absurd hc' (by decide)
  · -- `n` below `2 ^ 32`: `divl`
    rintro st1 ⟨hm, hc, hpc⟩
    have h2 := next (B := c40 L) hm hpc C.ok_w21_32 rfl rfl rfl
    have hc' : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 32) (g 31)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 :=
      of_decide_eq_true ((ev_eq _ _ _).symm.trans hc.1)
    have h32 : x.y.n < 2 ^ 32 := by
      rw [hB.g31, hB.g32] at hc'
      have e := congrArg BitVec.toNat hc'
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide, show ∀ (a : BitVec 64) n, a.ushiftRight n = a >>> n from fun _ _ ↦ rfl,
        BitVec.toNat_ushiftRight, BitVec.toNat_or, hn', Nat.shiftRight_eq_div_pow] at e
      have hle : x.y.n ≤ x.y.n ||| (BitVec.ofNat 64 512).toNat := Nat.left_le_or
      have : (x.y.n ||| (BitVec.ofNat 64 512).toNat) / 2 ^ 32 = 0 := e
      omega
    have g32 : gOf [] ((c21 L).envAt k g st.data) 32 = BitVec.ofNat 64 x.y.n := hB.g32
    refine divE h hl h2 rfl rfl rfl rfl rfl o2 f3 f4 (.inl rfl) (placed_infix hp C.d40) ?_ ?_ ?_
    · rw [h2.m.regs .rdx _ r4]; rfl
    · rw [h2.m.regs .rax _ r5]
      show (low .W32 (UnOp.apply .trunc .W32 (gOf [] ((c21 L).envAt k g st.data) 32))).toNat = _
      rw [g32]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rw [h2.m.regs .rdi _ r6]
      show (low .W32 (g 31)).toNat = _
      rw [hB.g31]; rfl
  · rintro st1 ⟨hm, -, hpc⟩
    have h2 := next (B := c34 L) hm hpc C.ok_w21_64 rfl rfl rfl
    refine Eventually.bindR (divE (B := c35 L) h hl h2 rfl rfl rfl rfl rfl o1 f1 f2 (.inr rfl) (placed_infix hp C.d34) ?_ ?_ ?_) fun st2 ⟨g2, h3⟩ ↦ ?_
    · rw [h2.m.regs .rdx _ r1]; rfl
    · rw [h2.m.regs .rax _ r2]
      show (low .W64 (g 32)).toNat = _
      rw [hB.g32, low_W64, hn']
    · rw [h2.m.regs .rdi _ r3]
      show (low .W64 (g 31)).toNat = _
      rw [hB.g31]; rfl
    · refine At2.walkR hl hp h3 (h.cutIn0 h3.fixed h3.p.1.1.toBase rfl rfl) C.w35 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
      rintro st3 ⟨hm3, -, hpc3⟩
      obtain ⟨hB', hb⟩ := leafF h (g' := gOf [] ((c35 L).envAt k g2 st2.data)) h3 h3.p.1.1.toBase (ex := []) (List.append_nil _).symm hm3 (frame_le L).1
        (edge_lim C.ok_w35.1) fun j _ _ ↦ rfl
      exact .done _ ⟨_, edge (B := c41 L) h3 hm3 hpc3 C.ok_w35 (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
        ⟨⟨{ hB' with t1 := h3.p.1.1.t1, t2 := h3.p.1.1.t2, g50 := h3.p.1.1.g50 }, buffer_congr hb h3.p.1.2⟩, h3.p.2⟩⟩

/-- **The return.** -/
theorem s192 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c192 L) (P192 x) g st) :
    Eventually tr (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ Saved x.m0 st'.data ∧ st'.data.df = false ∧
      SameOutside x.m0.dmem st'.data.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Buf q) ∧ x.Buffer x.c.stop 0 0 st'.data) st := by
  have hP := hA.p
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hP.1 rfl rfl) C.w192 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc C.ok_w192
  have hw : writesWithin C.S192 [] = true := by
    have := C.ok_w192; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hs : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hm.sameOutside_within hA.wf hw q fun ⟨_, h, _⟩ ↦ by cases h
  exact .done _ ⟨e1, e2, e3, hm.df.trans hP.1.df, fun q hq ↦ (hs q).trans (hP.1.fr q hq), buffer_congr (fun q _ ↦ hs q) hP.2⟩

end

end ProverX64V3Clmul.KeccakGkr.StepSums
