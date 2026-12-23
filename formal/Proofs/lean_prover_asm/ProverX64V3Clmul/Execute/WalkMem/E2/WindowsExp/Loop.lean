module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Heap

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): the windows' loop

`for i in 0..count { m.put(bb + at + i, g^window(v, start + i · width, width))? }`, `g_pow` and
`Machine::put` inlined:

| directive | what |
|---|---|
| `1921` (`.LBB484_315`) | `count = 0`: `242`; else `count` to `424(%rsp)`, `bb` to `720(%rsp)`, R14 `0` |
| `1927` (`.LBB484_317`) | the loop's head, `i` in R14 (`AtLoop`) |

The handler's constants (`Win`): `bits_base`'s `Mem` `x0` and base `bb`, the word `v`, the hint
`h`, `at`, `count`, `start`, `width`. Everything the loop keeps from its head to the put (`Core`):
the loop at `s'` with the first `i` windows put, `v`'s lanes `0`, `1` at slots `112`, `120`, lane
`2` in RBX, the hint at slot `96`, `bb` at slot `720` and in RDX, `count` at slot `424`, R14 `i`.
`loop_run` runs the loop to its end (`EndAt`) given the body; `start_step` is `1921`'s walk.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Mem Fault maxCells putEach)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (keeps reg_of_keeps)

@[expose] public section

/-- **The windows' constants**: `bits_base`'s `Mem` `x0` and base `bb`, the value's word `v`, the
hint's address `h`, `at` (`pos`), `count`, `start`, `width`. -/
structure Win where
  x0 : Mem GPow
  v : E
  h : BitVec 64
  bb : Nat
  pos : Nat
  count : Nat
  start : Nat
  width : Nat

/-- The windows' words, `g` to each window. -/
abbrev Win.f (W : Win) : Nat → E := E2.windowOf W.v W.start W.width

/-- **What the loop keeps**, window `t` next: the loop at `s'`, a `Step` from `m`, the locals
kept, the first `t` windows put from `x0` at `bb + at`, the run and the rest of `s`; `v`'s lanes
`0`, `1` at slots `112`, `120`, lane `2` in RBX; the hint at slot `96`; `bb` at slot `720` and in
RDX, `count` at slot `424`; R14 `t`. -/
def Core [Host] (c : Ctx) (s : LS) (L : Nat) (m : MachineData) (W : Win) (t : Nat)
    (d : MachineData) : Prop :=
  ∃ s' : LS, On c s' L d ∧ Step c s s' [] m d ∧ KeepsLocals c true m d ∧
    putEach W.x0 (W.bb + W.pos) t W.f = .ok s'.mem ∧ s'.r = s.r ∧ Same s s' ∧
    WordAt d.dmem (c.slot 112) 8 W.v.c0.lane.toNat ∧
    WordAt d.dmem (c.slot 120) 8 W.v.c1.lane.toNat ∧
    reg d .rbx = BitVec.ofNat 64 W.v.c2.lane.toNat ∧ WordAt d.dmem (c.slot 96) 8 W.h.toNat ∧
    WordAt d.dmem (c.slot 720) 8 W.bb ∧ WordAt d.dmem (c.slot 424) 4 W.count ∧
    reg d .rdx = BitVec.ofNat 64 W.bb ∧ reg d .r14 = BitVec.ofNat 64 t

/-- **At the loop's head** (`.LBB484_317`, 1927), window `t < count` next. -/
def AtLoop [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (W : Win) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1927) ∧ t < W.count ∧ Core c s L m W t st.data

/-- A frame slot's `u32`, written as four bytes. -/
theorem slotWord4 [Kraken.Labels] {c : Ctx} {m' : MachineData} {env : Env} {S : SState}
    (hm : Match env S m') (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {o : Nat}
    (ho : o + 12 ≤ frameBytes) {e : Sym} (hw : ∀ i < 4, findWrite 0 (o + 8 + i) S.mem = some (e, i))
    (hlt : (e.eval env).toNat < 2 ^ 32) : WordAt m'.dmem (c.slot o) 4 (e.eval env).toNat := by
  have hB := hm.bytesAt_write hb0 (o := o + 8) (n := 4) (by omega) hw
  have e0 : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
    simpa using (c.slot_add o 0).symm
  rw [e0] at hB
  exact ProverAsm.Runtime.wordAt_of_digits (by simpa using hlt) fun i hi ↦ by
    have := hB i (by simpa using hi)
    simpa [Sym.byteOf, Nat.pow_mul] using this

/-- `u32` addition below `2^32`. -/
theorem add32_eval [Kraken.Labels] {env : Env} {e1 e2 : Sym} {a b : Nat}
    (h1 : e1.eval env = BitVec.ofNat 64 a) (h2 : e2.eval env = BitVec.ofNat 64 b)
    (hab : a + b < 2 ^ 32) : (Sym.bin .add .W32 e1 e2).eval env = BitVec.ofNat 64 (a + b) := by
  show BinOp.apply .add .W32 (e1.eval env) (e2.eval env) = _
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **`Core` at another machine** of the same memory, RSP, direction flag, RBX, RDX and R14. -/
theorem Core.quiet (hon0 : On c s L m) {W : Win} {t : Nat} {d d' : MachineData}
    (h : Core c s L m W t d) (hd : d'.dmem = d.dmem) (hr : rspOf d' = rspOf d) (hdf : d'.df = d.df)
    (hbx : reg d' .rbx = reg d .rbx) (hdx : reg d' .rdx = reg d .rdx)
    (h14 : reg d' .r14 = reg d .r14) : Core c s L m W t d' := by
  obtain ⟨s', hon, hstep, kl, hput, hr', hsame, w112, w120, hbx0, w96, w720, w424, hdx0, h140⟩ := h
  refine ⟨s', hon.congr hd hr hdf, Step.trans hon0 hon hstep (Step.of_fixed hon
    (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd])
    (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd]; exact kl p hp, hput, hr', hsame,
    by rw [hd]; exact w112, by rw [hd]; exact w120, hbx.trans hbx0, by rw [hd]; exact w96,
    by rw [hd]; exact w720, by rw [hd]; exact w424, hdx.trans hdx0, h14.trans h140⟩

/-- **The loop runs to its end**, given its body: from the head at window `t`, the head at
`t + 1` or the end. -/
theorem loop_run {W : Win}
    (body : ∀ t st, AtLoop c k s L m W t st → Eventually (step1 Host.exe)
      (fun st' ↦ AtLoop c k s L m W (t + 1) st' ∨
        EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f) st') st) :
    ∀ t st, AtLoop c k s L m W t st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f)) st := by
  suffices h : ∀ d t st, W.count - t = d → AtLoop c k s L m W t st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f)) st from
    fun t st ↦ h _ t st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t st hd hA
    refine (body t st hA).bind fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact ih (W.count - (t + 1)) (by have := hA.2.1; omega) (t + 1) st' rfl h'
    · exact .done _ h'

/-- **The loop's start** (1921): `count = 0`, the handler's end (242); else the loop's head at
window `0`. -/
theorem start_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {W : Win}
    (hbb : W.bb + W.pos + W.count ≤ maxCells) {st : MachineState}
    (hA : AtStart c k s L m W.x0 W.v W.h W.bb W.count st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m W 0 st' ∨
      EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f) st') st := by
  obtain ⟨hpc, s1, hon, hstep, kl, hx0, hr, hsame, h112, h120, hrbx, h96, hrdx, hrcx⟩ := hA
  have hbb32 : W.bb < 2 ^ 32 := by unfold maxCells at hbb; omega
  have hn32 : W.count < 2 ^ 32 := by unfold maxCells at hbb; omega
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env BitDecompose.sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨hww0, hff0, hrsp0, hww1, hff1, h728, h432, hrsp1, hr141, hk1⟩ := w1921_leaf
  have hzC : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rcx) (.reg .rcx)) (.lit 0))).eval env =
      decide (W.count = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs .rcx) (env.regs .rcx))
      (BitVec.ofNat 64 0) = _
    rw [show env.regs .rcx = BitVec.ofNat 64 W.count from hrcx]
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
    by_cases h0 : W.count = 0
    · rw [h0]; decide
    · rw [decide_eq_false h0, beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
  refine walk_then hpl w1921 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `count = 0`: no windows.
    have h' : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rcx) (.reg .rcx)) (.lit 0))).eval env =
      true := hc1
    rw [hzC] at h'
    have h0 : W.count = 0 := of_decide_eq_true h'
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp0 hww0 hff0
    refine .done _ (.inr (.inl ⟨kl.trans kl1, .inl ⟨hpc1, s1, hon1, Step.trans hon0 hon hstep hst1,
      ?_, hr, hsame⟩⟩))
    rw [h0, hx0]; rfl
  · have h' : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rcx) (.reg .rcx)) (.lit 0))).eval env =
      false := hc1
    rw [hzC] at h'
    have h0 : W.count ≠ 0 := of_decide_eq_false h'
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp1 hww1 hff1
    have keep : ∀ {o w : Nat}, o + 16 ≤ 424 → WordAt st.data.dmem (c.slot o) 8 w →
        WordAt st1.data.dmem (c.slot o) 8 w := fun ho hw ↦
      hon.slot_kept hwf hm1 hww1 (by simp) (by have : frameBytes = 2696 := rfl; omega) (by decide)
        (by simp [w1921Lim]; omega) hw
    have h720 := Match.slotWord hm1 hb0 (o := 720) (by decide) h728
    rw [show (Sym.reg .rdx).eval env = _ from hrdx, E1.toNat_ofNat_lt (by omega)] at h720
    have h424 := slotWord4 hm1 hb0 (o := 424) (by decide) h432
      (by rw [trunc_eval (show (Sym.reg .rcx).eval env = _ from hrcx) hn32,
        E1.toNat_ofNat_lt (by omega)]; exact hn32)
    rw [trunc_eval (show (Sym.reg .rcx).eval env = _ from hrcx) hn32,
      E1.toNat_ofNat_lt (by omega)] at h424
    exact .done _ (.inl ⟨hpc1, by omega, s1, hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1,
      by rw [hx0]; rfl, hr, hsame, keep (by decide) h112, keep (by decide) h120,
      (reg_of_keeps hm1 hk1 (by simp)).trans hrbx, keep (by decide) h96, h720, h424,
      (reg_of_keeps hm1 hk1 (by simp)).trans hrdx, hm1.regs .r14 _ hr141⟩)

#guard_axioms loop_run
#guard_axioms start_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
