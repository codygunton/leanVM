module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Runtime.LibcWitness.Pool
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a2`: the walks run

The walks of `Walks.lean` run in the environment `aEnv R m` (the frame from `R - 8`, the lookup
`.LCPI520_0`) of a machine `m` whose memory holds what they read (`LoopOk`: the frame mapped, the
lookup's 16 bytes, the reduction constant at `96(%rsp)`).

- `join_run` (6305): `a2 = e + o2` stored at `32(%rsp)`, to 6485 if below `MAX_CELLS`, else 6312;
- `pow_loop` (6345): the loop ends at 6361 with RCX `powAcc r b e` (`Pool.GPowers.powAcc`);
- `pow_entry` (6312): R13D `o2`, the product (6361) with RCX `powAcc 1 2 o2`;
- `prod_run` (6361): `derefB`'s entry (6372) with R12 the product of RBX and RCX (`mul64`).

The loop's arithmetic (`lowBit_eval`, `half_eval`, `done_eval`) is `walk::<Mem>`'s
(`WalkMem.E4.Deref.PowRun`), whose handler runs the same loop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Field.Inv (sqT mulT eval_sqT eval_mulT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_zero powAcc_pos shrd_zero bit0_apply half_apply
  kOf_powAcc)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (spillLabel)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn walk_in)
open ProverX64V3Clmul.Hints (lookupLabels)

@[expose] public section

/-- **The walks' environment** at `m`: the frame from `R - 8` (2808 bytes), the lookup
`.LCPI520_0` (read-only). -/
def aEnv [Kraken.Labels] (R : BitVec 64) (m : MachineData) (ret : BitVec 64 := 0) : Env :=
  LoopEnv.env m [(R - 8#64, 2808)] [(addrOf spillLabel, 16)] [1] ret

/-- **What the walks read**, in `d`: the frame mapped, not wrapping; the lookup's 16 bytes,
16-aligned, not wrapping, apart from the frame; the reduction constant `27` at `96(%rsp)`. -/
structure LoopOk [Kraken.Labels] (R : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d (R - 8#64) 2808 ∧ NoWrap (R - 8#64) 2808
  lk : BytesAt d (addrOf spillLabel) ProverX64V3Clmul.Field.Inv.spillBytes ∧
    (addrOf spillLabel).toNat % 16 = 0 ∧ NoWrap (addrOf spillLabel) 16
  apart : Apart (addrOf spillLabel) 16 (R - 8#64) 2808
  c27 : WordAt d (R + 96#64) 8 27 ∧ WordAt d (R + 104#64) 8 0

/-- **The machine during the walks**: memory `d0`, RSP `R`, the direction flag clear. -/
def Q (R : BitVec 64) (d0 : DataMem) (d : MachineData) : Prop :=
  d.dmem = d0 ∧ rspOf d = R ∧ d.df = false

end

public section

variable [Kraken.Labels] {R : BitVec 64} {m : MachineData}

theorem aEnv_base0 {ret : BitVec 64} : (aEnv R m ret).base 0 = R - 8#64 :=
  Env.base_eq (show (aEnv R m ret).regions[0]? = some (R - 8#64, 2808) from rfl)

theorem aEnv_rsp {ret : BitVec 64} : (Sym.ptr 0 8).eval (aEnv R m ret) = R :=
  (LoopEnv.env_ptr (show [(R - 8#64, 2808)][0]? = some (R - 8#64, 2808) from rfl) 8).trans
    (BitVec.sub_add_cancel _ _)

/-- **The walks' environment is well formed.** -/
theorem aEnv_wf (hL : LoopOk R m.dmem) {ret : BitVec 64} : (aEnv R m ret).WFRo := by
  refine LoopEnv.env_wf (fun r hr ↦ ?_) (fun i j a b hij ha hb ↦ ?_) (fun e he ↦ ?_)
    (fun e he r hr ↦ ?_) fun j j' e e' hne _ hj hj' ↦ ?_
  · rw [List.mem_singleton] at hr; subst hr; exact hL.frame
  · have hi := (List.getElem?_eq_some_iff.mp ha).1
    have hj := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_cons, List.length_nil] at hi hj
    omega
  · rw [List.mem_singleton] at he; subst he
    exact ⟨fun i hi ↦ by
      rw [hL.lk.1 i (by simpa [ProverX64V3Clmul.Field.Inv.spillBytes] using hi)]; rfl,
      hL.lk.2.2⟩
  · rw [List.mem_singleton] at he hr; subst he; subst hr; exact hL.apart
  · have hi := (List.getElem?_eq_some_iff.mp hj).1
    have hi' := (List.getElem?_eq_some_iff.mp hj').1
    simp only [List.length_cons, List.length_nil] at hi hi'
    omega

/-- **The machine matches the walks' state `aS`**, RSP `R`. -/
theorem aEnv_match (hL : LoopOk R m.dmem) (hr : rspOf m = R) {ret : BitVec 64} :
    Match (aEnv R m ret) aS m := by
  set env := LoopEnv.env m [(R - 8#64, 2808)] [(addrOf spillLabel, 16)] [1] ret with henv
  have hb1 : env.regions[1]? = some (addrOf spillLabel, 16) := rfl
  have b0 : env.base 0 = R - 8#64 := aEnv_base0
  refine LoopEnv.env_match (sizes := [2808]) rfl rfl (by rw [hr]; exact (BitVec.sub_add_cancel _ _).symm)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun l hl ↦ ?_) (fun q hq ↦ ?_)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun w hw i hi ↦ ?_)
    (fun _ h ↦ absurd h List.not_mem_nil)
  · rw [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb1
  · rw [List.mem_singleton] at hq; subst hq
    show (BinOp.apply .and .W64 ((Sym.ptr 1 0).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [show (Sym.ptr 1 0).eval env = addrOf spillLabel from
      (eval_ptr hb1 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hL.lk.2.1
    omega
  · simp only [aWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · rw [b0]; exact LoopEnv.known_of_wordAt (FrameAddress.frameW hL.c27.1) rfl hi
    · rw [b0]; exact LoopEnv.known_of_wordAt (FrameAddress.frameW hL.c27.2) rfl hi
    · rw [Env.base_eq hb1]
      show m.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 ProverX64V3Clmul.Field.Inv.spillLo) i)
      rw [hL.lk.1 (0 + i) (by simp [ProverX64V3Clmul.Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
    · rw [Env.base_eq hb1]
      show m.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 ProverX64V3Clmul.Field.Inv.spillHi) i)
      rw [hL.lk.1 (8 + i) (by simp [ProverX64V3Clmul.Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl

/-- **A walk's leaf without stores** keeps `Q`. -/
theorem Q.quiet {d0 : DataMem} (hL : LoopOk R d0) {m' : MachineData} (h : Q R d0 m)
    {ret : BitVec 64} {S : SState} (hm : Match (aEnv R m ret) S m') (hmem : S.mem = [])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : Q R d0 m' :=
  ⟨(hm.dmem_eq_ro (aEnv_wf (h.1 ▸ hL)) hmem).trans h.1, (hm.regs .rsp _ hrsp).trans aEnv_rsp,
    hm.df.trans h.2.2⟩

/-! ## The loop's arithmetic (`walk::<Mem>`'s) -/

theorem lowBit_eval {env : Env} {e : Nat} (h : env.regs .rax = BitVec.ofNat 64 e) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval env =
      decide (e % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [h, bit0_apply]

theorem half_eval {env : Env} {e : Nat} (h : env.regs .rax = BitVec.ofNat 64 e) (he : e < 2 ^ 64)
    (h0 : env.regs .rdx = 0#64) :
    (Sym.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1)).eval env = BitVec.ofNat 64 (e / 2) ∧
      (Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval env = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  refine ⟨?_, ?_⟩
  · show TernOp.apply .shrd .W64 (env.regs .rax) (env.regs .rdx) (BitVec.ofNat 64 1) = _
    rw [h, h0, shrd_zero, half_apply e he]
  · show BinOp.apply .shr .W64 (env.regs .rdx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, h0, hs, low_W64, ext_W64]
    rfl

theorem done_eval {env : Env} {e : Nat} (h : env.regs .rax = BitVec.ofNat 64 e) (he : e < 2 ^ 64)
    (h0 : env.regs .rdx = 0#64) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1))
      (.bin .shr .W64 (.reg .rdx) (.lit 1))) (.lit 0)).eval env = decide (e / 2 = 0) := by
  obtain ⟨h1, h2⟩ := half_eval h he h0
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64
    ((Sym.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1)).eval env)
    ((Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval env)) (BitVec.ofNat 64 0) = _
  rw [h1, h2]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.or_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `o2`'s low half, as `movl %r13d, %eax` leaves it. -/
theorem trunc_eval {env : Env} {o2 : Nat} (h : (env.regs .r13).toNat % 2 ^ 32 = o2) :
    (Sym.un .trunc .W32 (.reg .r13)).eval env = BitVec.ofNat 64 o2 := by
  rw [show (Sym.un .trunc .W32 (.reg .r13)).eval env = UnOp.apply .trunc .W32 (env.regs .r13)
    from rfl, LoopEnv.trunc32_eval, h]

end

/-! ## The walks -/

public section

variable [Host] {E : RunCfg} {k : Nat} {R : BitVec 64} {d0 : DataMem}

/-- **The walks' regions are the run's**: the frame, and the lookup to read. -/
theorem aEnv_in (hR : E.Ok) {z : HCtx} (hI : HIn E z) (hzR : z.R = R) {m : MachineData} {ret : BitVec 64} : OIn E (aEnv R m ret) := by
  subst hzR
  intro r b n hb i hi
  change [(z.R - 8#64, 2808), (addrOf spillLabel, 16)][r]? = some (b, n) at hb
  change E.Rd m.dmem _ ∧ (r ∉ [1] → E.Wr m.dmem _)
  match r with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    exact (hR.stk _ _ (hI.frame _ (inRange_at _ hi))).imp_right fun h _ ↦ h
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    exact ⟨hI.consts _ _ (.inl ⟨spillLabel, by simp [lookupLabels, spillLabel], inRange_at _ hi⟩), fun h ↦ absurd (List.mem_singleton_self _) h⟩
  | r + 2 => simp at hb

/-- **The loop** from its head (6345): RAX `e > 0` (below `2^64`), RDX `0`, RCX `r`, RSI `b`;
the product (6361) with RCX `powAcc r b e`, `Q`, `powKept` kept. -/
theorem pow_loop (hpl : Placed code k) (hR : E.Ok) {z : HCtx} (hI : HIn E z) (hzR : z.R = R) (hL : LoopOk R d0) {G : MachineState → Prop} :
    ∀ e, ∀ {st : MachineState} {r b : BitVec 64}, Q R d0 st.data →
      st.pc = Host.addrOf (k + 6345) → 0 < e → e < 2 ^ 64 →
      reg st.data .rax = BitVec.ofNat 64 e → reg st.data .rdx = 0#64 →
      reg st.data .rcx = r → reg st.data .rsi = b →
      (∀ st' : MachineState, st'.pc = Host.addrOf (k + 6361) → Q R d0 st'.data →
        reg st'.data .rcx = powAcc r b e →
        (∀ x ∈ powKept, reg st'.data x = reg st.data x) → Eventually E.tr G st') →
      Eventually E.tr G st := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro st r b P hpc he0 he64 hax hdx hcx hsi cont
  obtain ⟨-, -, M0, M1, Q0, -⟩ := pow_leaves
  have hL0 : LoopOk R st.data.dmem := P.1 ▸ hL
  -- The multiplication (6345).
  set env := aEnv R st.data with henv
  have hwf : env.WFRo := aEnv_wf hL0
  have hm : Match env aS st.data := aEnv_match hL0 P.2.1
  have hbit := lowBit_eval (env := env) hax
  -- The squaring (6321), from RCX `r'`.
  have sqr : ∀ (st1 : MachineState) (r' : BitVec 64), st1.pc = Host.addrOf (k + 6321) →
      Q R d0 st1.data → reg st1.data .rax = BitVec.ofNat 64 e → reg st1.data .rdx = 0#64 →
      reg st1.data .rcx = r' → reg st1.data .rsi = b →
      powAcc r b e = powAcc r' (ProverAsm.FieldE.square64 b) (e / 2) →
      (∀ x ∈ powKept, reg st1.data x = reg st.data x) → Eventually E.tr G st1 := by
    intro st1 r' hpc1 P1 hax1 hdx1 hcx1 hsi1 hacc hk1
    have hL1 : LoopOk R st1.data.dmem := P1.1 ▸ hL
    set env1 := aEnv R st1.data with henv1
    have hwf1 : env1.WFRo := aEnv_wf hL1
    have hm1 : Match env1 aS st1.data := aEnv_match hL1 P1.2.1
    have hdone := done_eval (env := env1) hax1 he64 hdx1
    obtain ⟨hh1, hh2⟩ := half_eval (env := env1) hax1 he64 hdx1
    obtain ⟨qmem, qrsp, qsi, qax, qdx, qkeep⟩ := Q0
    refine walk_in hR hpl wSqr hwf1 (aEnv_in hR hI hzR) ⟨trivial, trivial, trivial⟩ hpc1 hm1
      ⟨fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, trivial⟩
    all_goals
      have P2 := Q.quiet hL P1 hm2 qmem qrsp
      have hk2 : ∀ x ∈ powKept, reg st2.data x = reg st.data x := fun x hx ↦
        (hm2.regs x _ (qkeep x (List.mem_cons_of_mem _ hx))).trans (hk1 x hx)
      have hcx2 : reg st2.data .rcx = r' := (hm2.regs .rcx _ (qkeep .rcx (by simp))).trans hcx1
      have hc' : SBool.eval env1 _ = _ := hc.1
      rw [hdone] at hc'
    · -- The exponent `0` after halving: the product.
      have h0 : e / 2 = 0 := of_decide_eq_true hc'
      exact cont st2 hpc2 P2 (by rw [hcx2, hacc, h0, powAcc_zero]) hk2
    · -- On: the loop's head with the square and the halved exponent.
      have h0 : e / 2 ≠ 0 := of_decide_eq_false hc'
      refine ih (e / 2) (by omega) P2 hpc2 (by omega) (by omega)
        ((hm2.regs .rax _ qax).trans hh1) ((hm2.regs .rdx _ qdx).trans hh2) hcx2
        (show reg st2.data .rsi = ProverAsm.FieldE.square64 b by
          rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ qsi, eval_sqT, sqP_eq]
          show ProverAsm.FieldE.square64 (env1.regs .rsi) = _
          rw [show env1.regs .rsi = b from hsi1])
        fun st3 hpc3 P3 hcx3 hk3 ↦ cont st3 hpc3 P3 (by rw [hcx3, hacc])
          fun x hx ↦ (hk3 x hx).trans (hk2 x hx)
  obtain ⟨m0mem, m0rsp, m0keep⟩ := M0
  obtain ⟨m1mem, m1rsp, m1cx, m1keep⟩ := M1
  refine walk_in hR hpl wMul hwf (aEnv_in hR hI hzR) ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- The low bit clear: RCX unchanged.
    have hc' : SBool.eval env _ = _ := hc.1
    rw [hbit] at hc'
    have hev : e % 2 = 0 := of_decide_eq_true hc'
    have P1 := Q.quiet hL P hm1 m0mem m0rsp
    have hr : ∀ x ∈ [Reg64.rax, .rcx, .rdx, .rsi] ++ powKept, reg st1.data x = reg st.data x :=
      fun x hx ↦ hm1.regs x _ (m0keep x hx)
    exact sqr st1 r hpc1 P1 ((hr .rax (by simp)).trans hax) ((hr .rdx (by simp)).trans hdx)
      ((hr .rcx (by simp)).trans hcx) ((hr .rsi (by simp)).trans hsi)
      (by rw [powAcc_pos r b (by omega), ite_eq_right (by omega)])
      fun x hx ↦ hr x (List.mem_append_right _ hx)
  · -- The low bit set: RCX times RSI.
    have hc' : SBool.eval env _ = _ := hc.1
    rw [hbit] at hc'
    have hod : e % 2 = 1 := by have := of_decide_eq_false hc'; omega
    have P1 := Q.quiet hL P hm1 m1mem m1rsp
    have hr : ∀ x ∈ [Reg64.rax, .rdx, .rsi] ++ powKept, reg st1.data x = reg st.data x :=
      fun x hx ↦ hm1.regs x _ (m1keep x hx)
    refine sqr st1 (ProverAsm.FieldE.mul64 r b) hpc1 P1 ((hr .rax (by simp)).trans hax)
      ((hr .rdx (by simp)).trans hdx) ?_ ((hr .rsi (by simp)).trans hsi)
      (by rw [powAcc_pos r b (by omega), ite_eq_left hod])
      fun x hx ↦ hr x (List.mem_append_right _ hx)
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ m1cx, eval_mulT]
    show ProverAsm.FieldE.mul64 (env.regs .rcx) (env.regs .rsi) = _
    rw [show env.regs .rcx = r from hcx, show env.regs .rsi = b from hsi]

/-- **`g^o2`** (6312): R13D `o2`; the product (6361) with RCX `powAcc 1 2 o2`, `Q`, `powKept`
kept. -/
theorem pow_entry (hpl : Placed code k) (hR : E.Ok) {z : HCtx} (hI : HIn E z) (hzR : z.R = R) (hL : LoopOk R d0) {st : MachineState} (P : Q R d0 st.data)
    (hpc : st.pc = Host.addrOf (k + 6312)) {o2 : Nat} (ho2 : (reg st.data .r13).toNat % 2 ^ 32 = o2)
    {G : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 6361) → Q R d0 st'.data →
      reg st'.data .rcx = powAcc 1#64 2#64 o2 →
      (∀ x ∈ powKept, reg st'.data x = reg st.data x) → Eventually E.tr G st') :
    Eventually E.tr G st := by
  obtain ⟨L0, L1, -, -, -, -⟩ := pow_leaves
  obtain ⟨l0mem, l0rsp, l0cx, l0keep⟩ := L0
  obtain ⟨l1mem, l1rsp, l1cx, l1ax, l1dx, l1si, l1keep⟩ := L1
  have hL0 : LoopOk R st.data.dmem := P.1 ▸ hL
  set env := aEnv R st.data with henv
  have hwf : env.WFRo := aEnv_wf hL0
  have hm : Match env aS st.data := aEnv_match hL0 P.2.1
  have hlt : o2 < 2 ^ 32 := by rw [← ho2]; exact Nat.mod_lt _ (by decide)
  have hlo : (Sym.un .trunc .W32 (.reg .r13)).eval env = BitVec.ofNat 64 o2 := trunc_eval ho2
  have hz : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .r13) (.reg .r13)) (.lit 0)).eval env =
      decide (o2 = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs .r13) (env.regs .r13))
      (BitVec.ofNat 64 0) = _
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod]
    rw [show env.regs .r13 = reg st.data .r13 from rfl]
    omega
  refine walk_in hR hpl wPow0 hwf (aEnv_in hR hI hzR) ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · have hc' : SBool.eval env _ = _ := hc.1
    rw [hz] at hc'
    have h0 : o2 = 0 := of_decide_eq_true hc'
    refine cont st1 hpc1 (Q.quiet hL P hm1 l0mem l0rsp) ?_ fun x hx ↦ hm1.regs x _ (l0keep x hx)
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ l0cx, h0, powAcc_zero]
    rfl
  · have hc' : SBool.eval env _ = _ := hc.1
    rw [hz] at hc'
    have h0 : o2 ≠ 0 := of_decide_eq_false hc'
    exact pow_loop hpl hR hI hzR hL o2 (Q.quiet hL P hm1 l1mem l1rsp) hpc1 (by omega) (by omega)
      ((hm1.regs .rax _ l1ax).trans hlo) (hm1.regs .rdx _ l1dx) (hm1.regs .rcx _ l1cx)
      (hm1.regs .rsi _ l1si) fun st2 hpc2 P2 hcx2 hk2 ↦ cont st2 hpc2 P2 hcx2
        fun x hx ↦ (hk2 x hx).trans (hm1.regs x _ (l1keep x hx))

/-- **The product** (6361): `derefB`'s entry (6372) with R12 `mul64` of RBX and RCX, `Q`,
`prodKept` kept. -/
theorem prod_run (hpl : Placed code k) (hR : E.Ok) {z : HCtx} (hI : HIn E z) (hzR : z.R = R) (hL : LoopOk R d0) {st : MachineState} (P : Q R d0 st.data)
    (hpc : st.pc = Host.addrOf (k + 6361)) {G : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 6372) → Q R d0 st'.data →
      reg st'.data .r12 = ProverAsm.FieldE.mul64 (reg st.data .rbx) (reg st.data .rcx) →
      (∀ x ∈ prodKept, reg st'.data x = reg st.data x) → Eventually E.tr G st') :
    Eventually E.tr G st := by
  obtain ⟨-, -, -, -, -, ⟨pmem, prsp, p12, pkeep⟩⟩ := pow_leaves
  have hL0 : LoopOk R st.data.dmem := P.1 ▸ hL
  set env := aEnv R st.data with henv
  refine walk_in hR hpl wProd (aEnv_wf (ret := 0) hL0) (aEnv_in hR hI hzR) ⟨trivial, trivial⟩ hpc
    (aEnv_match (ret := 0) hL0 P.2.1)
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  refine cont st1 hpc1 (Q.quiet hL P hm1 pmem prsp) ?_ fun x hx ↦ hm1.regs x _ (pkeep x hx)
  rw [show reg st1.data .r12 = _ from hm1.regs .r12 _ p12, eval_mulT]
  rfl

/-- **`derefA`'s join** (6305): R12 `e` below `2^28`, R13D `o2`; `e + o2` stored at
`32(%rsp)` (its low four bytes `(e + o2) % 2^32`, the frame's other bytes kept), RSP `R`, `powKept` kept: at 6485
if `e + o2 < MAX_CELLS`, else at 6312. -/
theorem join_run (hpl : Placed code k) (hR : E.Ok) {z : HCtx} (hI : HIn E z) (hzR : z.R = R) {st : MachineState} (hL : LoopOk R st.data.dmem)
    (hr : rspOf st.data = R) (hdf : st.data.df = false)
    (hpc : st.pc = Host.addrOf (k + 6305)) {e o2 : Nat} (he : e < 2 ^ 28)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 e) (ho2 : (reg st.data .r13).toNat % 2 ^ 32 = o2)
    {G : MachineState → Prop}
    (cont : ∀ st' : MachineState, (st'.pc = Host.addrOf (k + 6485) ∧ e + o2 < 2 ^ 28 ∨
        st'.pc = Host.addrOf (k + 6312) ∧ ¬ e + o2 < 2 ^ 28) →
      rspOf st'.data = R → st'.data.df = false →
      WordAt st'.data.dmem (R - 8#64 + BitVec.ofNat 64 40) 4 ((e + o2) % 2 ^ 32) →
      Kept st.data.dmem st'.data.dmem →
      (∀ p, ¬ ((R - 8#64).toNat + 40 ≤ p.toNat ∧ p.toNat < (R - 8#64).toNat + 48) →
        st'.data.dmem.get? p = st.data.dmem.get? p) →
      (∀ x ∈ powKept, reg st'.data x = reg st.data x) → Eventually E.tr G st') :
    Eventually E.tr G st := by
  obtain ⟨jrsp, jkeep, jw, jfind⟩ := join_leaf
  set env := aEnv R st.data with henv
  have hwf : env.WFRo := aEnv_wf hL
  have hlt : o2 < 2 ^ 32 := by rw [← ho2]; exact Nat.mod_lt _ (by decide)
  have hsum : sumS.eval env = BitVec.ofNat 64 (e + o2) := by
    show BinOp.apply .add .W64 ((Sym.un .trunc .W32 (.reg .r12)).eval env)
      ((Sym.un .trunc .W32 (.reg .r13)).eval env) = _
    rw [trunc_eval ho2, show (Sym.un .trunc .W32 (.reg .r12)).eval env =
      UnOp.apply .trunc .W32 (env.regs .r12) from rfl, LoopEnv.trunc32_eval,
      show env.regs .r12 = BitVec.ofNat 64 e from h12, LoopEnv.toNat_ofNat64 (by omega),
      Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hcond : ∀ b : Bool, CondsOk env [((SBool.cmp .ult .W64 sumS (.lit 268435455)).or
      (SBool.cmp .eq .W64 sumS (.lit 268435455)), b)] → (b = decide (e + o2 < 2 ^ 28)) := by
    intro b hc
    have hc' : ((SBool.cmp .ult .W64 sumS (.lit 268435455)).or
      (SBool.cmp .eq .W64 sumS (.lit 268435455))).eval env = b := hc.1
    rw [← hc']
    show (CmpOp.apply .ult .W64 (sumS.eval env) (BitVec.ofNat 64 268435455) ||
      CmpOp.apply .eq .W64 (sumS.eval env) (BitVec.ofNat 64 268435455)) = _
    rw [hsum, LoopEnv.le64_apply, LoopEnv.toNat_ofNat64 (by omega),
      LoopEnv.toNat_ofNat64 (by decide)]
    simp only [decide_eq_decide]
    omega
  have leaf : ∀ st' : MachineState, Match env wJoin.S0 st'.data →
      rspOf st'.data = R ∧ st'.data.df = false ∧
      WordAt st'.data.dmem (R - 8#64 + BitVec.ofNat 64 40) 4 ((e + o2) % 2 ^ 32) ∧
      Kept st.data.dmem st'.data.dmem ∧
      (∀ p, ¬ ((R - 8#64).toNat + 40 ≤ p.toNat ∧ p.toNat < (R - 8#64).toNat + 48) →
        st'.data.dmem.get? p = st.data.dmem.get? p) ∧
      ∀ x ∈ powKept, reg st'.data x = reg st.data x := fun st' hm' ↦ by
    refine ⟨(hm'.regs .rsp _ jrsp).trans aEnv_rsp, hm'.df.trans hdf,
      ProverAsm.Runtime.LibcWitness.wordAt_of_write hm' (r := 0) (n := 4) (sz := 2808) rfl
        (by decide) (fun i hi ↦ jfind i (by omega)) (by rw [hsum, LoopEnv.toNat_ofNat64 (by omega)]; norm_num),
      hm'.kept_ro hwf,
      fun p hp ↦ hm'.sameOutside_within hwf jw p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_,
      fun x hx ↦ hm'.regs x _ (jkeep x hx)⟩
    rw [List.mem_singleton] at hq
    subst hq
    have hb' : env.regions[0]? = some (R - 8#64, 2808) := rfl
    rw [hb'] at hb
    cases hb
    exact hp ⟨h1, h2⟩
  refine walk_in hR hpl wJoin hwf (aEnv_in hR hI hzR) ⟨trivial, trivial, trivial⟩ hpc (aEnv_match hL hr)
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  all_goals obtain ⟨r1, d1, w1, kp1, k1, kk1⟩ := leaf st1 hm1
  · have hb := hcond true hc
    exact cont st1 (.inl ⟨hpc1, of_decide_eq_true hb.symm⟩) r1 d1 w1 kp1 k1 kk1
  · have hb := hcond false hc
    exact cont st1 (.inr ⟨hpc1, of_decide_eq_false hb.symm⟩) r1 d1 w1 kp1 k1 kk1

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A2
