module

public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts

/-!
# `segments::run`'s calls of `walk::<Mem>` (x86-64)

Part (a) calls `walk(plan, m, run, steps, stop)` four times (directives 55, 97, 372, 1133), each from
the frame with RSP `R` (`Ctx.R`): RDI the result's 104 bytes in the frame at `R + 1024`, RSI the
plan, RDX, RCX, R8 the objects, R9 the `Stop` at `R + 1744` in the frame; at the callee's entry RSP is
the frame's base `R - 8` (the return address there). `CallAt c m` is that machine.

`walkPre_of`: at such a call, `segments::run`'s precondition on the entry's machine with the current
memory (`SegRunPre` at `c.virt`) gives `walk::<Mem>`'s (`WalkMemPre`). The callee's stack,
`S + walkFrame` bytes below the frame's base, ends where `segments::run`'s ends (`segRunFrame` is
`2448 + walkFrame`), and the frame lies in `segments::run`'s stack (`InStack`): what `SegRunPre` says
apart from `segments::run`'s stack is apart from the callee's and from the result and the stop.
The frame is apart from every live block (`StackOffLive`, `hsl`). `SegRunPre` does not say that the
cells' and pcs' counts are the steps' (`WalkMemPre.cnts`): the call takes it (`hcnts`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Plan)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes)

open ProverX64V3Clmul.Hints

/-- `omega` with `2 ^ 64` generalized (rule 34: `omega` must not see the literal). -/
macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

@[expose] public section

/-- The frame's base: the callee's return slot, `8` below RSP in the body. -/
def frameBase [Kraken.Labels] (c : Ctx) : BitVec 64 := c.R - 8#64

/-- `segments::run`'s stack, from the entry: `S + segRunFrame` bytes below its RSP and the return
address. -/
def InStack [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := scratchRet c.m0 (c.S + segRunFrame) p

end

/-! ## The stacks as numbers -/

public section

variable [Kraken.Labels] {c : Ctx}

omit [Kraken.Labels] in
theorem srf_eq : segRunFrame = 5136 := rfl

omit [Kraken.Labels] in
theorem wf_eq : walkFrame = 2688 := rfl

/-! ## Arithmetic without `2 ^ 64` (rule 34: `omega` must not see the literal) -/

omit [Kraken.Labels] in
theorem nat_sub_add_le {s t N : Nat} (h : t ≤ s) (h2 : s + 8 ≤ N) : s - t + (t + 8) ≤ N := by
  omega

omit [Kraken.Labels] in
theorem wf_le_srf (S : Nat) : S + walkFrame + 8 ≤ S + segRunFrame + 8 :=
  Nat.add_le_add_right (Nat.add_le_add_left (by decide) S) 8

omit [Kraken.Labels] in
theorem nat_sub_add_le' {s S N : Nat} (h : S + segRunFrame ≤ s) (h2 : s + 8 ≤ N) :
    s - (S + segRunFrame) + (S + walkFrame + 8) ≤ N :=
  calc s - (S + segRunFrame) + (S + walkFrame + 8)
      ≤ s - (S + segRunFrame) + (S + segRunFrame + 8) := Nat.add_le_add_left (wf_le_srf S) _
    _ = s + 8 := by rw [← Nat.add_assoc, Nat.sub_add_cancel h]
    _ ≤ N := h2

omit [Kraken.Labels] in
theorem nat_stack_iff {s t q : Nat} (h : t ≤ s) :
    s - t ≤ q ∧ q < s - t + (t + 8) ↔ s - t ≤ q ∧ q < s + 8 := by
  omega

omit [Kraken.Labels] in
theorem nat_callee_iff {s S q : Nat} (h : S + segRunFrame ≤ s) :
    s - (S + segRunFrame) ≤ q ∧ q < s - (S + segRunFrame) + (S + walkFrame + 8) ↔
      s - (S + segRunFrame) ≤ q ∧ q < s - 2440 := by
  have := srf_eq; have := wf_eq; omega

omit [Kraken.Labels] in
theorem nat_apart_shrink {b x n S : Nat} (h : x + n ≤ b ∨ b + (S + segRunFrame + 8) ≤ x) :
    x + n ≤ b ∨ b + (S + walkFrame + 8) ≤ x :=
  h.imp_right fun h' => Nat.le_trans (Nat.add_le_add_left (wf_le_srf S) b) h'

/-- The stack's numbers: room for `segRunFrame` and the return address. -/
structure Nums [Kraken.Labels] (c : Ctx) : Prop where
  le : c.S + segRunFrame ≤ (rspOf c.m0).toNat
  top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64

theorem Nums.of_stackOk {d : DataMem} (h : StackOk (c.virt d) (c.S + segRunFrame)) : Nums c :=
  ⟨h.1, h.2.1⟩

variable (hn : Nums c)

include hn

theorem Nums.le' : c.S + 5136 ≤ (rspOf c.m0).toNat := hn.le

theorem Nums.R_toNat : (Ctx.R c).toNat = (rspOf c.m0).toNat - 2440 := by
  have := hn.le'
  exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := rspOf c.m0) (S := 2440) (by omega64)

theorem Nums.fb_toNat : (frameBase c).toNat = (rspOf c.m0).toNat - 2448 := by
  have := hn.le'
  have hR := hn.R_toNat
  unfold frameBase
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := Ctx.R c) (S := 8) (by omega64), hR]
  omega64

/-- The base of `segments::run`'s stack, as a number. -/
theorem Nums.base_toNat :
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + segRunFrame) :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hn.le

/-- **The callee's stack ends where `segments::run`'s does.** -/
theorem Nums.callee_base {m : MachineData} (hr : rspOf m = frameBase c) :
    rspOf m - BitVec.ofNat 64 (c.S + walkFrame) = rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) := by
  have := hn.le'
  have hf : c.S + walkFrame ≤ (rspOf m).toNat := by
    rw [hr, hn.fb_toNat]; show c.S + 2688 ≤ _; omega64
  apply BitVec.eq_of_toNat_eq
  rw [hn.base_toNat, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hf, hr, hn.fb_toNat]
  show _ - (c.S + 2688) = _ - (c.S + 5136)
  omega64

/-- `segments::run`'s stack, as an interval. -/
theorem Nums.inStack_iff {p : BitVec 64} :
    InStack c p ↔ (rspOf c.m0).toNat - (c.S + segRunFrame) ≤ p.toNat ∧
      p.toNat < (rspOf c.m0).toNat + 8 := by
  have hb := hn.base_toNat
  have hnw : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat + (c.S + segRunFrame + 8) ≤
      2 ^ 64 := by rw [hb]; exact nat_sub_add_le hn.le hn.top
  unfold InStack scratchRet
  rw [inRange_iff hnw, hb]
  exact nat_stack_iff hn.le

/-- The callee's stack, as an interval: below the frame's top. -/
theorem Nums.calleeStack_iff {m : MachineData} (hr : rspOf m = frameBase c) {p : BitVec 64} :
    scratchRet m (c.S + walkFrame) p ↔ (rspOf c.m0).toNat - (c.S + segRunFrame) ≤ p.toNat ∧
      p.toNat < (rspOf c.m0).toNat - 2440 := by
  have hb := hn.base_toNat
  have hnw : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat + (c.S + walkFrame + 8) ≤
      2 ^ 64 := by rw [hb]; exact nat_sub_add_le' hn.le hn.top
  unfold scratchRet
  rw [hn.callee_base hr, inRange_iff hnw, hb]
  exact nat_callee_iff hn.le

/-- The callee's stack is in `segments::run`'s. -/
theorem Nums.inStack_of_callee {m : MachineData} (hr : rspOf m = frameBase c) {p : BitVec 64}
    (h : scratchRet m (c.S + walkFrame) p) : InStack c p := by
  rw [hn.calleeStack_iff hr] at h
  rw [hn.inStack_iff]
  omega64

/-- **What is apart from `segments::run`'s stack is apart from the callee's.** -/
theorem Nums.apart_callee {m : MachineData} (hr : rspOf m = frameBase c) {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) :
    Apart a n (rspOf m - BitVec.ofNat 64 (c.S + walkFrame)) (c.S + walkFrame + 8) := by
  rw [hn.callee_base hr]
  unfold Apart at h ⊢
  exact nat_apart_shrink h

end

/-! ## Bytes of the frame and of the stack -/

public section

variable [Kraken.Labels] {c : Ctx} (hn : Nums c)

include hn

/-- **A read-only area of `segments::run`'s is one of the callee's.** -/
theorem Nums.constArea_callee {m : MachineData} (hr : rspOf m = frameBase c) {σ : RtState}
    {a : BitVec 64} {n : Nat} (h : ConstArea σ (c.virt m.dmem) (c.S + segRunFrame) a n) :
    ConstArea σ m (c.S + walkFrame) a n :=
  ⟨h.1, hn.apart_callee hr h.2.1, h.2.2⟩

end

/-! ## What the walk writes -/

public section

variable [Kraken.Labels] {c : Ctx}

end

/-! ## `walk::<Mem>`'s precondition -/

section

variable {α : Type} (a b c d e : α) (l : List α)

end

public section

variable [Host] {c : Ctx}

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
