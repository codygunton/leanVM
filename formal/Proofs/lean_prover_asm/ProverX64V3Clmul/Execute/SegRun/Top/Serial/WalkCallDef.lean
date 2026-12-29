module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Execute.WalkMem.CalleesPart

/-!
# Part of `WalkCall` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCall`:
`frameBase`, `base_toNat`, `constArea_callee`, `le'`, `callee_base`, `nat_apart_shrink`, `R_toNat`, `fb_toNat`, `Nums`, `of_stackOk`, `apart_callee`, `wf_le_srf`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints

/-- `omega` with `2 ^ 64` generalized (rule 34: `omega` must not see the literal). -/
macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

@[expose] public section

/-- The frame's base: the callee's return slot, `8` below RSP in the body. -/
def frameBase [Kraken.Labels] (c : Ctx) : BitVec 64 := c.R - 8#64

end

public section
variable [Kraken.Labels] {c : Ctx}

omit [Kraken.Labels] in
theorem wf_le_srf (S : Nat) : S + walkFrame + 8 ≤ S + segRunFrame + 8 :=
  Nat.add_le_add_right (Nat.add_le_add_left (by decide) S) 8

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

/-- **What is apart from `segments::run`'s stack is apart from the callee's.** -/
theorem Nums.apart_callee {m : MachineData} (hr : rspOf m = frameBase c) {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) :
    Apart a n (rspOf m - BitVec.ofNat 64 (c.S + walkFrame)) (c.S + walkFrame + 8) := by
  rw [hn.callee_base hr]
  unfold Apart at h ⊢
  exact nat_apart_shrink h

end

public section
variable [Kraken.Labels] {c : Ctx} (hn : Nums c)
include hn

/-- **A read-only area of `segments::run`'s is one of the callee's.** -/
theorem Nums.constArea_callee {m : MachineData} (hr : rspOf m = frameBase c) {σ : RtState}
    {a : BitVec 64} {n : Nat} (h : ConstArea σ (c.virt m.dmem) (c.S + segRunFrame) a n) :
    ConstArea σ m (c.S + walkFrame) a n :=
  ⟨h.1, hn.apart_callee hr h.2.1, h.2.2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
