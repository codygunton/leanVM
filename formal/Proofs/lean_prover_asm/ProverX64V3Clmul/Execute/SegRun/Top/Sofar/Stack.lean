module

public import ProverAsm.Commit.X64.Mem
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `segments::run` by its cuts (x86-64): the call's stack at a cut

The bytes below the entry's RSP at a cut (`Sofar`): the frame, the callees' stack below it, all inside the
call's scratch stack (`S + segRunFrame` bytes), data memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (InRange.exists inRange_sub not_inRange_of_apart' Apart.symm toNat_sub_ofNat)

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

omit [Host] in
/-- `n` bytes below `x` and the 8 at `x`, not wrapping. -/
theorem noWrap_below {x : BitVec 64} {n : Nat} (h1 : n ≤ x.toNat) (h2 : NoWrap x 8) :
    NoWrap (x - BitVec.ofNat 64 n) (n + 8) := by
  unfold NoWrap at h2 ⊢
  rw [toNat_sub_ofNat h1]
  omega

/-- The entry's RSP above the call's stack, the return address below `2 ^ 64`. -/
theorem Sofar.stk (h : Sofar c σ lv tb d) :
    c.S + segRunFrame ≤ (rspOf c.m0).toNat ∧ NoWrap (rspOf c.m0) 8 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rtPre
  exact ⟨h1, h2⟩

/-- The stack below the entry's RSP: `S + segRunFrame` bytes and the return address, not
wrapping. -/
theorem Sofar.stack_noWrap (h : Sofar c σ lv tb d) :
    NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
  obtain ⟨h1, h2⟩ := h.stk
  exact noWrap_below h1 h2

/-! ## The stack below the body

`R` is `2440` below the entry's RSP; a call from the body is made at RSP `R - 8`, with
`S + walkFrame` bytes of stack below it: down to `sb`, the bottom of the entry's scratch stack
(`S + segRunFrame` bytes, `segRunFrame = 2448 + walkFrame`). -/

/-- The bottom of the entry's scratch stack. -/
abbrev Ctx.sb (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)

/-- **A call's own stack** from the body: `S + walkFrame` bytes below `R - 8` and the return
address's 8 bytes at `R - 8`. -/
@[expose] def Ctx.callStk (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame)) (c.S + WalkMem.walkFrame + 8) p

omit [Host] in
theorem segRunFrame_eq : segRunFrame = 2448 + WalkMem.walkFrame := rfl

/-- `R - 8`, the return address's slot of a call from the body: `2448` below the entry's RSP. -/
theorem Ctx.R_sub8 (c : Ctx) : c.R - 8#64 = rspOf c.m0 - BitVec.ofNat 64 2448 := by
  rw [Ctx.R, BitVec.sub_sub]
  rfl

/-- A call's stack starts at the bottom of the entry's scratch stack. -/
theorem Ctx.callStk_base (c : Ctx) :
    c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame) = c.sb := by
  rw [c.R_sub8, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_left_comm, ← segRunFrame_eq]

/-- The places, as numbers. -/
theorem Sofar.toNats (h : Sofar c σ lv tb d) :
    c.sb.toNat = (rspOf c.m0).toNat - (c.S + segRunFrame) ∧
    (c.R - 8#64).toNat = (rspOf c.m0).toNat - 2448 ∧ c.R.toNat = (rspOf c.m0).toNat - 2440 ∧
    c.S + segRunFrame ≤ (rspOf c.m0).toNat ∧ NoWrap (rspOf c.m0) 8 := by
  obtain ⟨h1, h2⟩ := h.stk
  have hn := segRunFrame_eq
  refine ⟨toNat_sub_ofNat h1, ?_, toNat_sub_ofNat (by omega), h1, h2⟩
  rw [c.R_sub8]
  exact toNat_sub_ofNat (by omega)

/-- A call's own stack is the body's scratch stack. -/
theorem Ctx.call_scratch (c : Ctx) {p : BitVec 64} (hp : c.callStk p) :
    scratch c.m0 (c.S + segRunFrame) p := by
  unfold Ctx.callStk at hp
  rw [c.callStk_base] at hp
  exact inRange_sub hp (Nat.le_refl _) (Nat.add_le_add_left (by rw [segRunFrame_eq]; omega) _)

/-- **The frame is on the stack**: `R - 8`'s `2456` bytes (the frame and the return address)
are among the entry's scratch stack and return address. -/
theorem Sofar.frame_stack (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange (c.R - 8#64) 2456 p) :
    scratchRet c.m0 (c.S + segRunFrame) p := by
  obtain ⟨hsb, hR8, -, h1, -⟩ := h.toNats
  have hn := segRunFrame_eq
  refine inRange_sub (b := c.sb) hp ?_ ?_ <;> rw [hsb, hR8] <;> omega

/-- The return address's slot of a call from the body is on the call's own stack. -/
theorem Sofar.ret_callStk (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange (c.R - 8#64) 8 p) :
    c.callStk p := by
  obtain ⟨hsb, hR8, -, h1, -⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold Ctx.callStk
  rw [c.callStk_base]
  refine inRange_sub hp ?_ ?_ <;> rw [hsb, hR8] <;> omega

/-- A callee's stack, RSP `R - 8` at its entry, is on the call's own stack. -/
theorem Ctx.callStk_of_scratch (c : Ctx) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratch m (c.S + WalkMem.walkFrame) p) : c.callStk p := by
  unfold scratch at hp
  rw [hrsp] at hp
  exact inRange_sub hp (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_add_right _ _) _)

/-- A callee's stack with its return address, at a call from the body, is the call's own stack. -/
theorem Ctx.callStk_of_scratchRet (c : Ctx) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratchRet m (c.S + WalkMem.walkFrame) p) : c.callStk p := by
  unfold scratchRet at hp
  rw [hrsp] at hp
  exact hp

omit [Host] in
/-- The call's stack, as numbers: from `r - (S + F)` (`F = 2448 + W`), `S + W + 8` bytes, below
`2 ^ 64` (`M`) and ending at `r - 2440`, below any `q` at or above `r - 2440`. -/
private theorem callStk_nat {r S W F M q : Nat} (hF : F = 2448 + W) (h1 : S + F ≤ r)
    (h2 : r + 8 ≤ M) :
    r - (S + F) + (S + W + 8) ≤ M ∧ r - 2440 + 2448 ≤ M ∧
      (r - 2440 ≤ q → ¬ (r - (S + F) ≤ q ∧ q < r - (S + F) + (S + W + 8))) := by
  subst hF
  omega

/-- A byte of the frame at or above `R` is off a call's own stack. -/
theorem Sofar.not_callStk (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange c.R 2448 p) :
    ¬ c.callStk p := by
  obtain ⟨hsb, -, hR, h1, h2⟩ := h.toNats
  obtain ⟨n1, n2, n3⟩ := callStk_nat (q := p.toNat) segRunFrame_eq h1 h2
  have e1 : NoWrap c.sb (c.S + WalkMem.walkFrame + 8) := by
    unfold NoWrap
    rw [hsb]
    exact n1
  have e2 : NoWrap c.R 2448 := by
    unfold NoWrap
    rw [hR]
    exact n2
  unfold Ctx.callStk
  rw [c.callStk_base, ProverX64V3Clmul.Runtime.inRange_iff e1, hsb]
  rw [ProverX64V3Clmul.Runtime.inRange_iff e2, hR] at hp
  exact n3 hp.1

/-- A byte of the frame at or above `R` is on the entry's scratch stack. -/
theorem Sofar.frame_hi (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange c.R 2448 p) :
    InRange (c.R - 8#64) 2456 p := by
  obtain ⟨-, hR8, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  refine inRange_sub hp ?_ ?_ <;> rw [hR8, hR] <;> omega

/-- The stack below the entry's RSP is data memory. -/
theorem Sofar.stack_mapped (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : scratchRet c.m0 (c.S + segRunFrame) p) : (d.get? p).isSome := by
  obtain ⟨⟨-, -, hm⟩, -⟩ := h.rtPre
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  exact hm i hi

end

end ProverX64V3Clmul.Execute.SegRun.Top
