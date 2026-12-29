module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Contract
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.ErrBody

/-!
# `walk::<Segment>`'s `AllocDyn` hint: the error exit 9896

`AllocDyn`'s errors leave through `.LBB520_794` (9896) with the error at `848(%rsp)` and its first
12 bytes in RAX and R12D (`ErrRes c 9896`). `errOut_9896`: the body after `ExecError::new` with
its result at `eo(%rsp)`, then a walk that copies it to `848(%rsp)` writing nothing else, is that
exit's `ErrOut`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : HCtx}

/-- The error's 104 bytes at `848(%rsp)` are frame bytes. -/
theorem err848_frame (H : HFrame c) {p : BitVec 64} (hp : InRange (c.R + 848#64) errBytes p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p :=
  (FrameAddress.frame_sub H (j := 856) (n := errBytes) (by decide) (by decide) (by decide)).2.2 p hp

/-- **The error exit 9896**: the exit's body with the error at `eo(%rsp)` at `m1`, then the
handler's end at `m2` where the 104 bytes at `848(%rsp)` are the error's and nothing else
changed; RAX and R12D the error's first 12 bytes. -/
theorem errOut_9896 (H : HFrame c) {fw : BitVec 64 → Prop} {kept : List Reg64} {eo tag : Nat}
    {s1 : SegMem GPow} {m1 m2 : MachineData} (hb : ErrBodyS c s1 (ErrStoredAt c eo tag) m1)
    (hE : HandlerEnd c fw kept m2) (hk : Kept m1.dmem m2.dmem)
    (hcp : ∀ i < errBytes, m2.dmem.get? (c.R + 848#64 + BitVec.ofNat 64 i) =
      m1.dmem.get? (c.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 i))
    (hsame : ∀ p, ¬ InRange (c.R + 848#64) errBytes p → m2.dmem.get? p = m1.dmem.get? p)
    (hrax : WordAt m2.dmem (c.R + 848#64) 8 (reg m2 .rax).toNat)
    (hr12 : WordAt m2.dmem (c.R + 856#64) 4 ((reg m2 .r12).setWidth 32).toNat) :
    ErrOut c fw kept s1 (ErrRes c 9896 tag) m2 := by
  refine ErrOut.of_body hE (hb.of_frameW H (fun _ hp ↦ err848_frame H hp) hk hsame fun eb ⟨herr, htag⟩ ↦ ?_)
  have ea : ∀ (a : BitVec 64) (x z : Nat),
      a + BitVec.ofNat 64 x + BitVec.ofNat 64 z = a + BitVec.ofNat 64 (x + z) := fun a x z ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have htag' := WalkMem.wordAt_copy (a := c.R + BitVec.ofNat 64 eo) (a' := c.R + 848#64) (o := 24)
    (n := 4) (v := tag) (fun i hi ↦ hcp (24 + i) (by simp only [errBytes]; omega))
    (by rw [ea]; exact htag)
  rw [show (848#64 : BitVec 64) = BitVec.ofNat 64 848 from rfl, ea] at htag'
  exact ⟨⟨ErrAt.copy herr hcp, htag'⟩, hrax, hr12⟩

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
