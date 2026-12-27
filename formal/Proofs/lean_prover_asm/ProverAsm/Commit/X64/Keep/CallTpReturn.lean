module

public import ProverAsm.Commit.X64.Keep.CallDrain
public import ProverX64V3Clmul.Ntt.Transform.TpPool
public import ProverAsm.Commit.X64.Keep.JReady
import ProverAsm.Heavy

/-!
# The caller's two places after `transform`'s transpose

`first_callerOff` and `first_callerPool`: `Call.CallerOff` and `Call.CallerPool` of `transform`'s first invocation, from
`CommitPre`, `OodEntry` and the state at `transform`'s entry.

- The stack argument's word is the first word of `prove_execution`'s frame, so it is protected since the start
  (`prot_frame`). The window's buffer is a block handed out since the start, and a worker's line is one too or an old
  one, so both are apart from it.
- `IN_TASK`'s byte is one of `OodEntry`'s held bytes: off the stack, and protected.
- What the pool's code uses at `transform`'s entry it uses at the start (`used_start`), where the frame and the held
  bytes are apart from it (`FragmentFrame`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **The caller's two places in `transform`'s first invocation**: the stack argument and `IN_TASK`'s byte. -/
theorem first_callerOff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).CallerOff
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hS : 8 ≤ S := by omega
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  have hbuf : ∃ σp dp, FreshK σ0 σp m0 (pin.buf, 8 * winWords m0 pin.b) dp := by
    obtain ⟨σp, dp, hps⟩ := hs.1
    exact ⟨σp, dp, hps.2.2.2.2.2.2.1⟩
  obtain ⟨σp, dp, hbuf⟩ := hbuf
  -- the stack argument is the first word of the caller's frame
  have harg : ∀ q, InRange (off (rspOf e.data) 8) 8 q → Prot σ0 T sc m0 q := fun q hq => by
    have he : off (rspOf e.data) 8 = off (rspOf m0) 0 := by
      rw [hrsp]
      exact (BitVec.sub_add_cancel _ _).trans (BitVec.add_zero _).symm
    rw [he] at hq
    exact prot_frame h hS (h.2.2.1.inFrag_slot (o := 0) (n := 8) (by decide) hq)
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hin : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    ProverX64V3Clmul.Ntt.Transform.self_one _
  exact {
    argWindow := fun q hq hw => (harg q hq).not_fresh hbuf hw
    argScr := fun q hq => (harg q hq).not_scratch hrt
    itStack := fun hx => (Ood.Entry.reg_off h.2.2.2.1.1 hS ho hmem hin).1 (entry_scratch h.2.2.2.1.1 hSr hrsp hx)
    itScr := (first_it h ho hS).1.not_scratch hrt }

/-- **The caller's two places are none of the pool's bytes** in `transform`'s first invocation. -/
theorem first_callerPool (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).CallerPool
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨fun q hq hx => ?_, fun hx => ?_⟩
  · have he : off (rspOf e.data) 8 = off (rspOf m0) 0 := by
      rw [hrsp]
      exact (BitVec.sub_add_cancel _ _).trans (BitVec.add_zero _).symm
    have hq : InRange (off (rspOf e.data) 8) 8 q := hq
    rw [he] at hq
    exact frame_not_reads h (h.2.2.1.inFrag_slot (o := 0) (n := 8) (by decide) hq) (used_start hrt hx)
  · exact (ho.frame.sharedApart.2.2.2.1 _ (used_start hrt hx)).2.2.2 ⟨Ood.Entry.itR sc, List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)), ProverX64V3Clmul.Ntt.Transform.self_one _⟩

end

end

#guard_axioms first_callerOff
#guard_axioms first_callerPool

end ProverAsm.Commit.X64.Keep
