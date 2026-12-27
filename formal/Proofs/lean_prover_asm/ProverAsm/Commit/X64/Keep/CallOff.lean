module

public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Commit.X64.Ood.Entry.Geo
public import ProverX64V3Clmul.Ntt.Transform.PoGather
import ProverAsm.Heavy

/-!
# Bytes of the start at a call of `transform`

A call of `transform` starts at the frame's base (`Fragment.fragBase`) after any number of earlier calls. These facts
place the start's bytes against such a call.

- `entry_scratch`: `transform`'s stack is on the start's. `call_stackArg`: the stack argument is off it.
- `held_offStart`: a byte that `OodEntry` holds is off what the fragment writes.
- `inTask_msg`: `IN_TASK`'s byte is off the message.
- `oodRo_ne_one`: no read-only region of `ood_sample` has one byte.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

/-- No read-only region of `ood_sample` has one byte. -/
theorem oodRo_ne_one [Kraken.Labels] {r : BitVec 64 × Nat} (hr : r ∈ Ood.Entry.oodRo) : r.2 ≠ 1 := by
  have ht : ∀ t ∈ oodTables, t.2.length ≠ 1 := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        exact ht t h
      · obtain ⟨v, h, rfl⟩ := List.mem_map.mp hr
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
        exact show vtableCall + 8 ≠ 1 by decide
    · obtain rfl := List.mem_singleton.mp hr
      exact show ProverAsm.Statement.TranscriptTier.rcSize ≠ 1 by decide
  · unfold ProverAsm.Statement.tlsIndexRegions at hr
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
    exact show 16 ≠ 1 by decide

/-- **`transform`'s stack is on the start's**, its return address too. -/
theorem entry_scratch {S Sr : Nat} {m0 : MachineData} (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64} (hq : scratchRet d Sr q) : scratchRet m0 S q := by
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub']; omega), hsub'] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **The stack argument's word at `transform`'s entry** is none of the runtime's and off `transform`'s stack: it
is the first word of `prove_execution`'s frame. -/
theorem call_stackArg (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : InRange (off (rspOf d) 8) 8 q) : ¬ σ.own q ∧ ¬ scratchRet d Sr q := by
  have hS : 8 ≤ S := by omega
  have hF := h.2.2.1
  have hS0 := h.2.2.2.1.1.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have e : off (rspOf d) 8 = rspOf m0 := by
    rw [hd]
    exact BitVec.sub_add_cancel _ _
  rw [e] at hq
  have hq0 : InRange (off (rspOf m0) 0) 8 q := by
    rw [show off (rspOf m0) 0 = rspOf m0 from BitVec.add_zero _]
    exact hq
  refine ⟨(prot_frame h hS (hF.inFrag_slot (o := 0) (n := 8) (by decide) hq0)).not_own hrt, fun hs => ?_⟩
  have hsub : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at hs
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hs
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
  omega

/-- **A held byte is data memory off what the fragment writes** (`OffStart`). -/
theorem held_offStart (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ Ood.Entry.heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q := by
  have hH := Ood.Entry.held_reg h ho hr hq
  obtain ⟨hs, hp, hf⟩ := Ood.Entry.reg_off h.2.2.2.1.1 hS ho hr hq
  exact ⟨hH.some, fun hx => hs (inRange_mono hx (Nat.le_add_right _ _)), fun hx => hH.1 (.inl (.inl hx)), hH.2, hp, hf⟩

/-- `IN_TASK`'s byte is not in the message. -/
theorem inTask_msg (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) :
    ¬ InRange (proveCommitLoc.msg m0) (8 * msg.length) (sc.tbs 0 + addrOf inTaskDtpoffLabel) := fun hx => by
  have hap := (List.pairwise_cons.mp (List.pairwise_cons.mp ho.regs.1.2).2).1 (Ood.Entry.itR sc) List.mem_cons_self
  exact Fragment.not_apart
    (ho.regs.1.1 (Ood.Entry.msgR m0 msg) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    (ho.regs.1.1 (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1.1
    hx (ProverX64V3Clmul.Ntt.Transform.self_one _) hap

end

end

#guard_axioms entry_scratch
#guard_axioms call_stackArg
#guard_axioms held_offStart
#guard_axioms inTask_msg

end ProverAsm.Commit.X64.Keep
