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
- `inTask_start`, `inTask_msg`: `IN_TASK`'s byte is protected, off the frame's slots and off the message.
- `image_poolOff`: a region of the image is off the pool's bytes.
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

/-- **`IN_TASK`'s byte at the start** is protected, and in no slot of `prove_execution`'s frame. -/
theorem inTask_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hS : 8 ≤ S) :
    Prot σ0 T sc m0 (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
      ∀ o n, o + n ≤ 2888 → ¬ InRange (frameAt m0 o) n (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hin : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    ProverX64V3Clmul.Ntt.Transform.self_one _
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hmem hin
  exact ⟨⟨hoff.2.1, hsome, hoff.2.2.1⟩, fun _ _ hon hq =>
    (Ood.Entry.reg_off h.2.2.2.1.1 hS ho hmem hin).2.2 (h.2.2.1.inFrag_slot hon hq)⟩

/-- `IN_TASK`'s byte is not in the message. -/
theorem inTask_msg (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) :
    ¬ InRange (proveCommitLoc.msg m0) (8 * msg.length) (sc.tbs 0 + addrOf inTaskDtpoffLabel) := fun hx => by
  have hap := (List.pairwise_cons.mp (List.pairwise_cons.mp ho.regs.1.2).2).1 (Ood.Entry.itR sc) List.mem_cons_self
  exact Fragment.not_apart
    (ho.regs.1.1 (Ood.Entry.msgR m0 msg) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    (ho.regs.1.1 (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1.1
    hx (ProverX64V3Clmul.Ntt.Transform.self_one _) hap

/-- **A region of the image is off the pool's bytes** at a state `d` that dispatches have reached from the start. -/
theorem image_poolOff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (hK : RunOff S σ0 T sc m0 r) (hL : LinkOff r) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ PoolBytes σ T pool wp cell sc.tbs d.dmem q := by
  have hno : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) :=
    (hK.start h hq fun _ => hL.thread hq).2.2.2.1
  have hsame : SameThreads σ0 σ := hrt.2.2.2.2.2.2.2
  have hthr : ∀ i, 0 < i → i < T → ¬ InRange (σ0.thr i) threadBytes q := fun i h0 hi hx =>
    hno (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩)
  rintro ((hx | hx | hx | hx | hx) | (⟨i, hi, ⟨hT, h0, hw, hx⟩ | hx⟩ | ⟨hT, hx⟩))
  · rcases hrt.2.2.2.1 q hx with hx | ⟨i, h0, hi, hx⟩
    · exact hno (.inl hx)
    · exact hthr i h0 hi hx
  · exact hL.dispatch hq ⟨(addrOf topologyLabel, topoBytes), List.mem_cons_self, hx⟩
  · exact hL.dispatch hq ⟨(addrOf poolLabel, poolStaticBytes), List.mem_cons_of_mem _ List.mem_cons_self, hx⟩
  · exact hK.cellOff h hq hx
  · exact hL.dispatch hq ⟨(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩
  · -- a started worker's record
    have hlive : PoolLive σ pool wp T d.dmem := hrt.2.2.1.1.2.2.2.2.2.2.1 hT
    have ht : threadOf d.dmem wp i = σ.thr i := (hlive.2.2.2 i h0 hi).2.2 hw
    have he : σ.thr i = σ0.thr i := congrFun hsame.2 i
    rw [ht, he] at hx
    exact hthr i h0 hi hx
  · exact hK.tls q hq i hi (.inr (.inl hx))
  · exact hno (.inr ⟨hT, lateMem_same hsame (.inl hx)⟩)

end

end

#guard_axioms entry_scratch
#guard_axioms call_stackArg
#guard_axioms held_offStart
#guard_axioms inTask_start
#guard_axioms image_poolOff

end ProverAsm.Commit.X64.Keep
