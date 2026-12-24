module

public import ProverAsm.Commit.X64.Keep.JReady

/-!
# `commit_keeping`'s call of `transform`: the Merkle heap's blocks off the entry ranges

`blk_entryOff`: a byte of one of the builder's blocks at `transform`'s call (the flags' block, `merkleHeap`'s only
block) is none of the entry ranges that the held hypothesis `HoEntryHeapOff` (fix (A)'s entry clause, the part
`TransformPre` does not give) names: the dispatcher's `IN_TASK` byte, the statics a dispatch reads, the stack
argument, the window's header, the table's header, the source, the result, and the sink's `call` slot.

The block is made of what the runtime could change at the start (`RtMem`), so it holds no protected byte (`Prot`,
`rtMem_not_prot`). The protected bytes, from `CommitPre`:
- `IN_TASK`'s byte: one of `CommitPre`'s regions, mapped (`prot_inTask`);
- the stack argument (`frameAt m0 0`: `transform` is entered at the frame's base, RSP `- 8`), the window's header
  (`320`), the table's header (`1712`), the source (`240`) and the result (`480`): frame slots (`prot_frame`);
- the sink's `call` slot: a word of the sink's vtable, read-only data `CommitPre` names (`roK`, `prot_rs`).
The statics a dispatch reads are bytes a dispatch reads (`blk_byte`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The sink's `call` slot is protected**: a word of the sink's vtable, which `CommitPre` names. -/
theorem prot_sinkSlot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : InRange (addrOf commitSinkVtableLabel + BitVec.ofNat 64 vtableCall) 8 q) : Prot σ0 T sc m0 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, -⟩ := id h
  have hr : (addrOf commitSinkVtableLabel, vtableCall + 8) ∈ roK := by simp [roK, commitVtables,
    ProverAsm.Statement.vtableRegions, ProverAsm.Statement.dispatchVtables]
  refine prot_rs h (rsK0_mem (roK_rs hr)) (hro _ (roK_ro hr)).1 ?_
  unfold InRange at hq ⊢
  unfold vtableCall at *
  bv_omega

/-- **A byte of one of the builder's blocks at `transform`'s call is none of the held entry ranges**: not
`IN_TASK`'s byte, not a static a dispatch reads, not the stack argument, the window's header, the table's header,
the source or the result, not the sink's `call` slot (`blk_byte`'s block: live, made of what the runtime could
change at the start, off the lines and apart from the window's buffer and the table's). -/
theorem blk_entryOff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    (hla : LiveApart σ d.dmem) {buf ev tb : BitVec 64} {n : Nat}
    (hnwo : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, 0 < o.2 → NoWrap o.1 o.2)
    {r : BitVec 64 × Nat} (hrl : r ∈ σ.live) (hrm : ∀ a, InRange r.1 r.2 a → RtMem σ0 T sc.lines m0.dmem a)
    (hoff : OffLines T lines r) (hap : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, 0 < o.2 → Apart r.1 r.2 o.1 o.2)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel ∧
      ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
        InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) ∧
      ¬ (InRange (off (rspOf d) 8) 8 q ∨ InRange (frameAt m0 320) 33 q ∨ InRange (frameAt m0 1712) 48 q ∨
        InRange (frameAt m0 240) 32 q ∨ InRange (frameAt m0 480) 48 q) ∧
      ¬ InRange (addrOf commitSinkVtableLabel + BitVec.ofNat 64 vtableCall) 8 q := by
  have hF := h.2.2.1
  have hS : 8 ≤ S := by omega
  have hm := hrm q hq
  have hslot : ∀ {o k : Nat}, o + k ≤ 2888 → ¬ InRange (frameAt m0 o) k q := fun hok hin ↦
    rtMem_not_prot hm (prot_frame h hS (hF.inFrag_slot hok hin))
  have hrd := (blk_byte h hSr hrt hd hla hnwo hrl hrm hoff hap hq).2.2.2
  have harg : off (rspOf d) 8 = frameAt m0 0 := by
    rw [hd]
    simp only [frameAt, off, Fragment.fragBase]
    bv_omega
  refine ⟨fun he ↦ rtMem_not_prot hm (prot_inTask h (by rw [he]; unfold InRange; simp)), fun hs ↦ hrd (.inr hs), ?_,
    fun hin ↦ rtMem_not_prot hm (prot_sinkSlot h hin)⟩
  rintro (h1 | h1 | h1 | h1 | h1)
  · rw [harg] at h1; exact hslot (o := 0) (by decide) h1
  · exact hslot (o := 320) (by decide) h1
  · exact hslot (o := 1712) (by decide) h1
  · exact hslot (o := 240) (by decide) h1
  · exact hslot (o := 480) (by decide) h1

end

end

end ProverAsm.Commit.X64.Keep
