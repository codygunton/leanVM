module

public import ProverAsm.Commit.X64.Keep.CallOff
import ProverAsm.Heavy

/-!
# What `commit_keeping` needs at its start beside `CommitPre` and the image

`KeepTls` has the facts on `IN_TASK`, the dispatcher's thread-local flag, and on the message's address that
`transform`'s code uses and `CommitPre` does not give. It has nothing of `ood_sample`: no `ProverState`, no proof, no
table of its own.

| Field | Its producer in `prove_execution` |
|---|---|
| `msgNe` | the message is a live heap block (`LiveMapped`) |
| `zero` | `IN_TASK` is cleared by each function that sets it, and it is `0` in the thread's first image |
| `it` | the thread-local block of the dispatcher is apart from the stack, the heap, the pool and the GOT |
| `itThread` | the same, against what the pool's threads only read |
| `itMsg` | the same, against the message's block |
| `index`, `indexByte` | the loaded image: `IN_TASK`'s `tls_index`, its offset word `0`, in its linked place |

Two ways to it:

- `KeepTls.of_image`: from the linked place (`LinkOff`) and the run's part (`RunOff`) of the byte and of the index, the
  form in which `ImageSource` is carried to 3267;
- `KeepTls.of_ood`: from `OodEntry`, for a caller that goes on to `ood_sample`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- **A byte of data memory that no code of the fragment writes**: off what it writes (`OffStart`), off the GOT slots,
and none that a dispatch reads or that the pool's threads use. -/
structure StartByte (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (q : BitVec 64) : Prop where
  mapped : (m0.dmem.get? q).isSome
  off : OffStart S σ0 T pool wp sc m0 q
  got : GotApart q 1
  used : ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q)

/-- **What `commit_keeping` needs at its start** beside `CommitPre` and `ImageSource`: the message is not at the null
address; the dispatcher's `IN_TASK` byte is `0`, off all that the fragment uses, off what the pool's threads read and
off the message; its `tls_index` is in place, apart from the byte. -/
structure KeepTls (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (m0 : MachineData) : Prop where
  msgNe : proveCommitLoc.msg m0 ≠ 0
  zero : m0.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
  it : StartByte S σ0 T pool wp cell sc m0 (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  itThread : 2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  itMsg : ¬ InRange (proveCommitLoc.msg m0) (8 * msg.length) (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  index : ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel)
  indexByte : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q →
    StartByte S σ0 T pool wp cell sc m0 q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel

end

end

public section

/-- A byte of a region off the GOT slots is off them. -/
theorem gotApart_byte [Kraken.Labels] {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) :
    GotApart q 1 := fun l hl i hi hx => h l hl i hi (by rw [BarFix.one hx]; exact hq)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {q : BitVec 64}

theorem StartByte.prot (b : StartByte S σ0 T pool wp cell sc m0 q) : Prot σ0 T sc m0 q :=
  ⟨b.off.2.1, b.mapped, b.off.2.2.1⟩

/-- It is off the stack of the fragment's calls, with their return address. -/
theorem StartByte.ret (b : StartByte S σ0 T pool wp cell sc m0 q)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : ¬ scratchRet m0 S q := fun hs => by
  have hF : FragmentFrame σ0 pool wp cell T sc S 2888 _ m0 _ := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hsub := Fragment.sub_toNat hS0
  unfold scratchRet at hs
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · refine b.off.1 ?_
    unfold scratch
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · exact b.off.2.2.2.2 (hF.inFrag_iff.mpr ⟨by omega, by omega⟩)

/-- It is in no slot of `prove_execution`'s frame. -/
theorem StartByte.slot (b : StartByte S σ0 T pool wp cell sc m0 q)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n : Nat} (ho : o + n ≤ 2888) :
    ¬ InRange (frameAt m0 o) n q := fun hx => b.off.2.2.2.2 (h.2.2.1.inFrag_slot ho hx)

/-- **A byte of the image**, by its linked place and the run's part. -/
theorem StartByte.of_image (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (hK : RunOff S σ0 T sc m0 r) (hL : LinkOff r) (hm : Mapped m0.dmem r.1 r.2) (hq : InRange r.1 r.2 q) :
    StartByte S σ0 T pool wp cell sc m0 q := by
  have hoff := hK.start h hq fun _ => hL.thread hq
  refine ⟨BarFix.mapped hm hq, hoff, gotApart_byte hL.got hq, ?_⟩
  have hno := hoff.2.2.2.1
  rintro ((hx | hx | hx | hx | hx) | (⟨i, hi, ⟨hT, h0, hw, hx⟩ | hx⟩ | ⟨hT, hx⟩))
  · exact hno (.inl hx)
  · exact hL.dispatch hq ⟨(addrOf topologyLabel, topoBytes), List.mem_cons_self, hx⟩
  · exact hL.dispatch hq ⟨(addrOf poolLabel, poolStaticBytes), List.mem_cons_of_mem _ List.mem_cons_self, hx⟩
  · exact hK.cellOff h hq hx
  · exact hL.dispatch hq ⟨(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩
  · -- a started worker's record
    have hlive : PoolLive σ0 pool wp T m0.dmem := h.2.2.2.2.1.1.2.2.2.2.2.2.1 hT
    rw [(hlive.2.2.2 i h0 hi).2.2.1 hw] at hx
    exact hno (.inr ⟨hT, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩)
  · exact hK.tls q hq i hi (.inr (.inl hx))
  · exact hno (.inr ⟨hT, .inl hx⟩)

/-- **From the image's linked place and the run's part.** -/
theorem KeepTls.of_image (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (msgNe : proveCommitLoc.msg m0 ≠ 0) (zero : m0.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0)
    (itRun : RunOff S σ0 T sc m0 (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1))
    (itLink : LinkOff (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1))
    (itThread : 2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (itMsg : ¬ InRange (proveCommitLoc.msg m0) (8 * msg.length) (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (index : ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel))
    (indexRun : RunOff S σ0 T sc m0 (addrOf inTaskTlsIndexLabel, 16))
    (indexLink : LinkOff (addrOf inTaskTlsIndexLabel, 16))
    (itIndex : ¬ InRange (addrOf inTaskTlsIndexLabel) 16 (sc.tbs 0 + addrOf inTaskDtpoffLabel)) :
    KeepTls S σ0 T pool wp cell sc msg m0 where
  msgNe := msgNe
  zero := zero
  it := .of_image h itRun itLink (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = _ from BitVec.add_zero _, zero]
    rfl) (ProverX64V3Clmul.Ntt.Transform.self_one _)
  itThread := itThread
  itMsg := itMsg
  index := index
  indexByte _ hq := ⟨.of_image h indexRun indexLink index.1 hq, fun e => itIndex (e ▸ hq)⟩

/-- **From `ood_sample`'s premises at the start** (`OodEntry`). -/
theorem KeepTls.of_ood (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8} {pv : ProverAsm.Statement.TranscriptTier.VecHdr}
    {p : BitVec 64} (e : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (msgNe : proveCommitLoc.msg m0 ≠ 0) : KeepTls S σ0 T pool wp cell sc msg m0 := by
  have hin := ProverX64V3Clmul.Ntt.Transform.self_one (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  have hro : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.oodRo :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
  have hidx : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.heldR sc m0 msg :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hro)
  have hit : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have held : ∀ {r : BitVec 64 × Nat}, r ∈ Ood.Entry.heldR sc m0 msg → ∀ {q}, InRange r.1 r.2 q →
      StartByte S σ0 T pool wp cell sc m0 q := fun {r} hr {q} hq =>
    let ⟨hsome, hoff⟩ := held_offStart h hS e hr hq
    ⟨hsome, hoff, gotApart_byte (e.regs.entry (Ood.Entry.held_mem hr)).2.2 hq, fun hx =>
      (e.frame.sharedApart.2.2.2.1 _ hx).2.2.2 ⟨_, List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ hr)), hq⟩⟩
  have hb := e.inTask.2.byte (i := 0) (by decide)
  refine {
    msgNe := msgNe
    zero := by
      rwa [show sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at hb
    it := held hit hin
    itThread := fun hT hr => oodRo_ne_one ((e.frame.sharedApart.2.2.2.2.1 hT _ hr).2.2.2.2 (Ood.Entry.itR sc)
      (List.mem_cons_of_mem _ (List.mem_append_right _ hit)) hin) rfl
    itMsg := inTask_msg e
    index := ⟨Ood.Entry.held_mapped h e hidx, (e.regs.entry (Ood.Entry.held_mem hidx)).1.1, e.inTask.1⟩
    indexByte := fun q hq => ⟨held hidx hq, fun he => ?_⟩ }
  subst he
  exact Fragment.not_apart (e.regs.entry (Ood.Entry.held_mem hidx)).1.1
    (e.regs.1.1 (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1.1 hq hin
    (e.regs.2.2 _ hro (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end

end

#guard_axioms KeepTls.of_image
#guard_axioms KeepTls.of_ood

end ProverAsm.Commit.X64.Keep
