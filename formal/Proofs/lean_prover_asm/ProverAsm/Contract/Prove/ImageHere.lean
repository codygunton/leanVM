module

public import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Heavy

/-!
# The loaded image at a point of a run

`ImageHere`: the image's bytes and addresses at a memory of the run, off the stack of the call that runs there. It is the part of `ColdAt` and
`SetupStack` that does not depend on the pool's state, so it holds with a pool too. From it: what the threads' code reads of the image
(`threadImage`), and that the words of a dispatch are different objects of the image.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Runtime (Statics)

@[expose] public section

/-- **The image in the memory of `m`**, the runtime at `σ`, the dispatcher's thread-local storage at `tb`, during a call entered at `m` with `S` bytes of
stack: the file's contents and the loader's words, each byte data memory, not the runtime's, in no live block and not on the stack. -/
structure ImageHere [Kraken.Labels] (I : Image) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (m : MachineData) : Prop where
  sub : setupImage.Sub I
  link : ImageLink I tb
  file : FileAt I m.dmem
  loader : LoaderAt I off m
  image : ∀ r ∈ imageRegions I tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m.dmem
  stk : ∀ q, scratchRet m S q → ¬ InRegions (imageRegions I tb) q

end

public section

private theorem worker_reads : (∀ l ∈ threadTlsIndexes, l ∈ setupImage.tls) ∧ (startVtableLabel, 32) ∈ setupImage.reads ∧
    (handleVtableLabel, 40) ∈ setupImage.reads ∧ ∀ l ∈ threadSyms, l ∈ setupImage.got := by decide +kernel

private theorem worker_slots : (startVtableLabel, 24, startCallLabel) ∈ setupImage.slots ∧ (handleVtableLabel, 32, handleClosureLabel) ∈ setupImage.slots := by
  decide +kernel

theorem scratch_obj : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel

theorem worker_obj : Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs := by decide +kernel

theorem inTask_obj : Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs := by decide +kernel

/-- What `POOL`'s setup writes beside `POOL` is among the setups' objects. -/
theorem spawn_setup : spawnObjs ⊆ setupObjs := by decide +kernel

theorem start_obj : ∀ l ∈ startStatics, Obj.static l ∈ setupObjs := by decide +kernel

private theorem start_ne : ∀ l ∈ startStatics, Obj.static l ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ Obj.static l ≠ .cell (inTaskDtpoffLabel, 1) :=
  fun _ _ ↦ ⟨fun h ↦ Obj.noConfusion h, fun h ↦ Obj.noConfusion h⟩

variable [Kraken.Labels] {I : Image} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {m : MachineData} {q : BitVec 64}

/-- What the threads' code only reads is in the read-only part of the image. -/
theorem threadRo_fixed (hs : setupImage.Sub I) (hq : ThreadRo q) : ∃ r ∈ I.fixed, InRange r.1 r.2 q := by
  obtain ⟨t1, t2, t3, t7⟩ := worker_reads
  rcases hq with (⟨l, hl, hq⟩ | hq | hq) | ⟨l, hl, hq⟩
  · exact ⟨_, got_fixed (hs.got (t7 l hl)), hq⟩
  · exact ⟨_, reads_fixed (hs.reads t2), hq⟩
  · exact ⟨_, reads_fixed (hs.reads t3), hq⟩
  · exact ⟨_, tls_fixed (hs.tls (t1 l hl)), hq⟩

namespace ImageHere

/-- **A byte of the image.** -/
theorem byte (h : ImageHere I S σ tb off m) {r : BitVec 64 × Nat} (hr : r ∈ imageRegions I tb) (hq : InRange r.1 r.2 q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q :=
  ⟨BarFix.mapped (h.image r hr).1 hq, ((h.image r hr).2 q hq).1, (h.link.got hr).at_byte hq, fun hs ↦ h.stk q hs ⟨r, hr, hq⟩, ((h.image r hr).2 q hq).2⟩

/-- **What the threads' code only reads** is in the read-only part of the image. -/
theorem threadRo (h : ImageHere I S σ tb off m) (hq : ThreadRo q) : ∃ r ∈ I.fixed, InRange r.1 r.2 q := threadRo_fixed h.sub hq

/-- **The words that the threads' code reads** have their values. -/
theorem threadImage (h : ImageHere I S σ tb off m) : ThreadImage m.dmem := by
  obtain ⟨t1, -, -, t7⟩ := worker_reads
  obtain ⟨t4, t5⟩ := worker_slots
  exact ⟨fun l hl ↦ h.loader.got l (h.sub.got (t7 l hl)), slot_at h.file h.sub t4, slot_at h.file h.sub t5, fun l hl ↦ h.loader.tls l (h.sub.tls (t1 l hl))⟩

/-- **A static that a dispatch reads** is in an object of the image, none of the thread's. -/
theorem static (hq : Statics q) : ∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (inTaskDtpoffLabel, 1) ∧
    InRange (o.at tb).1 (o.at tb).2 q := by
  rcases hq with hq | hq | hq
  · exact ⟨_, topology_obj, fun h ↦ Obj.noConfusion h, fun h ↦ Obj.noConfusion h, Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)⟩
  · exact ⟨_, pool_obj, fun h ↦ Obj.noConfusion h, fun h ↦ Obj.noConfusion h, Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)⟩
  · exact ⟨_, panic_obj, fun h ↦ Obj.noConfusion h, fun h ↦ Obj.noConfusion h, hq⟩

/-- **A static that a thread's start writes**: the same. -/
theorem start (hq : StartStatic q) : ∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (inTaskDtpoffLabel, 1) ∧
    InRange (o.at tb).1 (o.at tb).2 q := by
  obtain ⟨l, hl, hq⟩ := hq
  exact ⟨_, start_obj l hl, (start_ne l hl).1, (start_ne l hl).2, hq⟩

/-- **`WORKER_ID`**: the same. -/
theorem worker (hq : InRange (tb + addrOf workerIdDtpoffLabel) 8 q) : ∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧
    o ≠ .cell (inTaskDtpoffLabel, 1) ∧ InRange (o.at tb).1 (o.at tb).2 q :=
  ⟨_, worker_obj, by decide +kernel, by decide +kernel, hq⟩

/-- The statics that a dispatch reads do not wrap around. -/
theorem noWrap (h : ImageHere I S σ tb off m) : NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes ∧
    NoWrap (addrOf globalPanicCountLabel) 8 := by
  have k : ∀ {o : Obj}, o ∈ setupObjs → NoWrap (o.at tb).1 (o.at tb).2 := fun ho ↦ h.link.noWrap (Obj.region (setupObj_in h.sub ho))
  have h1 : NoWrap (addrOf topologyLabel) 24 := k topology_obj
  have h2 : NoWrap (addrOf poolLabel) 16 := k pool_obj
  refine ⟨?_, ?_, k panic_obj⟩
  · unfold NoWrap topoBytes at *; omega
  · unfold NoWrap poolStaticBytes at *; omega

end ImageHere

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.ImageHere.threadImage
