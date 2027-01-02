module

public import ProverAsm.Commit.X64.Keep.ReadStart
public import ProverAsm.Commit.X64.Keep.PubHeap
public import ProverAsm.Commit.X64.Keep.PubSegs
public import ProverAsm.Runtime.Placed
public import ProverAsm.Commit.X64.Keep.SameRep
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy

/-!
# The Merkle sink's bytes are off what the pool's code uses

`TransformPreOnce` asks of the sink's job facts that `TransformPre` does not say: its bytes are off what a worker's
start writes (`LateMem`), its heap and its `Fresh` are off what a dispatch reads, and what the sink writes is off the
read-only bytes of a dispatch (`dispatchRo`). They are proved here for the published job.

- `keepJ_src`: a byte of the builder is in its frame slot, or was the runtime's or unmapped at the start.
- `keep_heap_src`: a byte of the job's heap was the runtime's, in a scratch line, or unmapped at the start.
- `src_late`, `src_ro`: such a byte is off `LateMem` and off `dispatchRo`, because `CommitPre` puts what the pool's code
  uses in data memory that is none of the runtime's and off the frame.
- `read_late`: the read-only bytes of the job are off `LateMem`. They need not be off `dispatchRo`: the GOT slot of
  `__errno_location` is in both.
- `same_agree`: the job's `Same` relates memories that are the same off the job's bytes, its `Fresh` and the scratches'
  cells.
- `vtable_start`, `dispatch_off`: the `call` slots of `transform`'s vtables are off all that a call writes, and the
  scratches are off its stack (`DispatchOff`).
- `prot_off_job`: a protected byte off the builder's slot and off the read bytes is not of the job, and not of its
  `Fresh`.
- `job_place`: the scratches' cells, the sink's vtable, the result and the source's record against the job (`JobOff`).
  The part on the table and the read-only tables is `job_inputs` (`Keep/JobInputs.lean`).
- `job_late`, `heap_off`, `arena_off`: the facts at `transform`'s call, for the job, its heap and its `Fresh`.
  `sinkWrites_read` (`Keep/RunSink.lean`) is the fact of what the sink writes.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {q : BitVec 64}

/-! ## Where the bytes are at the start -/

/-- **A byte of the builder** is in its frame slot, or in one of its blocks at the pin's entry. -/
theorem keepJ_block (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hq : keepJ m0 lanes pin q) :
    InRange (frameAt m0 1344) 328 q ∨ InRegions (builderBlocks lanes m0 pin.np pin.up pin.ups) q := by
  obtain ⟨hu1, hu2⟩ := ups_of_pin hps
  rcases hq with ho | hw
  · rcases merkleOwn_common (st := builder0 lanes m0) (inv_of_pin h hS hps) ⟨_, rfl⟩ rfl rfl hu1 hu2 ho with
      hs | ⟨r, hr, hin⟩
    · exact .inl hs
    · have hr' : r ∈ builderBlocks lanes m0 pin.np pin.up pin.ups := by
        unfold builderBlocks
        rw [regions_tail]
        exact List.mem_append_left _ hr
      exact .inr ⟨r, hr', hin⟩
  · exact .inl (hdrW_slot hw)

/-- **A byte of the builder** is in its frame slot, or it was the runtime's or not data memory at the start. -/
theorem keepJ_src (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hq : keepJ m0 lanes pin q) :
    InRange (frameAt m0 1344) 328 q ∨ RtMem σ0 T sc.lines m0.dmem q :=
  (keepJ_block h hS hps hq).imp_right fun ⟨r, hr, hin⟩ ↦
    ((hps.2.2.1.2.1 r hr (pos_of_inRange hin)).byte hin).elim .inl fun hu ↦ .inr (.inl hu)

/-- **A byte of the job's heap at `transform`'s call** is in a live block that was the runtime's, a scratch line, or not
data memory at the start, and that is apart from each block of `os`. -/
theorem keep_heap_block {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    {os : List (BitVec 64 × Nat)} {i : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d)
    (hq : HeapAt (readHeap lanes m0 pin) d.dmem q) : ∃ b : BitVec 64 × Nat, InRange b.1 b.2 q ∧ NoWrap b.1 b.2 ∧
      (∀ a, InRange b.1 b.2 a → RtMem σ0 T sc.lines m0.dmem a) ∧ ∀ o ∈ os, 0 < o.2 → Apart b.1 b.2 o.1 o.2 := by
  have hups := ups_of_pin hps
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨-, -, hrt, st, fp, done, -, -, hO, ⟨x, hRep, -, rfl, rfl, -, -, -⟩, -⟩ := hJ
  have hr : b ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem) x.1).tail ∧
      0 < b.2 := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
      refine ⟨?_, pos_of_inRange hin⟩
      rw [regions_tail, flagsOf_done ho]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · refine ⟨?_, pos_of_inRange hin⟩
      have e : builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem) x.1 =
          pinRegions lanes m0 pin ++ (flagsOf (frameAt m0 1344) d.dmem).toList :=
        builderRegions_eq hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2
      have e' : pinRegions lanes m0 pin = (frameAt m0 1344, mbBytes) :: (pinRegions lanes m0 pin).tail := rfl
      rw [e, e', List.cons_append, List.tail_cons]
      exact List.mem_append_left _ hb
  obtain ⟨hlive, -, hsrc, -, hap⟩ := hO.2 b hr.1 hr.2
  exact ⟨b, hin, (hrt.1.2.2 b hlive).2.1, hsrc, hap⟩

/-- **A byte of the job's heap at `transform`'s call** was the runtime's, in a scratch line, or not data memory at the
start. -/
theorem keep_heap_src {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    {os : List (BitVec 64 × Nat)} {i : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d)
    (hq : HeapAt (readHeap lanes m0 pin) d.dmem q) : RtMem σ0 T sc.lines m0.dmem q :=
  let ⟨_, hin, _, hsrc, _⟩ := keep_heap_block hps hJ hq
  hsrc q hin

/-! ## Off what the pool's code uses -/

/-- **A byte of the frame's slot, or one that the runtime could change, is off what a worker's start writes.** -/
theorem src_late (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hq : InRange (frameAt m0 1344) 328 q ∨ RtMem σ0 T sc.lines m0.dmem q) : ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q) :=
  fun ⟨hT, hl⟩ ↦
    have hc : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q :=
      .inr (lateMem_worker hT hl)
    hq.elim (fun hf ↦ frame_not_reads h (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hf) hc)
      fun hr ↦ rtMem_not_reads h hr hc

/-- **The `call` slot of a vtable of `transform`** is protected at the start, and it is in one of the start's
regions. -/
theorem vtable_prot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {v : Label × Label}
    (hv : v ∈ commitVtables ++ transformVtables) (hin : InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q) :
    Prot σ0 T sc m0 q ∧ InRegions (rsK m0 msg) q := by
  have hvt : VtableSlotAt m0.dmem (addrOf v.1) vtableCall (Kraken.label! v.2) := by
    obtain ⟨-, -, -, -, -, -, -, hvt, -⟩ := id h
    exact hvt v hv
  have hk : (q - (addrOf v.1 + BitVec.ofNat 64 vtableCall)).toNat < 8 := hin
  have e := ProverAsm.Runtime.eq_add_of_inRange hin
  have hm : (m0.dmem.get? q).isSome := by
    have hm := hvt.1.1 _ hk
    rwa [← e] at hm
  have hr : (addrOf v.1, vtableCall + 8) ∈ rsK m0 msg :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8),
      List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩))
  have hin' : InRange (addrOf v.1) (vtableCall + 8) q := by
    rw [e, add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := id h
  refine ⟨⟨?_, hm, fun hs ↦ hsp _ hs ⟨_, List.mem_append_left _ hr, hin'⟩⟩, _, hr, hin'⟩
  obtain ⟨i, hi, e'⟩ := Fragment.off_of_inRange (h.regionEntry hr).1.1 hin'
  have ho : ¬ σ0.own (addrOf v.1 + BitVec.ofNat 64 i) := (h.regionEntry hr).2.1 i hi
  have e' : q = addrOf v.1 + BitVec.ofNat 64 i := e'
  rwa [← e'] at ho

/-- **The `call` slot of a vtable that a dispatch reads, at the start**: off the stack, protected, none of the pool's
bytes, and not in the slot of the source's record. -/
theorem vtable_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {v : Label × Label}
    (hv : v ∈ commitVtables ++ transformVtables) (hin : InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q) :
    ¬ scratchRet m0 S q ∧ Prot σ0 T sc m0 q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧
      ¬ InRange (frameAt m0 240) 40 q := by
  obtain ⟨hP, hrs⟩ := vtable_prot h hv hin
  have hfr : ¬ InRange (frameAt m0 240) 40 q := fun hf ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
    exact hap _ (slot_loc h (o := 240) (n := 40) (o' := 240) (n' := 40) (by decide) le_rfl le_rfl (by decide)
      (by decide) hf) hrs
  have hstk : StackOk m0 S := h.2.2.2.1.1
  obtain ⟨r, hr, hin'⟩ := hrs
  exact ⟨Fragment.not_scratchRet_of_offStack hstk (h.regionEntry hr).1 hin', hP, fun hx ↦
    (h.2.2.1.sharedApart.2.2.2.1 q hx).2.2.2
      ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)), hin'⟩, hfr⟩

/-- **A byte of the frame's slot, or one that the runtime could change, is off the read-only bytes of a dispatch.** -/
theorem src_ro (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hq : InRange (frameAt m0 1344) 328 q ∨ RtMem σ0 T sc.lines m0.dmem q) : ¬ dispatchRo T q := by
  rintro (⟨hT, hr⟩ | ⟨v, hv, hin⟩)
  · obtain ⟨-, h2, -, h4, h5, -⟩ := threadRo_facts h hT hr
    have hm : (m0.dmem.get? q).isSome := (h.2.2.1.sharedApart.2.2.2.2.2 hT).1 q (.inr hr)
    exact hq.elim (fun hf ↦ h5 (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hf)) fun hx ↦
      rtMem_not_prot hx ⟨h2, hm, h4⟩
  · obtain ⟨hP, hrs⟩ := vtable_prot h (List.mem_append_right _ hv) hin
    refine hq.elim (fun hf ↦ ?_) fun hx ↦ rtMem_not_prot hx hP
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
    exact hap _ (slot_loc h (o := 1344) (n := 328) (o' := 1344) (n' := 328) (by decide) le_rfl le_rfl (by decide)
      (by decide) hf) hrs

/-- **The read-only bytes of the job are off what a worker's start writes.** -/
theorem read_late (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hR : ReadStart S σ0 T pool wp sc m0) (hq : q ∈ readAddrs m0) : ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q) := by
  intro hl
  have hF := h.2.2.1
  have hc : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q :=
    .inr (lateMem_worker hl.1 hl.2)
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl' : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl'
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hrs : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      exact (hF.used hc).2.2.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hrs)), ProverAsm.Runtime.inRange_add hi8⟩
    · exact (hR.tab t ht hl' _ hin).2.2.2.2.1 (.inr hl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hR.slot _ hin).2.2.2.1 (.inr hl)
    · exact frame_not_reads h (hF.inFrag_slot (o := 296) (n := 8) (by decide) hin) hc
    · exact ((h.2.2.2.2.1.2.2.2.1 hl.1).2.2 _ (.inl (.inl ⟨"__errno_location", by decide, hin⟩))).2 hl.2

/-- **The renaming of the flags changes only the flags' pointer**, which is the job's, besides `Fresh` and the cells of
the scratches. -/
theorem same_agree {d d' : DataMem}
    (hs : MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d d')
    (hj : ¬ readJ m0 lanes pin q) (hf : ¬ keepArena σ0 T sc lanes m0 pin q)
    (hc : ¬ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : d.get? q = d'.get? q :=
  hs.outside q hf hc fun hp ↦ hj (readJ_hdr (P := keepPlace σ0 T sc lanes m0 [] pin) (hdr_of_ptrWord hp))

/-! ## At `transform`'s call -/

/-- **`transform`'s entry has what a dispatch needs of it** (`DispatchOff`), at a call of `commit_keeping`, entered
at the frame's base with `Sr` bytes of stack and the source's record in its slot. -/
theorem dispatch_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sr : Nat} (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : rspOf d = Fragment.fragBase m0)
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (h8 : reg d .r8 = frameAt m0 240) :
    DispatchOff Sr σ T pool wp { sc with lines := lines } d where
  scr := h.2.2.1.scratch_callee_dispatch h.2.2.2.1 hSr hd hrt
  vt hT v hv q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := vtable_start h (List.mem_append_right _ hv) hq
    have used : ¬ PoolBytes σ T pool wp cell sc.tbs d.dmem q := fun hx ↦ h3 (used_start hrt hx)
    refine ⟨h2.not_own hrt, fun hx ↦ h1 (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd hx), h2.not_scratch hrt,
      fun hx ↦ h4 ?_, fun hx ↦ used (.inl (.inl hx)), fun hx ↦ ?_⟩
    · rw [h8] at hx
      exact Nat.lt_of_lt_of_le hx (by decide)
    · rcases hx with hx | ⟨i, -, hi, hx⟩
      · exact used (.inr (.inr ⟨hT, hx⟩))
      · exact used (.inr (.inl ⟨i, hi, .inr hx⟩))

/-- **The read-only bytes of the job in the frame**, off the start's regions, are the environment's word. -/
theorem read_frame (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hR : ReadStart S σ0 T pool wp sc m0) (hfr : Fragment.InFrag m0 2888 q) (hrs : ¬ InRegions (rsK m0 msg) q)
    (hq : q ∈ readAddrs m0) : InRange (frameAt m0 296) 8 q := by
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl' : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl'
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hrc : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      exact absurd ⟨_, hrc, ProverAsm.Runtime.inRange_add hi8⟩ hrs
    · exact absurd hfr (hR.tab t ht hl' _ hin).2.2.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact absurd hfr (hR.slot _ hin).2.2.2.2
    · exact hin
    · rcases Nat.lt_or_ge T 2 with hT | hT
      · exact absurd hfr (hR.errno hT _ hin).2.2.2.2.2
      · obtain ⟨-, -, -, -, h5, -⟩ := threadRo_facts h hT (.inl (.inl ⟨"__errno_location", by decide, hin⟩))
        exact absurd hfr h5

/-- **A protected byte off the builder's slot and off the read bytes** is not of the job, and not of its `Fresh`. -/
theorem prot_off_job (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {os : List (BitVec 64 × Nat)}
    {i : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d) {j : SinkJob}
    (hj : ∀ q, j.Fresh q → keepArena σ0 T sc lanes m0 pin q) (hP : Prot σ0 T sc m0 q)
    (hfr : ¬ InRange (frameAt m0 1344) 328 q) (hrd : q ∉ readAddrs m0) :
    ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q ∧ ¬ j.Fresh q := by
  have src : ¬ (InRange (frameAt m0 1344) 328 q ∨ RtMem σ0 T sc.lines m0.dmem q) := fun hx ↦
    hx.elim hfr fun hx ↦ rtMem_not_prot hx hP
  refine ⟨fun hx ↦ ?_, fun hx ↦ rtMem_not_prot (hj _ hx).1 hP⟩
  rcases hx with hx | hx
  · exact (readJ_cases hx).elim (fun hx ↦ src (keepJ_src h hS hps hx)) hrd
  · exact src (.inr (keep_heap_src hps hJ hx))

/-- **What a dispatch of the sink's claims needs of `transform`'s entry** (`JobOff`), at a call of `commit_keeping`:
the published job's `Fresh` and the window are memory that the runtime could change at the start, and the sink's vtable
and the frame are not. -/
theorem job_place (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {Sr : Nat}
    (hSr : Sr + 8 ≤ S) (hR : ReadStart S σ0 T pool wp sc m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {os : List (BitVec 64 × Nat)} {i : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : rspOf d = Fragment.fragBase m0)
    (hdi : reg d .rdi = frameAt m0 480) (h8 : reg d .r8 = frameAt m0 240)
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d) {w : Nat} {j : SinkJob}
    (hj : ∀ q, j.Fresh q → keepArena σ0 T sc lanes m0 pin q)
    (hin : ∀ ev tb, NttAt d.dmem (reg d .rsi) ev tb (codeLogOf m0) → ∀ q,
      InRegions (nttRegions (reg d .rsi) ev tb (codeLogOf m0) ++ ProverAsm.Statement.tableRegions transformTables ++
        [(addrOf scratchTlsIndexLabel, 16)]) q →
        ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q ∧ ¬ j.Fresh q) :
    JobOff Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg pin.b w pin.buf) j (readJ m0 lanes pin)
      (readHeap lanes m0 pin) d := by
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hv : (commitSinkVtableLabel, "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_") ∈
      commitVtables ++ transformVtables := List.mem_append_left _ List.mem_cons_self
  -- the window is new memory
  have win : ∀ {v : Label × Label}, v ∈ commitVtables ++ transformVtables → ∀ {q},
      InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q → ¬ InRange pin.buf (8 * winWords m0 pin.b) q :=
    fun {v} hv {q} hq hx ↦ by
      obtain ⟨-, -, -, -, -, -, hfr, -⟩ := id hps
      obtain ⟨h1, h2, -⟩ := (vtable_prot h hv hq).1
      exact (hfr.byte hx).elim h1 (ProverAsm.Runtime.not_none_of_some h2)
  -- two slots of the frame
  have apart : ∀ {o n o' n' : Nat} {q : BitVec 64}, InRange (frameAt m0 o) n q → o + n ≤ 2888 → 0 < n →
      o' + n' ≤ o ∨ o + n ≤ o' → o' + n' ≤ 2888 → 0 < n' → ¬ InRange (frameAt m0 o') n' q :=
    fun {o n o' n' q} hq h1 h0 ho h2 h0' hx ↦ by
      have e1 : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
      have e2 : (frameAt m0 o').toNat = (rspOf m0).toNat + o' := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e1]; omega), e1] at hq
      rw [inRange_iff (by rw [e2]; omega), e2] at hx
      omega
  -- a slot of the frame below the builder's and apart from the environment's word is not of the job
  have slot : ∀ {o n : Nat} {q : BitVec 64}, InRange (frameAt m0 o) n q → o + n ≤ 1344 → 0 < n →
      o + n ≤ 296 ∨ 304 ≤ o → ¬ InRegions (rsK m0 msg) q →
      ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q ∧ ¬ j.Fresh q := fun {o n q} hq hn h0 ho hrs ↦ by
    have hfr := hF.inFrag_slot (o := o) (n := n) (show o + n ≤ 2888 by omega) hq
    exact prot_off_job h hS hps hJ hj (prot_frame h hS hfr)
      (apart hq (by omega) h0 (.inr hn) (by decide) (by decide))
      fun hx ↦ apart hq (by omega) h0 (by omega) (by decide) (by decide) (read_frame h hR hfr hrs hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  refine ⟨fun _ hi _ hq hf ↦ cell_not_rtMem h hi hq (hj _ hf).1, fun q hq ↦ ?_, fun q hq ↦ ⟨win hv hq, fun hx ↦ ?_⟩,
    fun v hv q hq ↦ win (List.mem_append_right _ hv) hq, fun q hq ↦ ?_, fun q hq ↦ ?_, hin,
    fun l hl q hq hf ↦ ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := vtable_start h hv hq
    obtain ⟨-, r, hr, hin⟩ := vtable_prot h hv hq
    refine ⟨fun hx ↦ h1 (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd hx), h2.not_own hrt, ?_, h2.not_scratch hrt,
      fun hx ↦ h3 (used_start hrt hx), fun hx ↦ rtMem_not_prot (keep_heap_src hps hJ hx) h2,
      fun hx ↦ rtMem_not_prot (hj _ hx).1 h2⟩
    exact fun l hl k hk hx ↦ (h.regionEntry hr).2.2 l hl k hk (by rw [BarFix.one hx]; exact hin)
  · rw [h8] at hx
    exact (vtable_start h hv hq).2.2.2 (Nat.lt_of_lt_of_le hx (by decide))
  · rw [hdi] at hq
    exact slot hq (by decide) (by decide) (by decide) (hap _ (slot_loc h (o := 480) (n := 48) (o' := 480)
      (n' := 328) (by decide) le_rfl (by decide) (by decide) (by decide) hq))
  · rw [h8] at hq
    exact slot hq (by decide) (by decide) (by decide) (hap _ (slot_loc h (o := 240) (n := 32) (o' := 240)
      (n' := 40) (by decide) le_rfl (by decide) (by decide) (by decide) hq))
  · -- a GOT slot is none of the runtime's, data memory, and in no live block
    obtain ⟨h1, h2, -⟩ := got_off h hl hq
    rcases (hj _ hf).1 with hx | hx | ⟨i, hi, hx⟩
    · exact h1 hx
    · exact ProverAsm.Runtime.not_none_of_some h2 hx
    · have h3 : 0 < lineBytes * (sc.lines i).2 := pos_of_inRange hx
      have h4 : 0 < (sc.lines i).2 := by
        unfold lineBytes at h3
        omega
      refine h.2.2.2.1.2.2.2.2.1.2.1 _ ((h.2.2.2.2.1.1.2.2.2.1 i hi).2.1 h4) l hl (q - gotAddr l).toNat hq ?_
      rw [BarFix.at_off]
      exact hx

/-- **No byte of the published job, its heap with it, is one that a worker's start writes**, at a call of `transform`:
the threads are those of the start. -/
theorem job_late (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {os : List (BitVec 64 × Nat)} {i : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d)
    (hq : JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q) : ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q) := by
  rintro ⟨hT, hl⟩
  have hl0 : 2 ≤ T ∧ LateMem σ0 T sc.tbs q := ⟨hT, hl.imp_left (startMem_start hrt.2.2.2.2.2.2.2)⟩
  rcases hq with hq | hq
  · exact (readJ_cases hq).elim (fun hq ↦ src_late h (keepJ_src h hS hps hq) hl0) fun hq ↦ read_late h hR hq hl0
  · exact src_late h (.inr (keep_heap_src hps hJ hq)) hl0

/-- **No byte of the published job's heap is one that a dispatch reads**, at a call of `transform`. -/
theorem heap_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {os : List (BitVec 64 × Nat)}
    {i : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d)
    (hq : HeapAt (readHeap lanes m0 pin) d.dmem q) :
    ¬ DispatchReads pool wp T cell d.dmem q ∧ ¬ dispatchRo T q :=
  have hr := keep_heap_src hps hJ hq
  ⟨fun hc ↦ rtMem_not_reads h hr (used_start hrt (.inl hc)), src_ro h (.inr hr)⟩

/-- **No byte of the published job's `Fresh` is one that the pool's code uses**, at a call of `transform`. -/
theorem arena_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hq : keepArena σ0 T sc lanes m0 pin q) :
    ¬ DispatchReads pool wp T cell d.dmem q ∧ ¬ dispatchRo T q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q) :=
  ⟨fun hc ↦ rtMem_not_reads h hq.1 (used_start hrt (.inl hc)), src_ro h (.inr hq.1), fun ⟨hT, hl⟩ ↦
    src_late h (.inr hq.1) ⟨hT, hl.imp_left (startMem_start hrt.2.2.2.2.2.2.2)⟩⟩

/-! ## The place of the sink -/

/-- The environment is below the header, and the header is aligned. -/
theorem keepPlace_addr (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    Apart (frameAt m0 296) 8 (frameAt m0 1344) 328 ∧ (frameAt m0 1344).toNat % 8 = 0 := by
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  have h16 : (rspOf m0).toNat % 16 = 0 := h.2.1
  have e1 : (frameAt m0 296).toNat = (rspOf m0).toNat + 296 := toNat_add_ofNat _ _ (by omega)
  have e2 : (frameAt m0 1344).toNat = (rspOf m0).toNat + 1344 := toNat_add_ofNat _ _ (by omega)
  refine ⟨?_, by omega⟩
  show _ ∨ _
  omega

/-- There is a worker. -/
theorem pos_threads (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : 1 ≤ T := by
  obtain ⟨-, -, -, -, hpool, -⟩ := h
  obtain ⟨_, _, -, -, -, -, hT⟩ := hpool.1.1
  exact hT

/-- The builder's bytes and the flags' are off the read-only bytes of a dispatch. -/
theorem keepPlace_ro (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hq : keepJ m0 lanes pin q ∨ keepArena σ0 T sc lanes m0 pin q) : ¬ dispatchRo T q :=
  src_ro h (hq.elim (keepJ_src h hS hps) fun ha ↦ .inr ha.1)

omit [Host] in
/-- A row has `rwOf` words. -/
theorem builder0_rowBytes : (builder0 lanes m0).leaves.rowBytes = 8 * rwOf m0 := rfl

-- Lean otherwise decides `builder0`'s cut, often.
seal builder0 in
/-- **What the sink's proofs use of the place**, at the pins' entry. -/
theorem keepPlace_ok (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) : (keepPlace σ0 T sc lanes m0 msg pin).Ok :=
  .of_all (b_of_pin h hps).2 (blockWords_lt h) fun _ hkb hw ↦ .mk (layout_of_pin h hS hps) ⟨_, inv_of_pin h hS hps⟩ (ups_of_pin hps).1 hps.2.2.1.2.2.2 (pos_threads h) hkb hw
    (plan_vals h).2.2.2.1 (plan_vals h).2.1 (leafOk_builder0 (lanes := lanes) h) builder0_rowBytes (noWrap_slot h (by decide) (by decide)) (keepPlace_addr h).1 (keepPlace_addr h).2
    fun _ ↦ keepPlace_ro h hS hps

end

end

#guard_axioms keepJ_src
#guard_axioms keepJ_block
#guard_axioms keep_heap_block
#guard_axioms keep_heap_src
#guard_axioms prot_off_job
#guard_axioms src_late
#guard_axioms vtable_prot
#guard_axioms vtable_start
#guard_axioms src_ro
#guard_axioms read_late
#guard_axioms same_agree
#guard_axioms dispatch_off
#guard_axioms read_frame
#guard_axioms job_place
#guard_axioms job_late
#guard_axioms heap_off
#guard_axioms arena_off

#guard_axioms keepPlace_ok

end ProverAsm.Commit.X64.Keep
