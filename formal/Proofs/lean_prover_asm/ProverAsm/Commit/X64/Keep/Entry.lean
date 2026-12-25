module

public import ProverAsm.Commit.X64.Keep.EntryRegions
public import ProverAsm.Commit.X64.Keep.Placed
public import ProverAsm.Contract.Commit.MerkleFrames

/-!
# `commit_keeping`'s calls of `transform` meet its entry facts: `keep_entry`

`keep_entry`: at every call of `transform` that `commit_keeping` makes, the entry facts `TransformEntry` hold, for the
Merkle sink's job. This discharges `KeepEntry`, the hypothesis of `keep_spec_placed`, from `CommitPre`, `CommitEntry`
and the pins. By field of `TransformEntryAt`:

- `rw`: `callRo`; `scr`, `shared`: `entry_scr`, `entry_shared`; `jtSafe`: `entry_jtSafe`; `jtAt`: `jt_tablesAt`;
- `offJ`, `slotJ`, `roJ`: `entry_offJ`, `entry_slotJ`, `entry_roJ`.
  A byte of the job (`JByte`) is a slot of the frame, a byte of one of the
  builder's blocks, or a byte of one of `absorb`'s tables;
- `heap`, `fresh`: what `transform` keeps is protected, read by the pool or of a block of the fragment
  (`held_cases`), and the flags' block and the flags' places are of what the runtime could change at the start;
- `conv`: `merkle_claimConv`. The dispatcher's scratch cell is one of the claims' `Free` bytes;
- `wNz`: `malloc`'s result, tested; `msgNz`: `CommitEntry`;
- `sink`: `merkle_sinkFrames`, from the realization of the sink's steps (`KeepRealizedIn`), which stays a hypothesis
  here: its owner is the sink's side (`SinkStepsRealizedIn`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.TransformFacts
open ProverAsm.Contract.Commit.SinkRealized ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

/-! ## The job's bytes at the call -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **`absorb`'s tables are apart from the regions some code writes**: they are read-only regions of `CommitPre`'s. -/
theorem absorbTabs_apart_rw (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (dm : DataMem)
    {t : BitVec 64 × Nat} (ht : t ∈ (absorbTabs (slotBytes dm)).map fun t ↦ (t.1, t.2.length)) :
    ∀ r ∈ rwK sc m0 msg, Apart t.1 t.2 r.1 r.2 := by
  have hK : t ∈ roK := absorbTabs_roK dm ht
  have hT : t ∈ roT := List.mem_append_left _ hK
  intro r hr
  exact (commit_ro h).cross hT hr

/-- **A byte of one of the builder's blocks at the call**: of what the runtime could change at the start, off the
runtime, in none of the call's regions and the scratches, and no byte a dispatch reads. -/
def BlkByte (σ0 σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) (msg : List K) (buf : BitVec 64) (n : Nat) (ev tb q : BitVec 64) : Prop :=
  RtMem σ0 T sc.lines m0.dmem q ∧ OffRt σ T sc.tbs sc.off lines q ∧
    ¬ InRegions (argRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
    ¬ DispatchReads pool wp T cell m0.dmem q

/-- **A slot of the frame that holds a byte of the job**: the builder's `1344(%rsp)` or the sink's environment
`296(%rsp)`. -/
def SlotJ (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (frameAt m0 1344) 328 q ∨ InRange (frameAt m0 296) 8 q

/-- **A byte of the job at the call**: a slot of the frame, a byte of one of the builder's blocks, or a byte of one of
`absorb`'s tables. -/
def JByte (σ0 σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) (msg : List K) (buf : BitVec 64) (n : Nat) (ev tb q : BitVec 64) : Prop :=
  SlotJ m0 q ∨ BlkByte σ0 σ T pool wp cell sc lines m0 msg buf n ev tb q ∨
    ∃ t ∈ absorbTabs (slotBytes m0.dmem), InRange t.1 t.2.length q

variable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
  (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
  {buf ev tb : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d)
  (hft : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d)

/-- A job's slot of the frame is in `proveCommitLoc`'s frame. -/
theorem SlotJ.frame (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : SlotJ m0 q) : InRegions (proveCommitLoc.frame m0) q :=
  hq.elim (slot_loc h (o' := 1344) (n' := 328) (by decide) le_rfl le_rfl (by decide) (by decide))
    (slot_loc h (o' := 296) (n' := 8) (by decide) le_rfl le_rfl (by decide) (by decide))

include h hSr hrt hd hfb hft in
/-- A job's slot of the frame at the call: off the runtime, in none of the call's regions and the scratches, no byte a
dispatch reads, and none of the stack argument's word. -/
theorem SlotJ.facts {q : BitVec 64} (hq : SlotJ m0 q) :
    OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (argRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
      ¬ DispatchReads pool wp T cell m0.dmem q ∧ ¬ InRange (frameAt m0 0) 8 q := by
  have h0 : ∀ {o n' : Nat}, 0 < n' → o + n' ≤ 2888 → 8 ≤ o → InRange (frameAt m0 o) n' q →
      ¬ InRange (frameAt m0 0) 8 q := fun hn hon ho hq h0 ↦
    not_both_of_apart (apart_slots h (o := 0) (n := 8) (by decide) hn (by decide) hon (.inl ho))
      (noWrap_slot h (by decide) (by decide)) (noWrap_slot h hn hon) h0 hq
  rcases hq with hq | hq
  · obtain ⟨-, h1, h2, h3⟩ := slot_byte (msg := msg) h hSr hrt hd hfb hft hq
    exact ⟨h1, h2, h3, h0 (by decide) (by decide) (by decide) hq⟩
  · obtain ⟨-, h1, h2, h3⟩ := frameSlot_byte (msg := msg) h hSr hrt hd hfb hft (o' := 296) (n' := 8) (by decide)
      (by decide) (by decide) (.inl (by decide)) (.inl (by decide)) (.inr (by decide)) (.inl (by decide)) hq
    exact ⟨h1, h2, h3, h0 (by decide) (by decide) (by decide) hq⟩

include h hSr hrt hd hfb hft in
/-- **No byte of the job is one of the call's writable regions** (`TransformEntryAt.offJ`). -/
theorem entry_offJ {q : BitVec 64} (hj : JByte σ0 σ T pool wp cell sc lines m0 msg buf n ev tb q) :
    ¬ InRegions (callRw sc m0 msg buf n ev tb) q := by
  have hS : 8 ≤ S := by omega
  -- an argument's region is one of `argRegions`
  have harg : ∀ {r}, r ∈ argRw m0 msg buf n ev tb → InRange r.1 r.2 q →
      InRegions (argRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q := fun hr hin ↦
    ⟨_, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩
  rintro ⟨r, hr, hin⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- the stack argument's word
    rcases hj with hj | hj | ⟨t, ht, hq⟩
    · exact (hj.facts h hSr hrt hd hfb hft).2.2.2 hin
    · exact rtMem_not_prot hj.1 (prot_frame h hS (h.2.2.1.inFrag_slot (show 0 + 8 ≤ 2888 by decide) hin))
    · exact (absorbTabs_byte h hS ht hq).2 (slotW_frame (show (0, 8) ∈ slotsW by decide) hin)
  rcases List.mem_append.mp hr with hr | hr
  · -- the arguments' regions
    rcases hj with hj | hj | ⟨t, ht, hq⟩
    · exact (hj.facts h hSr hrt hd hfb hft).2.1 (harg hr hin)
    · exact hj.2.2.1 (harg hr hin)
    · obtain ⟨hP, hW⟩ := absorbTabs_byte h hS ht hq
      have htR := List.mem_map_of_mem (f := fun t : BitVec 64 × List UInt8 ↦ (t.1, t.2.length)) ht
      rcases argRw_cases hr with ⟨o, k, o', k', rfl, -, hs, h1, h2, h3, hk, -⟩ | rfl | rfl | hr
      · refine hW (slotW_frame hs ?_)
        have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
        have e1 : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
        have e2 : (frameAt m0 o').toNat = (rspOf m0).toNat + o' := toNat_add_ofNat _ _ (by omega)
        dsimp only at hin
        rw [inRange_iff (by rw [e1]; omega), e1] at hin
        rw [inRange_iff (by rw [e2]; omega), e2]
        omega
      · exact not_both_of_apart (absorbTabs_apart_rw h _ htR _ msg_rwK) (absorbTabs_noWrap h htR)
          (commit_entry h (rsK0_mem List.mem_cons_self)).1.1 hq hin
      · exact hP.not_fresh hfb hin
      · exact hP.not_fresh (hft r hr (pos_of_inRange hin)) hin
  · -- `IN_TASK`'s byte
    obtain rfl := List.mem_singleton.mp hr
    have hrs : (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ∈ rsK sc m0 msg := inline_rsK it_inlR
    rcases hj with hj | hj | ⟨t, ht, hq⟩
    · exact frame_not_rs h (hj.frame h) hrs hin
    · exact rtMem_not_prot hj.1 ((regP_inline (msg := msg) h hSr hrt hd it_inlR).2.2 q hin).1
    · have htR := List.mem_map_of_mem (f := fun t : BitVec 64 × List UInt8 ↦ (t.1, t.2.length)) ht
      exact not_both_of_apart (absorbTabs_apart_rw h _ htR _ it_rwK) (absorbTabs_noWrap h htR)
        (commit_entry h hrs).1.1 hq hin

include h in
/-- **No byte of the job is one of the sink's `call` slot's** (`TransformEntryAt.slotJ`): the slot is apart from
`absorb`'s tables (`CommitEntry.sinkSlot`). -/
theorem entry_slotJ (hsl : ∀ t ∈ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot],
      Apart slotR.1 slotR.2 t.1 t.2) {q : BitVec 64}
    (hj : JByte σ0 σ T pool wp cell sc lines m0 msg buf n ev tb q) : ¬ InRange slotR.1 slotR.2 q := by
  intro hin
  rcases hj with hj | hj | ⟨t, ht, hq⟩
  · exact frame_not_rs h (hj.frame h) sinkVt_rs (slotR_sub h hin)
  · exact rtMem_not_prot hj.1 (prot_sinkSlot h hin)
  · have htR := List.mem_map_of_mem (f := fun t : BitVec 64 × List UInt8 ↦ (t.1, t.2.length)) ht
    have hnw : NoWrap slotR.1 slotR.2 := by
      have hv := sinkVt_noWrap h
      have e := slotR_toNat h
      unfold NoWrap at hv ⊢
      dsimp only at hv e ⊢
      omega
    exact not_both_of_apart (hsl _ (absorbTabs_regions (slotBytes_length m0.dmem) ▸ htR)) hnw
      (absorbTabs_noWrap h htR) hin hq

/-! ## What `transform` keeps -/

section
variable (hS : 8 ≤ S) {jt : Label × List UInt8} (hj : TableInPlace proveCommitLoc jt cell S σ0 T pool wp sc msg m0)

include h hS hj in
/-- **A byte of the call's read-only regions** is protected, and no slot of the frame. -/
theorem ro_regs_byte {q : BitVec 64} (hq : InRegions (roE jt) q) :
    Prot σ0 T sc m0 q ∧ ¬ InRegions (proveCommitLoc.frame m0) q := by
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨prot_sinkSlot h hin, fun hf ↦ frame_not_rs h hf sinkVt_rs (slotR_sub h hin)⟩
  rcases List.mem_append.mp hr with hr | hr
  · have hrs : r ∈ rsK sc m0 msg := roT_rs (roCall_roT hr)
    refine ⟨?_, fun hf ↦ frame_not_rs h hf hrs hin⟩
    refine prot_rs h hrs ?_ hin
    obtain ⟨hro, -, htls, -, -⟩ := commit_inline h
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · have hc : r ∈ roK := List.mem_append_left _ (List.mem_append_left _ (transform_commit hr))
        exact (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (roK_ro hc)).1
      · exact (hro r (List.mem_append_left _ hr)).1
    · simp only [ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl
      · exact htls
      · exact (commit_scratchTls h).1
  · obtain rfl : r = jtR jt := List.mem_singleton.mp hr
    exact ⟨(jt_byte h hS hj hin).1, fun hf ↦ hj.frame q hf ⟨_, hr, hin⟩⟩

include h hS hj in
/-- **The bytes of the call's read-only regions that are the job's
keep their values in every memory that meets the sink's
invariant** (`TransformEntryAt.roJ`): they are bytes of `absorb`'s tables, whose bytes the invariant states. The job's
bytes may well meet `transform`'s read-only data: the linker merges equal constants. -/
theorem entry_roJ (hro : RoKept m0 d) {d' : DataMem} (hI : ∀ t ∈ keepTabs m0, BytesAt d' t.1 t.2) {q : BitVec 64}
    (hq : InRegions (roE jt) q)
    (hJ : JByte σ0 σ T pool wp cell sc lines m0 msg buf n ev tb q) : d'.get? q = d.dmem.get? q := by
  obtain ⟨hP, hF⟩ := ro_regs_byte h hS hj hq
  rcases hJ with hJ | hJ | ⟨t, ht, hin⟩
  · exact absurd (hJ.frame h) hF
  · exact absurd hP (rtMem_not_prot hJ.1)
  · have hnw := absorbTabs_noWrap h (List.mem_map_of_mem (f := fun t : BitVec 64 × List UInt8 ↦ (t.1, t.2.length)) ht)
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
    exact (hI t (List.mem_append_left _ ht) i hi).trans (absorbTabs_kept h hro ht i hi).symm

include h hS hSr hrt hd hj in
/-- **What `transform` and its jobs keep** (`Held`, at the call's regions): protected bytes, bytes the
pool reads, and bytes of the window's buffer or the table's. -/
theorem held_cases {q : BitVec 64}
    (hq : scratchRet d Sr q ∨
      InRegions (callRw sc m0 msg buf n ev tb ++ roE jt) q ∨
        PoolReads pool wp T cell sc.tbs sc.off d.dmem q) :
    Prot σ0 T sc m0 q ∨ PoolReads pool wp T cell sc.tbs sc.off d.dmem q ∨
      ∃ r ∈ (buf, n) :: tableBlocks m0 ev tb, InRange r.1 r.2 q := by
  rcases hq with hs | ⟨r, hr, hin⟩ | hp
  · exact .inl (prot_callee h hSr hd hs)
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (prot_frame h hS (h.2.2.1.inFrag_slot (show 0 + 8 ≤ 2888 by decide) hin))
      rcases List.mem_append.mp hr with hr | hr
      · rcases argRw_cases hr with ⟨o, k, o', k', rfl, -, -, -, h2, h3, -, -⟩ | rfl | rfl | hr
        · exact .inl (prot_frame h hS (h.2.2.1.inFrag_slot (show o + k ≤ 2888 by omega) hin))
        · exact .inl ((regP_msg (msg := msg) h hSr hrt hd).2.2 q hin).1
        · exact .inr (.inr ⟨_, List.mem_cons_self, hin⟩)
        · exact .inr (.inr ⟨r, List.mem_cons_of_mem _ hr, hin⟩)
      · obtain rfl := List.mem_singleton.mp hr
        exact .inl ((regP_inline (msg := msg) h hSr hrt hd it_inlR).2.2 q hin).1
    · exact .inl (ro_regs_byte h hS hj ⟨r, hr, hin⟩).1
  · exact .inr (.inl hp)

include h hS hrt hj in
/-- **The call's regions are apart from the scratches** (`TransformEntryAt.scr`), from the call's own `ScratchPre`. -/
theorem entry_scr (hSP : ScratchPre T { sc with lines := lines } (callRegions sc m0 msg buf n ev tb)) :
    ScratchPre T { sc with lines := lines }
      (callRw sc m0 msg buf n ev tb ++ roE jt) := by
  rintro q hs ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hSP q hs ⟨_, List.mem_cons_self, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hSP q hs ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact hSP q hs ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ it_inlR), hin⟩
  · exact (ro_regs_byte h hS hj ⟨r, hr, hin⟩).1.not_scratch hrt hs

include h hS hrt hj in
/-- **The call's regions hold no byte a dispatch reads** (`TransformEntryAt.shared`), from the call's own
`SharedApart`. -/
theorem entry_shared
    (hSA : SharedApart σ Sr pool wp T cell { sc with lines := lines } (callRegions sc m0 msg buf n ev tb) d)
    {q : BitVec 64} (hq : DispatchReads pool wp T cell d.dmem q) :
    ¬ InRegions (callRw sc m0 msg buf n ev tb ++ roE jt) q := by
  have hC : ∀ r ∈ callRegions sc m0 msg buf n ev tb, ¬ InRange r.1 r.2 q := fun r hr hin ↦
    (hSA.2.2.2 q hq).2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
  have hR : ∀ r ∈ rsK sc m0 msg, ¬ InRange r.1 r.2 q := fun r hr hin ↦
    (h.2.2.1.reads (reads_start hrt hq)).2.2.2
      ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)), hin⟩
  rintro ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hC _ List.mem_cons_self hin
    rcases List.mem_append.mp hr with hr | hr
    · exact hC r (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))) hin
    · obtain rfl := List.mem_singleton.mp hr
      exact hC _ (List.mem_cons_of_mem _ (List.mem_append_right _ it_inlR)) hin
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hR sinkVt sinkVt_rs (slotR_sub h hin)
    rcases List.mem_append.mp hr with hr | hr
    · exact hR r (roT_rs (roCall_roT hr)) hin
    · obtain rfl : r = jtR jt := List.mem_singleton.mp hr
      exact (jt_byte h hS hj hin).2.2 (reads_start hrt hq)

include h hS hrt hj in
/-- **No call writes the jump table** (`TransformEntryAt.jtSafe`). -/
theorem entry_jtSafe (hk : Kept m0.dmem d.dmem) :
    ProverAsm.Statement.RodataSafe σ pool wp T d.dmem (ProverAsm.Statement.tableRegions [jt]) := by
  intro r hr
  obtain rfl : r = jtR jt := List.mem_singleton.mp hr
  obtain ⟨hm, hro⟩ := hj.rodata _ hr
  exact ⟨fun i hi ↦ hk _ (hm i hi), fun i hi ↦ ⟨(jt_byte h hS hj (inRange_add _ hi)).1.not_own hrt,
    fun hp ↦ (hro i hi).2 (hrt.2.2.2.1 _ hp)⟩⟩

end

end

/-! ## The bytes from the builder's state -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **What the builder's state gives at `transform`'s call** (`J`, from `sinkReady`'s reading of it): the start's data
memory kept, the pins' blocks, the job's bytes and the heap's byte by byte (`JByte`, `BlkByte`), the invariant's
nodes and counters off the claims' `Free`, and the flags allocated from the second window on. -/
theorem j_bytes (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {b w : Nat} (hb1 : b ≤ 1) (hwb : w ≤ 2 ^ b)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {buf ev tb : BitVec 64}
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin
      (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w) σ lines d) :
    Kept m0.dmem d.dmem ∧ buf = pin.buf ∧ b = pin.b ∧ tableBlocks m0 ev tb = tableBlocks m0 pin.ev pin.tb ∧
      (∀ q, keepJ m0 lanes pin q →
        JByte σ0 σ T pool wp cell sc lines m0 msg buf (8 * winWords m0 b) ev tb q) ∧
      (∀ q, HdrW (frameAt m0 1344) q ∨
        InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
          SlotJ m0 q ∨ BlkByte σ0 σ T pool wp cell sc lines m0 msg buf (8 * winWords m0 b) ev tb q) ∧
      (∀ q, HeapAt (merkleHeap (frameAt m0 1344)) d.dmem q →
        BlkByte σ0 σ T pool wp cell sc lines m0 msg buf (8 * winWords m0 b) ev tb q) ∧
      (w < 2 ^ b → ∃ q, HeapAt (merkleHeap (frameAt m0 1344)) d.dmem q) := by
  obtain ⟨hos, hnwo, ⟨hla, hk0, -, -⟩, st, fp, done, -, -, hO, ⟨x, hR, hI, rfl, rfl, -, hst, -⟩, -⟩ := hJ
  have hL := layout_of_pin h (by omega) hps
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hcx.hh]
  have hos' : (buf, 8 * winWords m0 b) :: tableBlocks m0 ev tb =
      (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 pin.ev pin.tb := hos
  obtain ⟨hbuf, hww⟩ := Prod.mk.inj (List.cons.inj hos').1
  have hbp : b = pin.b := winWords_inj hb1 (b_of_pin h hps).1 (log_rw_pos h).1 (log_rw_pos h).2
    (Nat.eq_of_mul_eq_mul_left (by decide) hww)
  -- a byte of one of the builder's regions
  have hreg : ∀ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem)
      x.1).tail, ∀ q, InRange r.1 r.2 q →
      BlkByte σ0 σ T pool wp cell sc lines m0 msg buf (8 * winWords m0 b) ev tb q := fun r hr q hrq ↦ by
    obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r hr (pos_of_inRange hrq)
    exact ⟨hrm q hrq, (blk_byte h hSr hrt hd hla hnwo hrl hrm hoff hap hrq).2⟩
  have hcom : ∀ r ∈ commonRegions pin.np pin.up pin.ups x.1, ∀ q, InRange r.1 r.2 q →
      BlkByte σ0 σ T pool wp cell sc lines m0 msg buf (8 * winWords m0 b) ev tb q := fun r hr ↦
    hreg r (by rw [regions_tail]; exact List.mem_append_left _ hr)
  have hown : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut [] q →
      SlotJ m0 q ∨ BlkByte σ0 σ T pool wp cell sc lines m0 msg buf (8 * winWords m0 b) ev tb q := by
    rintro q (ho | hw)
    · rcases merkleOwn_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq (ups_of_pin hps).1 (ups_of_pin hps).2
        ho with hs | ⟨r, hr, hrq⟩
      · exact .inl (.inl hs)
      · exact .inr (hcom r hr q hrq)
    · exact .inl (.inl (hdrW_slot hw))
  have hlen : OnceDone (frameAt m0 1344) d.dmem → flagsLen (frameAt m0 1344) d.dmem = cx.G0 := fun ho ↦
    (MerkleInst.len_word hL.hdr hR ((MerkleInst.onceDone_iff hL.hdr hR).mp ho)).2
  have hG0 : 0 < cx.G0 := Nat.two_pow_pos _
  refine ⟨hk0, hbuf, hbp, (List.cons.inj hos').2, ?_, fun q hq ↦ hown q (hq.elim Or.inr merkleJ_builder), ?_, ?_⟩
  · rintro q ((h1 | h1 | h1 | h1 | ⟨t, ht, h1⟩) | hw)
    · exact (hown q (.inl (.inl h1))).imp_right .inl
    · exact (hown q (.inl (.inr (.inl h1)))).imp_right .inl
    · exact (hown q (.inl (.inr (.inr (.inl h1))))).imp_right .inl
    · exact (hown q (.inl (.inr (.inr (.inr (.inl h1)))))).imp_right .inl
    · rcases List.mem_append.mp ht with ht | ht
      · exact .inr (.inr ⟨t, ht, h1⟩)
      · rw [List.mem_singleton.mp ht, envTab_length] at h1
        exact .inl (.inr h1)
    · exact (hown q (.inr hw)).imp_right .inl
  · rintro q ⟨b', hb', hq⟩
    unfold merkleHeap at hb'
    split at hb'
    · rename_i ho
      rw [List.mem_singleton.mp hb'] at hq
      have hfo : flagsOf (frameAt m0 1344) d.dmem =
          some (flagsPtr (frameAt m0 1344) d.dmem, flagsLen (frameAt m0 1344) d.dmem) := by
        unfold flagsOf; exact ite_eq_left ho
      refine hreg _ ?_ q hq
      rw [regions_tail, hfo]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact absurd hb' List.not_mem_nil
  · -- a window is done: its first task is past its first step, so the flags are allocated
    intro hlt
    subst hbp
    have hbb := (b_of_pin h hps).2
    rw [← hcx.hb, ← hcx.hh] at hbb
    have htw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
    have hG : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b = cx.G0 := by
      show _ = 2 ^ (cx.sh.h - cx.sh.b)
      rw [← Nat.pow_add]; congr 1; omega
    have hlt' : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * w < cx.G0 := hG ▸ Nat.mul_lt_mul_of_pos_left hlt htw0
    rw [Nat.sub_sub_self hwb] at hst
    have hns : ¬ MerkleInst.AtStart (x.2 (2 ^ (cx.sh.h - cx.sh.b - pin.b) * w)) := fun hs ↦
      Nat.lt_irrefl _ ((hst _ hlt').mp hs)
    have ho : OnceDone (frameAt m0 1344) d.dmem := (MerkleInst.onceDone_iff hL.hdr hR).mpr ⟨_, hlt', hns⟩
    refine ⟨flagsPtr (frameAt m0 1344) d.dmem, _, mem_merkleHeap ho, ?_⟩
    show InRange _ (flagsLen (frameAt m0 1344) d.dmem) _
    rw [hlen ho]
    unfold InRange
    simpa using hG0

/-! ## The entry -/

omit [Host] in
/-- **The window's tasks**: window `w` of `2^b` starts at task `2^(h - k - b) · (w - 1)` and has `2^(h - k - b)`
tasks, each of `2^k` rows, `k` the block log and `2^h` the codeword's rows. -/
theorem win_tasks [Kraken.Labels] {b w : Nat} {buf : BitVec 64} (hh : cx.sh.h = codeLogOf m0)
    (hbb : cx.sh.b + b ≤ cx.sh.h) :
    (keepArgs m0 msg b w buf).firstRow = 2 ^ (cx.sh.h - cx.sh.b - b) * (w - 1) * 2 ^ cx.sh.b ∧
      (keepArgs m0 msg b w buf).windowRows / 2 ^ cx.sh.b = 2 ^ (cx.sh.h - cx.sh.b - b) := by
  have hwr : 2 ^ (codeLogOf m0 - b) = 2 ^ (cx.sh.h - cx.sh.b - b) * 2 ^ cx.sh.b := by
    rw [← hh, ← Nat.pow_add, show cx.sh.h - cx.sh.b - b + cx.sh.b = cx.sh.h - b by omega]
  refine ⟨?_, ?_⟩
  · show 2 ^ (codeLogOf m0 - b) * (w - 1) = _
    rw [hwr, Nat.mul_right_comm]
  · show 2 ^ (codeLogOf m0 - b) / 2 ^ cx.sh.b = _
    rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **The bytes the Merkle sink's calls write** besides their stack and the flags: the header's words, the nodes and the
counters. None is a byte of a read-only table. -/
abbrev KeepWj (lanes : Nat) (m0 : MachineData) (pin : JPins) (q : BitVec 64) : Prop :=
  HdrW (frameAt m0 1344) q ∨
    InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q

/-- **The Merkle sink's code realizes its claims' steps on each window, with the frames a trampoline needs**
(`SinkStepsRealizedIn`), at every pin of every start, the model's flags at a gap in the hole: some aligned words `L`
and `O`, the first among the calls' own bytes (`KeepWj`) and the flags, and some `Place` in the hole for the model's new
heap blocks. The open part of `keep_entry`; its owner is the sink's side. -/
def KeepRealizedIn (rt : Runtime) (S Ss lanes : Nat) (cell : BitVec 64) : Prop :=
  ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
    ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → (∀ i < cx.G0, InHole (a + BitVec.ofNat 64 i)) → ∀ w, 0 < w → w ≤ 2 ^ pin.b →
        ∃ (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) (Place : BitVec 64 → Prop),
          (∀ d, AlignedWords (L d)) ∧ AlignedWords O ∧
          (∀ d q, InWords (L d) q → KeepWj lanes m0 pin q ∨ HeapAt (merkleHeap (frameAt m0 1344)) d q) ∧
          (∀ q, Place q → InHole q) ∧
          SinkStepsRealizedIn Host.exe rt Ss (keepSink m0) (keepJob cx σ0 T sc lanes m0 msg pin a)
            (keepJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
            (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
            (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
              (keepArgs m0 msg pin.b w pin.buf).lane) L O Place (KeepWj lanes m0 pin)
            (Ctx.mStepsL (MerkleInst.cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
              (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a))
              (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1))) MerkleInst.l0
            ((keepJob cx σ0 T sc lanes m0 msg pin a).Ready (keepArgs m0 msg pin.b w pin.buf).firstRow
              (keepArgs m0 msg pin.b w pin.buf).windowRows cx.sh.b
              (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
                (keepArgs m0 msg pin.b w pin.buf).lane))
            (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc))

/-- **`commit_keeping`'s calls of `transform` meet its entry facts** (`KeepEntry` at `CommitEntry` and
`TransformEntry`), `jt` the gathered passes' jump table, of a byte or more. Open: the realization of the sink's steps
(`hreal`). -/
theorem keep_entry {Ss : Nat} {jt : Label × List UInt8} (hjp : 0 < jt.2.length) (hSr : Sr + 8 ≤ S)
    (hreal : KeepRealizedIn rt S Ss lanes cell) :
    KeepEntry (CommitEntry proveCommitLoc jt cell S) (TransformEntry Host.exe rt Sr Ss cell jt) rt S Sr lanes
      cell := by
  rintro σ0 T pool wp sc msg m0 h ⟨hmsg, hj, hsl⟩ pin σp dp hps cx hcx a hg hgh b w buf ev tb σ lines d hb1 hw0 hwb hd
    hrdi hrsi hro hf hrt hfb hlb ⟨-, hbn⟩ hntt hftL ⟨hJ, hhole⟩ -
  have hS : 8 ≤ S := by omega
  obtain ⟨hk0, rfl, rfl, htb, hJb, hJm, hHb, hOnce⟩ := j_bytes h hSr hps hcx hb1 hwb hrt hd hJ
  have hft : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d := fun r hr hn ↦ (hftL r hr hn).1
  have hL := layout_of_pin h hS hps
  have hfa := flags_of_pin hps hg
  have hbb := (b_of_pin h hps).2
  rw [← hcx.hb, ← hcx.hh] at hbb
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hcx.hh]
  -- the call's own regions
  have hpos : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 := by
    have hN0 := (log_rw_pos h).1
    intro r hr
    simp only [tableBlocks, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Nat.mul_pos (by decide) (evals_pos hN0)
    · exact Nat.mul_pos (by decide) hN0
  have hn0 : 0 < 8 * winWords m0 pin.b :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (log_rw_pos h).2)
  obtain ⟨hR, hSP, -, -, hSA⟩ := call_regions (msg := msg) h hSr hrt hk0 hd hfb hlb hn0 fun r hr hn ↦
    ⟨(hftL r hr hn).1, (hftL r hr hn).2, (hps.2.2.2.2.2.2.2.1 r (htb ▸ hr) hn).1⟩
  have hstk : off (rspOf d) 8 = frameAt m0 0 := by
    show rspOf d + BitVec.ofNat 64 8 = _
    rw [hd, fragBase_frame m0 (o := 0) rfl]
  have hrwE : entryRw { sc with lines := lines } (keepArgs m0 msg pin.b w pin.buf) ev tb d =
      callRw sc m0 msg pin.buf (8 * winWords m0 pin.b) ev tb := by
    unfold entryRw
    rw [hstk, hrdi, hrsi]
    rfl
  have hT0 : 0 < T := by
    obtain ⟨⟨-, -, ⟨w0, -, hw⟩, -⟩, -⟩ := hrt.2.2.1
    omega
  have hArt : ∀ q, keepArena σ0 T sc lanes m0 pin q → RtMem σ0 T sc.lines m0.dmem q := fun _ hq ↦ hq.1
  have hAF : ∀ q, keepArena σ0 T sc lanes m0 pin q → ¬ keepFree T sc q := fun q ha ⟨i, hi, hc⟩ ↦
    cell_not_rtMem h hi hc ha.1
  have hF : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      ¬ keepFree T sc q := fun q hq ↦ ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1
  have hk : (keepArgs m0 msg pin.b w pin.buf).blockLog T = cx.sh.b := hcx.hb.symm
  -- the window's tasks
  have htw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
  obtain ⟨hfirst, hwt⟩ := win_tasks (msg := msg) (w := w) (buf := pin.buf) hcx.hh hbb
  have hHeld : ∀ q, Held Sr T pool wp cell { sc with lines := lines } (keepArgs m0 msg pin.b w pin.buf) jt ev tb d q →
      Prot σ0 T sc m0 q ∨ PoolReads pool wp T cell sc.tbs sc.off d.dmem q ∨
        ∃ r ∈ (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 ev tb, InRange r.1 r.2 q := fun q hq ↦ by
    unfold Held at hq
    rw [hrwE] at hq
    exact held_cases h hSr hrt hd hS hj hq
  refine ⟨ev, tb, hrsi ▸ hntt, ?rw, ?scr, ?shared, entry_jtSafe h hrt hS hj hk0, jt_tablesAt h hSr hj hf hk0 hd,
    fun q hq hJq ↦ entry_offJ h hSr hrt hd hfb hft (hJb q hJq) (hrwE ▸ hq),
    fun q hq hJq ↦ entry_slotJ h hsl (hJb q hJq) hq, fun d' q hI hq hJq ↦ ?roJ,
    fun q hq hH ↦ ?heap, fun q _ hq hA ↦ ?fresh, fun _ cl e0 e e' hcl hr hs hsm ↦ ?conv, hbn, hmsg, ?sink⟩
  case rw => rw [hrwE]; exact callRo h hSr hj hjp hrt hd hfb hlb hn0 hftL hpos hR
  case scr => rw [hrwE]; exact entry_scr h hrt hS hj hSP
  case shared => rw [hrwE]; exact fun q hq ↦ entry_shared h hrt hS hj hSA hq
  case roJ =>
    have hI' : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
        (builder0 lanes m0).cut (builder0 lanes m0).leaves (keepTabs m0) (keepArena σ0 T sc lanes m0 pin)
        (keepFree T sc) d' := hI
    exact entry_roJ h hS hj hro hI'.2.2.2.1 hq (hJb q hJq)
  case heap =>
    have hB := hHb q hH
    rcases hHeld q hq with hP | hP | ⟨r, hr, hin⟩
    · exact rtMem_not_prot hB.1 hP
    · exact rtMem_not_poolReads h hS hrt hP hB.1
    · refine hB.2.2.1 ⟨r, List.mem_append_left _ (List.mem_append_left _ ?_), hin⟩
      simp only [nttRegions, List.cons_append, List.nil_append, tableBlocks, List.mem_cons, List.not_mem_nil,
        or_false] at hr ⊢
      rcases hr with e | e | e
      · exact .inr (.inr (.inl e))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
  case fresh =>
    have hA' : keepArena σ0 T sc lanes m0 pin q := hA
    rcases hHeld q hq with hP | hP | ⟨r, hr, hin⟩
    · exact rtMem_not_prot hA'.1 hP
    · exact rtMem_not_poolReads h hS hrt hP hA'.1
    · refine hA'.2 ⟨r, ?_, hin⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_append_right _ (htb ▸ hr))
  case conv =>
    rw [hk] at hr hsm ⊢
    exact merkle_claimConv (cx := cx) (keepArgs m0 msg pin.b w pin.buf) hL hAF hfa hfirst
      (fun q hq ↦ ⟨0, hT0, hq⟩) hcl hr hs hsm
  case sink =>
    have hcell : ∀ i < 8, ¬ Hdr (frameAt m0 1344) (cell + BitVec.ofNat 64 i) ∧
        ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          (cell + BitVec.ofNat 64 i) ∧ ¬ keepArena σ0 T sc lanes m0 pin (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hc : DispatchReads pool wp T cell m0.dmem (cell + BitVec.ofNat 64 i) :=
        .inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
      refine ⟨fun ⟨o, ho, e⟩ ↦ frame_not_reads h (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide)
        (by rw [e]; exact ProverAsm.Runtime.inRange_add ho)) hc, fun hb ↦ ?_, fun ha ↦ rtMem_not_reads h ha.1 hc⟩
      exact (hJm _ (.inr hb)).elim (fun hs ↦ (hs.facts h hSr hrt hd hfb hft).2.2.1 hc) fun hb ↦ hb.2.2.2 hc
    obtain ⟨L, O, Place, hLa, hOa, hLJ, hPl, hre⟩ :=
      hreal σ0 T pool wp sc msg m0 h pin σp dp hps cx hcx a hg hgh w hw0 hwb
    have hd0 : HoleUnmapped d.dmem ∨ ∃ q, HeapAt (merkleHeap (frameAt m0 1344)) d.dmem q :=
      (Nat.lt_or_eq_of_le hwb).elim (fun hlt ↦ .inr (hOnce hlt)) fun e ↦
        .inl (hhole (by omega))
    rw [hk, hwt, hrdi, hrsi]
    exact merkle_sinkFrames σ T { sc with lines := lines } cell (keepArgs m0 msg pin.b w pin.buf) cx.sh.b
      (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) _ _ (keepJ m0 lanes pin) _
      d.dmem hL hF hAF hfa hN rfl hfirst hwt htw0 (Nat.dvd_mul_right _ _)
      (fun q hq ↦ ⟨hq.elim Or.inr merkleJ_builder, by
        rw [argRegions_eq]
        exact (hJm q hq).elim (fun hs ↦ (hs.facts h hSr hrt hd hfb hft).2.1) fun hb ↦ hb.2.2.1⟩)
      (fun q hq ↦ by
        rcases hJb q hq with hs | hb | ⟨t, ht, hin⟩
        · exact (hs.facts h hSr hrt hd hfb hft).1
        · exact hb.2.1
        · exact (ro_byte h hSr hrt hk0 hd hfb (absorbTabs_roK m0.dmem (List.mem_map_of_mem ht)) hin).2.1)
      hcell Host.exe rt Ss L O Place hLa hOa hLJ hPl hd0 hre

end

#guard_axioms j_bytes
#guard_axioms keep_entry

end

end ProverAsm.Commit.X64.Keep
