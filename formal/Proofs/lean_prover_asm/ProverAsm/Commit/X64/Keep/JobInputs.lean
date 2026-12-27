module

public import ProverAsm.Commit.X64.Keep.CallDrain
public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Commit.X64.Keep.PoolOff
import ProverAsm.Heavy

/-!
# What `transform`'s claims read is not of the sink's job

`job_inputs` proves `JobOff.inputs` at a call of `commit_keeping`: no byte of the table, of `transform`'s read-only
tables or of `SCRATCH`'s `tls_index` is of the published job, and none is of its `Fresh`.

- The table's header is in the frame. Its two buffers are apart from the builder's blocks (`PinStart`, `BlocksOk`), and
  `keepArena` leaves them out.
- The read-only tables and the `tls_index` are protected. The linked file puts them apart from the sink's read bytes
  (`ImageAt.inputs`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

public section

/-- A read byte is in the environment word, or in what the sink's code only reads of the linked file. -/
theorem read_cases [Kraken.Labels] {m0 : MachineData} {q : BitVec 64} (hq : q ∈ readAddrs m0) :
    InRange (frameAt m0 296) 8 q ∨ InRegions sinkRo q := by
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (List.mem_range.mp hi)
  rcases List.mem_append.mp hr with hr | hr
  · exact .inr ⟨r, List.mem_append_left _ hr, hin⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩
    · exact .inl hin
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hin⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **What the claims read is not of the published job**, at a call of `transform`. -/
theorem job_inputs (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hI : ImageSource S σ0 T cell sc m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {i : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hsi : reg d .rsi = frameAt m0 1712)
    {ev tb : BitVec 64} (hN : NttL σ0 m0 σ T lines (pin.buf, 8 * winWords m0 pin.b) ev tb d)
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin
      (otherBlocks m0 (pin.buf, 8 * winWords m0 pin.b) ev tb) i σ lines d) {j : SinkJob}
    (hj : ∀ q, j.Fresh q → keepArena σ0 T sc lanes m0 pin q) : ∀ ev' tb',
    NttAt d.dmem (reg d .rsi) ev' tb' (codeLogOf m0) → ∀ q,
      InRegions (nttRegions (reg d .rsi) ev' tb' (codeLogOf m0) ++
        ProverAsm.Statement.tableRegions transformTables ++ [(addrOf scratchTlsIndexLabel, 16)]) q →
        ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q ∧ ¬ j.Fresh q := by
  intro ev' tb' hN' q hq
  rw [hsi] at hN' hq
  obtain ⟨rfl, rfl⟩ := nttAt_unique hN' hN.1
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hR := hI.readStart h
  -- a protected byte off the sink's slots of the frame and off its read-only memory
  have ro : Prot σ0 T sc m0 q → ¬ InRange (frameAt m0 1344) 328 q → ¬ InRange (frameAt m0 296) 8 q →
      ¬ InRegions sinkRo q → ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q ∧ ¬ j.Fresh q :=
    fun hP hb he hro => prot_off_job h hS hps hJ hj hP hb fun hx => (read_cases hx).elim he hro
  -- a buffer of the table
  have blk : ∀ r ∈ tableBlocks m0 ev' tb', InRange r.1 r.2 q →
      ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem q ∧ ¬ j.Fresh q := fun r hr hin => by
    have h0 := pos_of_inRange hin
    have hfk := (hN.2 r hr h0).1
    have hos : otherBlocks m0 (pin.buf, 8 * winWords m0 pin.b) ev' tb' = pin.os m0 := hJ.1
    have hmem : r ∈ pin.os m0 := hos ▸ List.mem_cons_of_mem _ hr
    have hmem' : r ∈ tableBlocks m0 pin.ev pin.tb := by
      rw [← show tableBlocks m0 ev' tb' = tableBlocks m0 pin.ev pin.tb from (List.cons.inj hos).2]
      exact hr
    refine ⟨fun hx => ?_, fun hx => (hj _ hx).2
      ⟨r, List.mem_append_left _ (List.mem_append_right _ hmem'), hin⟩⟩
    rcases hx with hx | hx
    · rcases readJ_cases hx with hx | hx
      · rcases keepJ_block h hS hps hx with hx | ⟨b, hb, hx⟩
        · exact (prot_frame h hS (hF.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hx)).not_fresh hfk hin
        · have hb0 := pos_of_inRange hx
          exact Fragment.not_apart (hps.2.2.1.2.1 b hb hb0).2.2.2.1 hfk.2.2.2.1 hx hin
            (hps.2.2.2.2.1 b hb hb0 r hmem h0)
      · exact (read_start h hS hR hI.readGot hx).1.not_fresh hfk hin
    · obtain ⟨b, hx, hbw, -, hap⟩ := keep_heap_block hps hJ hx
      exact Fragment.not_apart hbw hfk.2.2.2.1 hx hin (hap r (List.mem_cons_of_mem _ hr) h0)
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · -- the header
        have hin : InRange (frameAt m0 1712) 48 q := hin
        have hfr := hF.inFrag_slot (o := 1712) (n := 48) (by decide) hin
        have e1 : (frameAt m0 1712).toNat = (rspOf m0).toNat + 1712 := toNat_add_ofNat _ _ (by omega)
        have e2 : (frameAt m0 1344).toNat = (rspOf m0).toNat + 1344 := toNat_add_ofNat _ _ (by omega)
        have e3 : (frameAt m0 296).toNat = (rspOf m0).toNat + 296 := toNat_add_ofNat _ _ (by omega)
        have hrs : ¬ InRegions (rsK m0 msg) q := by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
          exact hap _ (slot_loc h (o := 1712) (n := 48) (o' := 1712) (n' := 48) (by decide) le_rfl le_rfl (by decide)
            (by decide) hin)
        rw [inRange_iff (by rw [e1]; omega), e1] at hin
        refine prot_off_job h hS hps hJ hj (prot_frame h hS hfr) (fun hx => ?_) fun hx => ?_
        · rw [inRange_iff (by rw [e2]; omega), e2] at hx
          omega
        · have hx := read_frame h hR hfr hrs hx
          rw [inRange_iff (by rw [e3]; omega), e3] at hx
          omega
      · exact blk r hr hin
    · -- a read-only table
      have hro := hI.link.inputs r (List.mem_append_left _ hr) q hin
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have hct : t ∈ commitTables := List.mem_append_right _ ht
      have hrs : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ rsK m0 msg :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, hct, rfl⟩)))
      obtain ⟨-, -, -, -, -, -, htab, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
      exact ro (prot_rs h hrs (mapped_of_bytes (htab t hct).1.1) hin)
        (fun hx => hap _ (slot_loc h (o := 1344) (n := 328) (o' := 1344) (n' := 328) (by decide) le_rfl le_rfl
          (by decide) (by decide) hx) ⟨_, hrs, hin⟩)
        (fun hx => hap _ (slot_loc h (o := 296) (n := 8) (o' := 296) (n' := 8) (by decide) le_rfl le_rfl (by decide)
          (by decide) hx) ⟨_, hrs, hin⟩) hro
  · -- the `tls_index`
    obtain rfl := List.mem_singleton.mp hr
    have ho := hI.run.index.start h hin fun _ => hI.link.indexOff.thread hin
    exact ro ⟨ho.2.1, mapped_at hI.link.index.1 hin, ho.2.2.1⟩
      (fun hx => ho.2.2.2.2 (hF.inFrag_slot (o := 1344) (n := 328) (by decide) hx))
      (fun hx => ho.2.2.2.2 (hF.inFrag_slot (o := 296) (n := 8) (by decide) hx))
      (hI.link.inputs _ (List.mem_append_right _ List.mem_cons_self) q hin)

end

end

#guard_axioms read_cases
#guard_axioms job_inputs

end ProverAsm.Commit.X64.Keep
