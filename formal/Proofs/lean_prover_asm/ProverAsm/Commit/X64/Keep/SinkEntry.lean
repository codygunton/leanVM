module

public import ProverAsm.Commit.X64.Keep.PoolOff
public import ProverAsm.Commit.X64.Keep.ReadPlace
public import ProverAsm.Commit.X64.Keep.CallDrain
import ProverAsm.Heavy

/-!
# `IN_TASK`'s byte and the sink's vtable against the published job

`Call.SinkOff` (`Ntt/Transform/HaPool.lean`) has three facts that no clause of `transform`'s entry gives. Here they are
at each call of `transform` in `commit_keeping`, from `CommitPre`, `OodEntry` and `ReadPlaced` (which `ImageSource`
gives, `Keep/ImagePlaced.lean`).

- `job_slot`: the `call` slot of the sink's vtable is not one of the job's bytes.
- `job_inTask`: `IN_TASK`'s byte is not of the job, its heap with it, and not of its `Fresh`.
- `sink_off`: the three facts as the clause `InTaskOff` of `TransformPreOnce`.
- `call_inTask`: `IN_TASK` is `0` at the call. The byte is `OodEntry`'s (`OodEntry.inTask`), and no code from the start
  to the call changes it: `transform` sets it and clears it again, so an earlier call keeps it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- A read byte is in the environment's word, or in what the sink's code only reads of the linked file. -/
theorem readAddrs_cases [Kraken.Labels] {m0 : MachineData} {q : BitVec 64} (hq : q ∈ readAddrs m0) :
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
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- A protected byte off the frame's two slots and off `sinkRo` is not one of the job's bytes. -/
theorem not_readJ (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {q : BitVec 64}
    (hP : Prot σ0 T sc m0 q) (h1 : ¬ InRange (frameAt m0 1344) 328 q) (h2 : ¬ InRange (frameAt m0 296) 8 q)
    (h3 : ¬ InRegions sinkRo q) : ¬ readJ m0 lanes pin q := fun hx => by
  rcases readJ_cases hx with hx | hx
  · exact (keepJ_src h hS hps hx).elim h1 fun hx => rtMem_not_prot hx hP
  · exact (readAddrs_cases hx).elim h2 h3

/-- **The `call` slot of the sink's vtable is not one of the job's bytes.** -/
theorem job_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadPlaced S σ0 T pool wp cell sc m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {q : BitVec 64} (hq : InRange commitSinkSlot.1 8 q) :
    ¬ readJ m0 lanes pin q := by
  have hv : (commitSinkVtableLabel, "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_") ∈
      commitVtables ++ transformVtables := List.mem_append_left _ List.mem_cons_self
  obtain ⟨hP, hrs⟩ := vtable_prot h hv hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  exact not_readJ h hS hps hP
    (fun hx => hap _ (slot_loc h (o := 1344) (n := 328) (o' := 1344) (n' := 328) (by decide) le_rfl le_rfl (by decide)
      (by decide) hx) hrs)
    (fun hx => hap _ (slot_loc h (o := 296) (n := 8) (o' := 296) (n' := 8) (by decide) le_rfl le_rfl (by decide)
      (by decide) hx) hrs) (hR.sinkVt q hq)

/-- **`IN_TASK`'s byte is not of the published job**, its heap with it, and not of its `Fresh`, at a call of
`transform`. -/
theorem job_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hS : 8 ≤ S)
    (hR : ReadPlaced S σ0 T pool wp cell sc m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {os : List (BitVec 64 × Nat)} {i : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d) :
    ¬ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
      ¬ keepArena σ0 T sc lanes m0 pin (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  obtain ⟨hP, hf⟩ := first_it h ho hS
  refine ⟨fun hx => hx.elim ?_ fun hx => rtMem_not_prot (keep_heap_src hps hJ hx) hP, fun hx => rtMem_not_prot hx.1 hP⟩
  exact not_readJ h hS hps hP (hf 1344 328 (by decide)) (hf 296 8 (by decide))
    fun ⟨r, hr, hx⟩ => hR.inTask ⟨r, List.mem_cons_of_mem _ hr, hx⟩

/-- **`IN_TASK` is `0` wherever the fragment's memory is the start's but for what it writes** (`FragSame`). -/
theorem fragSame_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hS : 8 ≤ S) {d : MachineData}
    (hf : FragSame S σ0 pool wp T sc m0 d) : d.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0 := by
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hmem (ProverX64V3Clmul.Ntt.Transform.self_one _)
  refine (offStart_same h hf hsome hoff).trans ?_
  have hb := ho.inTask.2.byte (i := 0) (by decide)
  rwa [show sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = sc.tbs 0 + addrOf inTaskDtpoffLabel from
    BitVec.add_zero _] at hb

/-- **`transform`'s clause on `IN_TASK`** (`InTaskOff`), at a call of `commit_keeping`. -/
theorem sink_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hS : 8 ≤ S)
    (hR : ReadPlaced S σ0 T pool wp cell sc m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {os : List (BitVec 64 × Nat)} {i : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d)
    (hJ : JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d) {b w : Nat}
    {buf : BitVec 64} {j : SinkJob} (hj : ∀ q, j.Fresh q → keepArena σ0 T sc lanes m0 pin q) :
    InTaskOff (sc.tbs 0 + addrOf inTaskDtpoffLabel) (keepArgs m0 msg b w buf) j (readJ m0 lanes pin)
      (readHeap lanes m0 pin) d :=
  have ⟨h1, h2⟩ := job_inTask h ho hS hR hps hJ
  ⟨fun _ hq => job_slot h hS hR hps hq, fun _ hq e => hR.inTask ⟨_, List.mem_cons_self, e ▸ hq⟩,
    ⟨h1, fun hx => h2 (hj _ hx)⟩, fragSame_inTask h ho hS hf⟩

/-- **`IN_TASK` is `0` at each call of `transform`**: the walk `wL` from the loop's head `cL` ends at the call in
`e`. -/
theorem call_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hS : 8 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st e : MachineState}
    {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL P g st rel)
    (hm : Match (cL.envAt k g st.data) wL.S0 e.data) :
    e.data.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0 := by
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨-, -, hwr⟩ := wL_ok
  exact fragSame_inTask h ho hS (fragSame_leaf h hA hrs (by decide) hm (by decide) hwr)

end

end

#guard_axioms job_slot
#guard_axioms job_inTask
#guard_axioms fragSame_inTask
#guard_axioms sink_off
#guard_axioms call_inTask

end ProverAsm.Commit.X64.Keep
