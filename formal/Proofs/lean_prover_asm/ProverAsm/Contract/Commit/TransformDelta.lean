module

public import ProverAsm.Contract.Commit.TransformOnce
import ProverAsm.Heavy

/-!
# What the trusted `TransformPre` does not say, and the proof of `transform` needs

`TransformPreOnce`, the precondition of `transform`'s proof, repeats some facts, and `TransformPre` gives some of them.
`TransformMore` has only the facts that are missing. This is the list for a change of the trusted precondition, with
`SinkAdmissibleOnce` in place of `SinkAdmissible`'s second branch.

- `TransformMore`: the missing facts.
- `TransformPreOnce.of_more`: `TransformPre`, `TransformMore` and `SinkAdmissibleOnce` give `TransformPreOnce`.

`TransformPreOnce` has these facts, and `TransformMore` does not:

- the workers' scratch lines are off the stack: the lines are memory that the runtime can hand out, `TransformPre` puts
  such memory in `Fresh`, and the stack is off `Fresh`. The cells of the scratches stay in `TransformMore`;
- `transform`'s vtables are off all that the call writes (`DispatchOff.vt`) and off the window (`JobOff.window`):
  the vtables are of `callerRo`;
- the stack argument, the two `tls_index`es, the jump table and the vtables are data memory: `TransformPre` and the
  contents say it.

The trusted `InlineDispatchPre` has two of the facts of `TransformMore`: the scratches off the stack, and the
dispatcher's `IN_TASK` clear. `TransformPre` does not use it.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **The byte `q` is off all that `transform` may write** but the result, if it is data memory at the entry `m`. -/
abbrev CallerOff [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : TransformArgs) (m : MachineData) (q : BitVec 64) : Prop :=
  (m.dmem.get? q).isSome → CallerByte S σ T pool wp cell sc a m q

/-- **The facts that `TransformPre` does not say**, at the entry `m` with `S` bytes of stack, for the job `j` with its
bytes `J` and its heap `H`. `IN_TASK`'s byte is the dispatcher's.

The stack and the pool:

- `stack`: the stack is off `Bad` and off the job's `Fresh`;
- `cellStack`: no worker's `SCRATCH` cell is on the stack;

The job:

- `late`: no byte of the job is one that a worker's start writes;
- `heap`: no byte of its heap is one that a dispatch reads;
- `fresh`: the same two facts for its `Fresh`;
- `same`: `Same` relates only memories that agree off the job, `Fresh` and the scratches' cells;
- `cells`, `slot`, `slotArgs`, `slotJob`, `result`, `source`, `inputs`, `got`: as in `JobOff` and `InTaskOff`;

The dispatcher's `IN_TASK`:

- `inTaskSlot`, `inTaskJob`, `clear`: as in `InTaskOff`;
- `inTask`, `inTaskArg`, `inTaskArgs`, `inTaskRo`: as in `CallerMem`;

The memory that the code reads after a call or a dispatch, and the values that it uses:

- `arg`, `argSource`, `argResult`, `ro`, and the fields after them: as in `CallerMem`. -/
structure TransformMore [Kraken.Labels] (Bad : BitVec 64 → Prop) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  stack : ∀ q, scratchRet m S q → ¬ Bad q ∧ ¬ j.Fresh q
  cellStack : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ scratchRet m S q
  late : ∀ q, JobByte J H m.dmem q → ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)
  heap : ∀ q, HeapAt H m.dmem q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q
  fresh : ∀ q, j.Fresh q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q ∧
    ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)
  same : ∀ d d', j.Same d d' → ∀ q, ¬ J q → ¬ j.Fresh q →
    ¬ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d.get? q = d'.get? q
  cells : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ j.Fresh q
  slot : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ scratchRet m S q ∧ ¬ σ.own q ∧
    GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) ∧ ¬ HeapAt H m.dmem q ∧ ¬ j.Fresh q
  slotArgs : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ InRange a.w (8 * (a.windowRows * a.numNtts)) q ∧ ¬ InRange (reg m .r8) 32 q
  slotJob : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ J q
  result : ∀ q, InRange (reg m .rdi) 48 q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  source : ∀ q, InRange (reg m .r8) 32 q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  inputs : ∀ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N → ∀ q,
    InRegions (nttRegions (reg m .rsi) ev tb a.N ++ ProverAsm.Statement.tableRegions transformTables ++
      [(addrOf scratchTlsIndexLabel, 16)]) q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  got : ∀ l ∈ runtimeSyms, ∀ q, InRange (gotAddr l) 8 q → ¬ j.Fresh q
  inTaskSlot : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q →
    q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel
  inTaskJob : ¬ JobByte J H m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
    ¬ j.Fresh (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  clear : m.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
  inTask : CallerOff S σ T pool wp cell sc a m (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskArg : ¬ InRange (off (rspOf m) 8) 8 (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskArgs : ∀ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N →
    ¬ InRegions (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ ProverAsm.Statement.tableRegions transformTables)
      (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskRo : 2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  arg : ∀ q, InRange (off (rspOf m) 8) 8 q → CallerOff S σ T pool wp cell sc a m q
  argSource : Apart (off (rspOf m) 8) 8 (reg m .r8) 32
  argResult : Apart (off (rspOf m) 8) 8 (reg m .rdi) 48
  ro : ∀ r ∈ callerRo, ∀ q, InRange r.1 r.2 q →
    CallerOff S σ T pool wp cell sc a m q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel
  inTaskIndex : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  scratchIndex : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel)
  table : PassTableAt m.dmem
  record : Mapped m.dmem a.win windowBytes
  lanes : a.numNtts ≤ 4096
  msgNe : a.msgPtr ≠ 0
  winNe : a.w ≠ 0
  dtpoff : ScratchDtpoff sc.off
  cxa : CxaThreadAtexitLinked

end

public section

section
variable [Kraken.Labels] {S Ss Ss' : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {a : TransformArgs} {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}
  {Bad : BitVec 64 → Prop} {exe : Executable} {rt : Runtime}

omit [Kraken.Labels] in
/-- A byte of mapped memory. -/
theorem isSome_of_mapped {d : DataMem} {b q : BitVec 64} {n : Nat} (h : Mapped d b n) (hq : InRange b n q) :
    (d.get? q).isSome := by
  have e : b + BitVec.ofNat 64 (q - b).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := h _ hq
  rwa [e] at this

/-- The jump table is data memory. -/
theorem PassTableAt.mapped {d : DataMem} (h : PassTableAt d) : Mapped d (addrOf passTable) 16 := by
  intro i hi
  obtain ⟨v, ⟨hm, -⟩, -⟩ := h.2 (i / 4) (show i / 4 < 4 by omega)
  have := hm (i % 4) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- What the pool's threads may write, with two threads or more, is their memory. -/
theorem lateMem_worker {d : DataMem} {q : BitVec 64} (hT : 2 ≤ T) (h : LateMem σ T sc.tbs q) :
    WorkerMem σ wp T sc.tbs d q :=
  h.elim (fun h => .inr ⟨hT, h⟩) fun ⟨i, _, hi, h⟩ => .inl ⟨i, hi, .inr h⟩

/-- **`transform`'s precondition for a sink with a split initializer**, from the trusted one at some stack `Ss'` of the
sink, what it does not say, and the sink's code at the real stack. -/
theorem TransformPreOnce.of_more {StpS : MachineState → Prop} (hP : TransformPre exe rt S Ss' σ T pool wp cell sc a j J H m)
    (h : TransformMore Bad S σ T pool wp cell sc a j J H m)
    (hsink : SinkAdmissibleOnceTo StpS Bad (dispatchRo T) exe rt Ss T a j J H) :
    TransformPreOnceTo StpS Bad exe rt S Ss σ T pool wp cell sc a j J H m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hvt, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    harg, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr⟩ := id hP
  have ro : ∀ r ∈ callerRo, ∀ q, InRange r.1 r.2 q →
      CallerByte S σ T pool wp cell sc a m q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel := fun r hr q hq =>
    ⟨(h.ro r hr q hq).1 (callerRo_cases (P := fun r => ∀ q, InRange r.1 r.2 q → (m.dmem.get? q).isSome)
      (fun _ => isSome_of_mapped h.inTaskIndex.1) (fun _ => isSome_of_mapped h.scratchIndex.1)
      (fun _ => isSome_of_mapped h.table.mapped) (fun v hv _ => isSome_of_mapped (hvt v hv).1.1) r hr q hq),
      (h.ro r hr q hq).2⟩
  have vt : ∀ v ∈ transformVtables, ∀ q, InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q →
      CallerByte S σ T pool wp cell sc a m q := fun v hv q hq => (ro _ (vtable_ro hv) q hq).1
  refine ⟨h.stack, h.late, h.heap, h.fresh, h.same, ⟨fun q hq hs => ?_, fun hT v hv q hq => ?_⟩,
    ⟨h.cells, h.slot, h.slotArgs, fun v hv q hq => (vt v hv q hq).window, h.result, h.source, h.inputs, h.got⟩,
    ⟨h.slotJob, h.inTaskSlot, h.inTaskJob, h.clear⟩, ⟨Ss', hP⟩, hsink,
    { arg := fun q hq => h.arg q hq (isSome_of_mapped harg hq)
      argSource := h.argSource
      argResult := h.argResult
      inTask := h.inTask (by rw [h.clear]; rfl)
      itArg := h.inTaskArg
      itArgs := h.inTaskArgs
      itRo := h.inTaskRo
      ro := ro
      inTaskIndex := h.inTaskIndex
      scratchIndex := h.scratchIndex
      table := h.table
      record := h.record
      lanes := h.lanes
      msgNe := h.msgNe
      winNe := h.winNe
      dtpoff := h.dtpoff
      cxa := h.cxa }⟩
  · obtain ⟨r, hr, hq⟩ := hq
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.cellStack i hi q hq hs
    · obtain rfl := List.mem_singleton.mp hr
      exact (h.stack q hs).2 (hfr q (.inr (.inr ⟨i, hi, hq⟩)))
  · have c := vt v hv q hq
    exact ⟨c.own, c.stack, c.scr, c.source, fun hx => c.pool (.inl (.inl hx)),
      fun hx => c.pool (.inr (lateMem_worker hT hx))⟩

end

end

#guard_axioms TransformPreOnce.of_more

end ProverAsm.Contract.Commit
