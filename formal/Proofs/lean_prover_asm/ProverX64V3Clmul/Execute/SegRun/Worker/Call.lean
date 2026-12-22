module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Frame

/-!
# The segment worker (x86-64): the call and its entry facts

A call of the segment worker (`Call`): `WorkerSpec`'s arguments and the entry state. Its frame
(`Call.fr`) is a `SegRun.Fr` of `workerFrame` bytes, so its outer memory, `Heapish`, `Clean`,
`RtNow` and the calls into the runtime are `Frame.lean`'s. `Entry` is `WorkerPre`.

- `Entry.ok`: the frame's entry facts;
- `Entry.read_clean`: every region of `workerReads` is clean;
- `Entry.envAt`: the environment's words (`WorkerEnvAt`) from the entry.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel emptyGroupLabel)

@[expose] public section

/-- A call of the segment worker: `WorkerSpec`'s arguments and the entry state. -/
structure Call (T : Type) where
  K : WalkKit T
  rt : Runtime
  S : Nat
  σ : RtState
  plan : Plan
  s : WalkState T
  p : Prediction Arg
  bs : List Nat
  E : WorkerEnv
  hc : VecHdr
  hd : VecHdr
  ha : VecHdr
  hp : VecHdr
  hs : VecHdr
  hcv : VecHdr
  es : Nat → BitVec 64 × Nat
  pcs : Nat
  pg : Nat → BitVec 64
  n : Nat
  m0 : MachineData

namespace Call

variable {T : Type}

/-- The worker's frame. -/
abbrev fr (c : Call T) : Fr := ⟨c.rt, c.S, workerFrame, c.σ, c.m0⟩

/-- The first segment of the range. -/
abbrev lo (c : Call T) : Nat := (reg c.m0 .rsi).toNat

/-- The end of the range. -/
abbrev hi (c : Call T) : Nat := (reg c.m0 .rdx).toNat

/-- The regions the worker reads outside its frame. -/
abbrev reads [Kraken.Labels] (c : Call T) : List Region :=
  workerReads c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.n

/-- The bytes the worker writes outside its frame (`WorkerW`): the slots and the segments' own
cells. -/
abbrev W (c : Call T) (q : BitVec 64) : Prop :=
  WorkerW c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n q

/-- The segments' own cells. -/
def Cells (c : Call T) (q : BitVec 64) : Prop :=
  ∃ c', c.lo ≤ c' ∧ c' < c.hi ∧ OwnCells (seg0 c.s c.p c.bs c') c.pg c.n q

/-- **The worker's outer memory**: the frame's (the runtime's, the callees' stack) and the
segments' own cells, which `walk::<Segment>` writes and the `retain` loops write through a born
window. -/
def Out (c : Call T) (q : BitVec 64) : Prop := c.fr.Out q ∨ c.Cells q

/-- **What a cut's memory may differ in** beyond its dirty ranges: what the runtime may hand out,
the page pointers' `Vec` and the slots. -/
def H (c : Call T) (_ : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  c.fr.Heapish q ∨ InRange c.E.pv 24 q ∨ Slots c.E.base c.lo c.hi q

/-- **The entry's facts**: `WorkerPre`. -/
abbrev Entry [Kraken.Labels] (c : Call T) : Prop :=
  WorkerPre c.K c.rt c.S c.σ c.plan c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.hcv c.es c.pcs
    c.pg c.n c.m0

end Call

end

public section

namespace Call.Entry

variable {T : Type} [Kraken.Labels] {c : Call T} (he : c.Entry)
include he

theorem ok : c.fr.Ok := he.rt

/-- **A region the worker reads is clean.** -/
theorem read_clean {r : Region} (hr : r ∈ c.reads) : c.fr.Clean r.1 r.2 :=
  Fr.clean_of_bytes (he.rNoWrap r hr) fun _ hi =>
    he.rOk _ (.inl ⟨r, hr, inRange_of_lt _ hi⟩)

omit [Kraken.Labels] he in
/-- A clean byte the worker does not write is not its outer memory. -/
theorem not_out {b : BitVec 64} {n : Nat} (hc : c.fr.Clean b n) {i : Nat} (hi : i < n)
    (hw : ¬c.W (b + BitVec.ofNat 64 i)) : ¬c.Out (b + BitVec.ofNat 64 i) := fun h =>
  h.elim (hc.2.2 i hi) fun ⟨c', h1, h2, h⟩ => hw (.inr ⟨c', h1, h2, h⟩)

/-- A byte the worker reads it does not write. -/
theorem read_notW {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) : ¬c.W q :=
  fun hw => (he.wOk q hw).1 hq

/-- A byte of the frame the worker does not write outside it. -/
theorem frame_notW {i : Nat} (hi : i < workerFrame + 8) : ¬c.W (c.fr.base + BitVec.ofNat 64 i) :=
  fun hw => (he.wOk _ hw).2.2.1 (he.ok.frame_scratch (inRange_of_lt _ hi))

/-- A byte of a runtime's GOT slot the worker does not write. -/
theorem got_notW {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬c.W (gotAddr l + BitVec.ofNat 64 i) := he.wGot l hl i hi

/-- A region the worker reads is not its outer memory. -/
theorem read_out {r : Region} (hr : r ∈ c.reads) {i : Nat} (hi : i < r.2) :
    ¬c.Out (r.1 + BitVec.ofNat 64 i) :=
  Call.Entry.not_out (he.read_clean hr) hi (he.read_notW (.inl ⟨r, hr, inRange_of_lt _ hi⟩))

/-- A region the worker reads is apart from the frame. -/
theorem read_frame {r : Region} (hr : r ∈ c.reads) (hn : 0 < r.2) :
    Apart c.fr.base (workerFrame + 8) r.1 r.2 :=
  he.ok.apart_frame hn fun _ hi =>
    (he.rOk _ (.inl ⟨r, hr, inRange_of_lt _ hi⟩)).2.2

/-- The static empty group's 16 `EMPTY` bytes (`consts`). -/
theorem emptyGroup {j : Nat} (hj : j < 16) :
    c.m0.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 j) = some 0xFF := by
  have h := he.consts (emptyGroupLabel, List.replicate 16 ProverAsm.Runtime.HashTable.ctrlEmpty)
    (by simp [workerConsts, Args.argsConsts])
    j (by simpa using hj)
  rw [h, List.getElem_replicate]
  rfl

end Call.Entry

section
variable {T : Type} [Kraken.Labels] {c : Call T}

theorem Call.env_mem : (c.E.env, 8) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.mc_mem : (c.E.mc, 16) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.op_mem : (c.E.op, 8) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.dc_mem : (c.E.dc, 72) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.bp_mem : (c.E.bp, 8 * c.bs.length) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.pr_mem : (c.E.pr, predBytes) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.pv_mem : (c.E.pv, 24) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.plo_mem : (c.E.plo, 8) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.sv_mem : (c.E.sv, 24) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.cv_mem : (c.E.cv, 24) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.empty_mem : (addrOf emptyTableLabel, 32) ∈ c.reads := by simp [Call.reads, workerReads]
theorem Call.group_mem : (addrOf emptyGroupLabel, 16) ∈ c.reads := by
  simp [Call.reads, workerReads, workerConsts, Args.argsConsts]

/-- A constant's bytes the worker reads. -/
theorem Call.const_mem {q : Label × List UInt8} (hq : q ∈ workerConsts) :
    (addrOf q.1, q.2.length) ∈ c.reads := by
  simp only [Call.reads, workerReads, List.mem_append]
  exact .inr (List.mem_map_of_mem hq)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
