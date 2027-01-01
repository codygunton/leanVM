module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Hints.DlogUnique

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

/-- **`TABLE`'s memory at the entry**: `TableMem` of its state then, `TABLE`'s bytes and the blocks
of the table built in it. The walks may write it. -/
def TabW [Kraken.Labels] (c : Call T) (q : BitVec 64) : Prop :=
  ∃ tb, Hints.DlogTableAt c.σ c.m0.dmem tb ∧ Hints.TableMem tb q

/-- **The worker's outer memory**: the frame's (the runtime's, the callees' stack), the segments'
own cells, which `walk::<Segment>` writes and the `retain` loops write through a born window, and
`TABLE`'s memory at the entry, which the walks may write. -/
def Out [Kraken.Labels] (c : Call T) (q : BitVec 64) : Prop := c.fr.Out q ∨ c.Cells q ∨ c.TabW q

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

/-- Two apart ranges that do not wrap share no byte. -/
theorem apart_not_both {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h1 : InRange a n p) (h2 : InRange b m p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at hap
  omega

/-- A byte of a cell is a byte of its page. -/
theorem cell_inPage {pg : Nat → BitVec 64} {n k : Nat} (hk : k < pageCells * n) {q : BitVec 64}
    (hq : InRange (cellAddr pg k) cellBytes q) : ∃ i < n, InRange (pg i) (cellBytes * pageCells) q := by
  have hj : k / pageCells < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
  refine ⟨k / pageCells, hj, ?_⟩
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  have hm := Nat.mod_lt k (show 0 < pageCells by decide)
  have hle := Nat.mul_le_mul_left cellBytes (show k % pageCells + 1 ≤ pageCells by omega)
  rw [Nat.mul_add, Nat.mul_one] at hle
  unfold cellAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

namespace Call.Entry

variable {T : Type} [Kraken.Labels] {c : Call T} (he : c.Entry)
include he

theorem ok : c.fr.Ok := he.rt

/-- **A region the worker reads is clean.** -/
theorem read_clean {r : Region} (hr : r ∈ c.reads) : c.fr.Clean r.1 r.2 :=
  Fr.clean_of_bytes (he.rNoWrap r hr) fun _ hi =>
    he.rOk _ (.inl ⟨r, hr, inRange_of_lt _ hi⟩)

omit he in
/-- A clean byte the worker does not write, none of `TABLE`'s memory, is not its outer memory. -/
theorem not_out {b : BitVec 64} {n : Nat} (hc : c.fr.Clean b n) {i : Nat} (hi : i < n)
    (hw : ¬c.W (b + BitVec.ofNat 64 i)) (ht : ¬c.TabW (b + BitVec.ofNat 64 i)) :
    ¬c.Out (b + BitVec.ofNat 64 i) := fun h =>
  h.elim (hc.2.2 i hi) fun h => h.elim (fun ⟨c', h1, h2, h⟩ => hw (.inr ⟨c', h1, h2, h⟩)) ht

/-- A byte of a range apart from the worker's stack is not on it. -/
theorem not_scratchRet_of_apart' {a q : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)) (c.S + workerFrame + 8))
    (hnw : NoWrap a n) (hq : InRange a n q) : ¬scratchRet c.m0 (c.S + workerFrame) q := by
  obtain ⟨r1, r2, r3, -⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  exact fun hs ↦ apart_not_both h hnw (by unfold NoWrap; rw [r3']; omega) hq hs

/-- **A byte of `TABLE`'s memory at the entry** is data memory then, not the runtime's, off the
worker's stack and not what it writes. -/
theorem tabW {q : BitVec 64} (hq : c.TabW q) :
    (c.m0.dmem.get? q).isSome ∧ ¬c.σ.own q ∧ ¬scratchRet c.m0 (c.S + workerFrame) q ∧ ¬c.W q := by
  obtain ⟨tb, h1, hq⟩ := hq
  obtain ⟨tb0, h0, hst, hbst, -, -, hTW⟩ := he.table
  rw [← Hints.dlog_unique h0 h1 fun _ _ ↦ rfl] at hq
  have nw : ¬c.W q := fun hw ↦ hTW q hq (.inl hw)
  rcases hq with hin | ⟨h, rfl, b, hb, hin⟩
  · obtain ⟨hm, hnw, hno, -, -⟩ := h0
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact ⟨hm i hi, hno _ ⟨_, List.mem_singleton_self _, hin⟩,
      not_scratchRet_of_apart' he hst hnw hin, nw⟩
  · obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h0
    obtain ⟨hlv, hm, hnw⟩ := hbl b hb
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact ⟨hm i hi, he.ok.2.2.1.1 b hlv i hi,
      not_scratchRet_of_apart' he (hbst h rfl b hb) hnw hin, nw⟩

/-- **What the worker reads is none of `TABLE`'s memory at the entry** (`readsTable`, `readsOk`,
`table`). -/
theorem read_notTab {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    ¬c.TabW q := by
  rintro ⟨tb, h1, hT⟩
  obtain ⟨tb0, h0, -, -, -, -, hTW⟩ := he.table
  rw [← Hints.dlog_unique h0 h1 fun _ _ ↦ rfl] at hT
  rcases hq with ⟨r, hr, hin⟩ | hK | ⟨c', -, -, k, hk, -, -, hin⟩
  · exact he.readsTable tb0 h0 q ⟨r, hr, hin⟩ hT
  · exact (he.readsOk q hK).2 tb0 h0 hT
  · exact hTW q hT (.inr (.inr (cell_inPage hk hin)))

/-- A byte of a runtime's GOT slot is none of `TABLE`'s memory at the entry. -/
theorem got_notTab {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬c.TabW (gotAddr l + BitVec.ofNat 64 i) := by
  rintro ⟨tb, h0, hT⟩
  rcases hT with hin | ⟨g, rfl, b, hb, hin⟩
  · exact h0.2.2.2.1 l hl i hi hin
  · obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h0
    exact he.ok.2.2.2.2.1.2.1 b (hbl b hb).1 l hl i hi hin

/-- A byte of the frame is none of `TABLE`'s memory at the entry. -/
theorem frame_notTab {i : Nat} (hi : i < workerFrame + 8) :
    ¬c.TabW (c.fr.base + BitVec.ofNat 64 i) :=
  fun h ↦ (he.tabW h).2.2.1 (he.ok.frame_scratch (inRange_of_lt _ hi))

/-- A byte the worker reads it does not write. -/
theorem read_notW {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) : ¬c.W q :=
  fun hw => (he.wOk q hw).1 hq

/-- A byte of the frame the worker does not write outside it. -/
theorem frame_notW {i : Nat} (hi : i < workerFrame + 8) : ¬c.W (c.fr.base + BitVec.ofNat 64 i) :=
  fun hw => (he.wOk _ hw).2.2 (he.ok.frame_scratch (inRange_of_lt _ hi))

/-- A byte of a runtime's GOT slot the worker does not write. -/
theorem got_notW {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬c.W (gotAddr l + BitVec.ofNat 64 i) := he.wGot l hl i hi

/-- A region the worker reads is not its outer memory. -/
theorem read_out {r : Region} (hr : r ∈ c.reads) {i : Nat} (hi : i < r.2) :
    ¬c.Out (r.1 + BitVec.ofNat 64 i) :=
  Call.Entry.not_out (he.read_clean hr) hi (he.read_notW (.inl ⟨r, hr, inRange_of_lt _ hi⟩))
    (he.read_notTab (.inl ⟨r, hr, inRange_of_lt _ hi⟩))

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

/-- RSP at the calls from the frame's base. -/
theorem base_al : c.fr.base.toNat % 16 = 8 := by
  have h := he.align
  obtain ⟨h1, -, -, h4⟩ := he.ok.rsp_toNat
  have h1 : c.S + 2096 ≤ (rspOf c.m0).toNat := h1
  have h4 : c.fr.base.toNat = (rspOf c.m0).toNat - 2096 := h4
  omega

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
