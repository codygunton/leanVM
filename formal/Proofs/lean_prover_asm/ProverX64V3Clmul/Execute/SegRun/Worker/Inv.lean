module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Call

/-!
# The segment worker (x86-64): between two segments

`Between c cc σ' bl d`: segments `lo` to `cc - 1` of the range ran (`SegDone`), each output that is
`Some` owning the blocks `bl c'` (`Heap`); the runtime at `σ'` with those blocks live
(`Fr.RtNow`); memory as at the entry but in what the runtime may hand out (`Heapish`), the stack
below the entry's RSP, and the done segments' writes (`SegW`: their slots and own cells).

- `Between.start`: at the entry, with no segment done;
- `Between.read`: a byte the worker reads (`WorkerR`) is as at the entry;
- `Between.post`: after the last segment, a return as `WorkerPost` says.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

variable {T : Type}

/-- Segment `c'`'s writes outside the frame and the heap: its slot and its own cells. -/
def SegW (c : Call T) (c' : Nat) (q : BitVec 64) : Prop :=
  InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnCells (seg0 c.s c.p c.bs c') c.pg c.n q

/-- The blocks of the outputs of segments `lo` to `cc - 1`. -/
def doneBlocks (bl : Nat → List Region) (lo cc : Nat) : List Region :=
  (List.range' lo (cc - lo)).flatMap bl

/-- **Between two segments**: segments `lo` to `cc - 1` done (`SegDone`), each `Some` output owning
`bl c'`; the runtime at `σ'` with their blocks live; memory as at the entry but in `Heapish`, the
stack below the entry's RSP and the done segments' writes. -/
structure Between [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (cc : Nat)
    (σ' : RtState) (bl : Nat → List Region) (d : MachineData) : Prop where
  rt : c.fr.RtNow σ' (doneBlocks bl c.lo cc) d
  kept : Kept c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem fun q =>
    c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q ∨ ∃ c', c.lo ≤ c' ∧ c' < cc ∧ SegW c c' q
  done : ∀ c', c.lo ≤ c' → c' < cc → SegDone c.plan c.s c.p c.bs c' c.E.base c.pg d.dmem
  heap : ∀ c', c.lo ≤ c' → c' < cc → ∀ g : SegOut, SlotAt d.dmem (SegRun.slot c.E.base c') (some g) →
    c.K.Heap d.dmem (SegRun.slot c.E.base c') (SegRun.slot c.E.base c' + 288#64) (SegRun.slot c.E.base c' + 560#64)
      g.1 g.2.1 g.2.2 (bl c')

end

public section

variable {T : Type}

theorem mem_doneBlocks {bl : Nat → List Region} {lo cc : Nat} {b : Region} :
    b ∈ doneBlocks bl lo cc ↔ ∃ c', lo ≤ c' ∧ c' < cc ∧ b ∈ bl c' := by
  simp only [doneBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨c', ⟨h1, h2⟩, h3⟩; exact ⟨c', h1, by omega, h3⟩
  · rintro ⟨c', h1, h2, h3⟩; exact ⟨c', ⟨h1, by omega⟩, h3⟩

theorem doneBlocks_self (bl : Nat → List Region) (lo : Nat) : doneBlocks bl lo lo = [] := by
  simp [doneBlocks]

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A segment's writes are the worker's. -/
theorem segW_workerW {c' : Nat} (h1 : c.lo ≤ c') (h2 : c' < c.hi) {q : BitVec 64}
    (h : SegW c c' q) : WorkerW c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n q := by
  rcases h with h | h
  · exact .inl ⟨c', h1, h2, h⟩
  · exact .inr ⟨c', h1, h2, h⟩

/-- **At the entry**, no segment done. -/
theorem Between.start (he : c.Entry) : Between c c.lo c.σ (fun _ ↦ []) c.m0 where
  rt := by rw [doneBlocks_self]; exact he.ok.rtNow
  kept := Kept.refl _
  frame := SameOutside.refl _ _
  done _ h1 h2 := absurd h2 (by omega)
  heap _ h1 h2 := absurd h2 (by omega)

/-- **A byte the worker reads is as at the entry.** -/
theorem Between.read (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hmap, hown, hscr⟩ := he.rOk q hq
  refine hb.frame q fun h => ?_
  rcases h with (h | h) | h | ⟨c', h1, h2, h⟩
  · exact hown h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  · refine hscr ?_
    unfold scratch at h
    unfold scratchRet InRange at *
    omega
  · exact (he.wOk q (segW_workerW h1 (by omega) h)).1 hq

end

end ProverX64V3Clmul.Execute.SegRun.Worker
