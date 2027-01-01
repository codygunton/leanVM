import ProverX64V3Clmul.Execute.JumpRowTarget
import ProverX64V3Clmul.Execute.WalkMem.SinceKit

/-!
# C6.16, the observation: the order inside KECCAK's handler

`KeccakBodyOrder`: from the handler's entry in either walk, its cells in range and their top limbs zero, every run comes to the call of `keccak_input`, then to the first round, then to the test of
the output's base; then to the first counted write (a placed write first to the call of `place_value`), and then to the place where the row is there. At each place the lanes' `Vec`, the row count,
and the words named are those of the model. Where the serial write ends in a conflict, nothing is said from the first counted write on (`C6.16:LateConflict`, open).

Each run through a place is composed of the handler's own pieces (`Via`, `walk_via`); the pieces stop at the places, or are cut at their calls.

The premises on the host are C6.11's (`Runtime.Witness.Joint.walkRows_joint`); no state at the handler is shown. The premise on the lanes is met at every entry with the kit of `execute_once` (`laneVec_of_pre`).
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End (ProgramRepr EntryTypes HeapBlock)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)

/-- An initialized 200-byte lane block, and the ordered lane vector up through
the new input block. This is observed before the first round, not at return. -/
def laneBlockAt (d : DataMem) (a : BitVec 64) (lanes : KeccakState) : Prop :=
  ∀ j (hj : j < 25), WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 lanes[j].toNat

def laneVecAt (d : DataMem) (a : BitVec 64) (ks : Array KeccakState) : Prop :=
  ∃ h : VecHdr, VecHdrAt d a h ks.size ∧
    ∀ j (hj : j < ks.size), laneBlockAt d (h.ptr + BitVec.ofNat 64 (200 * j)) ks[j]

/-- C6.16 instruction-body observations (`execute.rs` KECCAK, the placed
484 and 520 bodies). Full, short and two-cell modes take the unplaced route;
placed mode observes the prior low limbs at `place_value` and its returned words
before the first counted write. The lane vector is already extended at the
first round and at the output-address check. Where the model's serial write
ends in a conflict (`lateConflict`), nothing is said after the state before
the first counted write: that exit is `C6.16:LateConflict`, open.
The lanes' `Vec` holds the old lanes at the entry: for the serial walk this is a
premise, since a kit may say nothing of them; the kit of `execute_once` gives it
(`rowsHeld`, `laneVec_of_rowsHeld`).
**Not said: first arrival.** -/
def KeccakBodyCuts [Host] (step : MachineState → (MachineState → Prop) → Prop) (stop : MachineState → Prop) (seg : Bool) (k : Nat) (R vec : BitVec 64)
    (r : Run) (oldLanes : Array KeccakState) (word : Nat → E) (mc : Nat → Nat)
    (readCells : List Nat) (out bc j : Nat) (flags : KeccakFlags)
    (lateConflict : Option Nat) (st : MachineState) : Prop :=
  let rc := ProverAsm.Model.Trace.readCountsN readCells mc
  let reads := readCells.map fun i ↦ ((word i).c0, (word i).c1)
  let base := r.fp + out
  let writes := (List.range flags.written).map (base + ·)
  let prior := writes.map fun i ↦ ((word i).c0, (word i).c1)
  let rowOffset := if seg then 1424 else 1648
  let rows := R + BitVec.ofNat 64 rowOffset
  let rowLen := rows + 24#64
  readCells.length = 17 →
  (∀ a ∈ readCells, a < maxCells ∧ (word a).c2 = 0) →
  WordAt st.data.dmem rowLen 8 j → laneVecAt st.data.dmem vec oldLanes →
  ∀ lanes, keccakInputOf flags reads = some lanes →
  let newLanes := oldLanes.push lanes
  let output := keccakF1600 lanes
  let placed := match flags.place with
    | some o => (placeFillsOf prior (2 * o.val)).toArray
    | none => Array.replicate 4 0
  let counts := Array.ofFn (n := 30) fun i ↦
    (ProverAsm.Model.Trace.readCountsN (readCells ++ writes) mc).getD i.val 0
  let row : ProverAsm.Model.Witness.Tables.Krow :=
    ⟨r.pc, r.fp, counts, bc, (keccakFill flags reads).lane, placed⟩
  let finish := fun frm ↦ lateConflict = none →
    Eventually step (fun done ↦ stop done ∨
      (walkCut seg k (if seg then 1380 else 969) 25 done ∧
       ∃ h, WalkMem.RowsAt done.data.dmem rows h (j + 1) ∧
         ProverAsm.Contract.Layout.KrowAt done.data.dmem (WalkMem.rowAddr h 176 j) row)) frm
  Eventually step (fun read ↦ stop read ∨
    (walkCut seg k (if seg then 910 else 695) 13 read ∧
      SegWalk.FlagsArg (reg read.data .rsi) flags ∧
      SegWalk.LimbsAt read.data.dmem (R + BitVec.ofNat 64 (if seg then 192 else 144)) reads ∧
      (∀ i < 17, WordAt read.data.dmem
        (R + BitVec.ofNat 64 ((if seg then 2112 else 2208) + 4 * i)) 4 (rc.getD i 0)) ∧
      Eventually step (fun pushed ↦ stop pushed ∨
        (walkCut seg k (if seg then 915 else 700) 0 pushed ∧
         laneVecAt pushed.data.dmem vec newLanes ∧ WordAt pushed.data.dmem rowLen 8 j ∧
         Eventually step (fun permuted ↦
           (walkCut seg k (if base < maxCells then 1096 else 1094)
             0 permuted ∧ seg = true ∨
            walkCut seg k (if base < maxCells then 860 else 858)
             0 permuted ∧ seg = false) ∧
           laneBlockAt permuted.data.dmem (R + BitVec.ofNat 64 (if seg then 848 else 752)) output ∧
           laneVecAt permuted.data.dmem vec newLanes ∧ WordAt permuted.data.dmem rowLen 8 j ∧
           (base < maxCells → (∀ a ∈ writes, a < maxCells) →
             match flags.place with
             | none =>
              Eventually step (fun put ↦ stop put ∨
                (walkCut seg k (if seg then 1193 else 879) 0 put ∧
                 rspOf put.data = R ∧ (reg put.data .rbp).toNat = 0 ∧
                 (reg put.data .rcx).toNat = base ∧
                 (∀ i < flags.written,
                   let w := cellsOfState output flags.outOdd ⟨i % 13, Nat.mod_lt _ (by decide)⟩
                   WordAt put.data.dmem (reg put.data .r13 - 8#64 + BitVec.ofNat 64 (16 * i))
                     8 w.c0.lane.toNat ∧
                   WordAt put.data.dmem (reg put.data .r13 + BitVec.ofNat 64 (16 * i))
                     8 w.c1.lane.toNat) ∧
                 laneVecAt put.data.dmem vec newLanes ∧ WordAt put.data.dmem rowLen 8 j ∧
                 finish put)) permuted
             | some o =>
               Eventually step (fun peek ↦ stop peek ∨
                 (walkCut seg k (if seg then 1331 else 932) (if seg then 5 else 4) peek ∧
                  SegWalk.LimbsAt peek.data.dmem (reg peek.data .rsi) prior ∧
                  laneVecAt peek.data.dmem vec newLanes ∧ WordAt peek.data.dmem rowLen 8 j ∧
                  Eventually step (fun put ↦ stop put ∨
                    (walkCut seg k (if seg then 1334 else 935) 0 put ∧
                     SegWalk.LimbsAt put.data.dmem (reg put.data (if seg then .rax else .rbx))
                       (placeValue prior output o) ∧ WordAt put.data.dmem rowLen 8 j ∧
                     finish put)) peek)) permuted)) pushed)) read)) st

/-- The 17 cells that a KECCAK at `fp` reads. -/
def keccakCells (fp : Nat) (m : Vector Nat 4) (tail b8 cap out : Nat) (v : Vector Nat 2) : List Nat := (List.range 17).map fun i ↦
  let (o, s) := cellParts (keccakOffsets m tail b8 cap out v) i
  fp + o + s

/-! ## The segment walk: the model's reads and writes -/

open SegWalk.Keccak (cellsE) in
theorem cellsE_ok {fp : Nat} {offs : List Nat} (h : ∀ i < 17, fp + (cellParts offs i).1 + (cellParts offs i).2 < maxCells) :
    cellsE fp offs = .ok ((List.range 17).map fun i ↦ fp + (cellParts offs i).1 + (cellParts offs i).2) := by
  have one : ∀ i < 17, (do cellAt (← cellAt fp (cellParts offs i).1) (cellParts offs i).2) = (Except.ok (fp + (cellParts offs i).1 + (cellParts offs i).2) : Except Fault Nat) := fun i hi ↦ by
    rw [cellAt_cellAt, SegWalk.Keccak.Base.cellAt_ok (by have := h i hi; omega), Nat.add_assoc]
  have all : ∀ l : List Nat, (∀ i ∈ l, i < 17) → (l.mapM fun i ↦ (do cellAt (← cellAt fp (cellParts offs i).1) (cellParts offs i).2 : Except Fault Nat)) =
      .ok (l.map fun i ↦ fp + (cellParts offs i).1 + (cellParts offs i).2) := by
    intro l
    induction l with
    | nil => exact fun _ ↦ rfl
    | cons a l ih =>
      intro hl
      rw [List.mapM_cons, one a (hl a List.mem_cons_self), ih fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)]
      rfl
  exact all _ fun i hi ↦ List.mem_range.1 hi

open SegWalk.Keccak.Reads (st rd pre) in
/-- The reads leave every slot's word, and give the low limbs of the words. -/
theorem reads_words (cells : List Nat) (s : SegMem GPow) : ∀ i, (∀ a, ((st cells s i).slot a).1.word = (s.slot a).1.word) ∧ rd cells s i = (s.slot (cells.getD i 0)).1.word
  | 0 => ⟨fun _ ↦ rfl, (seg_read _ _).1⟩
  | i + 1 => by
    have h := (reads_words cells s i).1
    have h1 : ∀ a, ((st cells s (i + 1)).slot a).1.word = (s.slot a).1.word := fun a ↦ by
      rw [SegWalk.Keccak.Reads.st_succ, (seg_read _ _).2, h]
    exact ⟨h1, by rw [rd, (seg_read _ _).1, h1]⟩

open SegWalk.Keccak.Reads (st rd pre) in
theorem reads_limbs (cells : List Nat) (s : SegMem GPow) (h : ∀ a ∈ cells, (s.slot a).1.word.c2 = 0) :
    keccakReadsS cells s = .ok (cells.map fun a ↦ ((s.slot a).1.word.c0, (s.slot a).1.word.c1), st cells s cells.length) := by
  rw [SegWalk.Keccak.Reads.reads_ok cells s fun j hj ↦ by
    rw [(reads_words cells s j).2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact h _ (List.getElem_mem hj)]
  congr 2
  refine List.ext_getElem (by simp [pre]) fun j h1 h2 ↦ ?_
  have hj : j < cells.length := by simpa using h2
  simp only [pre, List.getElem_map, List.getElem_range, (reads_words cells s j).2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

open SegWalk.Arith.Back in
/-- Looking at a cell gives its slot, and leaves every slot's word. -/
theorem seg_observe (s : SegMem GPow) (c : Nat) : (s.observe c).1 = (s.slot c).1 ∧ ∀ b, ((s.observe c).2.slot b).1.word = (s.slot b).1.word := by
  refine ⟨by rw [observe_eq]; unfold obsOf; split <;> (try split) <;> rfl, fun b ↦ ?_⟩
  cases h : s.own c
  · rw [observe_over h]
    dsimp only
    split <;> (try split) <;> simp only [abandon_slot, event_slot, over_slot h]
  · rw [observe_own h]
    dsimp only
    split <;> simp only [abandon_slot]

open SegWalk.Keccak.Placed (getRun priorOf) in
/-- The words that a placed write reads first are the slots'. -/
theorem prior_words : ∀ (l : List Nat) (s : SegMem GPow), priorOf (getRun l s).1 = l.map fun a ↦ ((s.slot a).1.word.c0, (s.slot a).1.word.c1)
  | [], _ => rfl
  | a :: l, s => by
    have hw := (seg_observe s a).2
    show ((s.observe a).1.word.c0, (s.observe a).1.word.c1) :: priorOf (getRun l (s.observe a).2).1 = _
    rw [prior_words l, (seg_observe s a).1]
    simp only [hw, List.map_cons]

/-! ## The segment walk: the lanes and the row -/

/-- The steps' lanes, in the form of the text. -/
theorem laneVec_of {d : DataMem} {la : BitVec 64} {ks : Array KeccakState} {bl : List Region} (h : SegWalk.Kit.LanesAt d la ks bl) : laneVecAt d la ks := by
  obtain ⟨hv, hh, -, hw, -⟩ := h
  refine ⟨hv, hh, fun j hj i hi ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hw j hj i hi

section
open SegWalk SegWalk.Keccak

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

omit [Host] in
/-- The lanes pushed, and the rows as at the entry. -/
theorem seg_kept (hL : Kit.LanesAt c.m0.dmem la ks (hk.block WalkMem.lanesBytes)) (hh : VecHdrAt c.m0.dmem la hk ks.size) {lanes : KeccakState} {d : DataMem} {hk' : VecHdr}
    (hS : Loop.LanesStep c.m0.dmem d la hk hk' ks (ks.push lanes)) {σ : RtState} {g : Segment} (hR : RowsAt σ d c.R g c.rs) :
    laneVecAt d la (ks.push lanes) ∧ WordAt d (c.R + BitVec.ofNat 64 1424 + 24#64) 8 (c.rs 5).count :=
  ⟨laneVec_of (Kit.lanesAt_step hL hh hS), (hR.tables 5 (by decide)).count⟩

theorem seg_mid (hL : Kit.LanesAt c.m0.dmem la ks (hk.block WalkMem.lanesBytes)) (hh : VecHdrAt c.m0.dmem la hk ks.size) {lanes : KeccakState} {s : SegMem GPow} {m : MachineData}
    (M : MidL c la hk ks lanes s m) : laneVecAt m.dmem la (ks.push lanes) ∧ WordAt m.dmem (c.R + BitVec.ofNat 64 1424 + 24#64) 8 (c.rs 5).count := by
  obtain ⟨_, _, _, _, -, hR, -, -, -, -, hS, -⟩ := M.step
  exact seg_kept hL hh hS hR

/-- **The row, where it is pushed**: from the row's entry to 8256. -/
theorem seg_row (hK : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState}
    {v : RowV} {s : SegMem GPow} {st : MachineState} (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hpc : st.pc = Host.addrOf (k + 8143))
    (hR : RowPre c la hk ks lanes v s st.data) (hrm : Room ρ s 1 1) :
    Eventually ρ.tr (fun done ↦ ρ.Stp done ∨ (walkCut true k 1380 25 done ∧
      ∃ h, WalkMem.RowsAt done.data.dmem (c.R + BitVec.ofNat 64 1424) h ((c.rs 5).count + 1) ∧
        ProverAsm.Contract.Layout.KrowAt done.data.dmem (WalkMem.rowAddr h 176 (c.rs 5).count)
          ⟨c.pc, c.fp, Array.ofFn (n := 30) fun i ↦ v.cs.getD i.val 0, c.cnt, v.fill, v.pl.toArray⟩)) st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  refine (Row.row_cut hK Cl P sd hR hrm).monoR fun st' h ↦ h.imp_right fun ⟨hpc', σ', rs', hra, hnew⟩ ↦ ?_
  have hcount : (rs' 5).count = (c.rs 5).count + 1 := by rw [hnew.count 5 (by decide)]; rfl
  have hT := rowsAt_of_table (hra.tables 5 (by decide)).toRowTableAt
  rw [hcount] at hT
  refine ⟨seg_cut (i := 8231) (by decide +kernel) (by decide +kernel) hpc', _, hT, ?_⟩
  have ha : WalkMem.rowAddr ⟨(rs' 5).outer, (rs' 5).chunks.map Prod.fst⟩ 176 (c.rs 5).count = rowAt (rs' 5) 5 (c.rs 5).count := by
    unfold WalkMem.rowAddr rowAt
    congr 2
    rcases h : (rs' 5).chunks[(c.rs 5).count / chunkRows]? with _ | y <;>
      simp [List.getD_eq_getElem?_getD, h, show WalkMem.chunkRows = chunkRows from rfl]
  rw [ha]
  have f : ∀ q ∈ kFields c.pc c.fp c.cnt v, WordAt st'.data.dmem (rowAt (rs' 5) 5 (c.rs 5).count + BitVec.ofNat 64 q.1) q.2.1 q.2.2 := fun q hq ↦ (hnew.new q hq).2
  refine ⟨by simp, fun j hj ↦ ?_, by simp, fun j hj ↦ ?_, f (152, 8, _) (by simp [kFields]), f (160, 4, _) (by simp [kFields]), f (164, 4, _) (by simp [kFields]), f (168, 4, _) (by simp [kFields])⟩
  · have h := f (8 * j, 8, (v.pl[j]!).toNat) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
    simpa [getElem!_pos v.pl j hj, hj] using h
  · have h := f (32 + 4 * j, 4, v.cs.getD j 0) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
    have e : (Array.ofFn (n := 30) fun i ↦ v.cs.getD i.val 0).getD j 0 = v.cs.getD j 0 := by simp [Array.getD, hj]
    rw [e]
    exact h

/-- **The segment walk's handler**, over the context that its pieces take. -/
theorem seg_body (hK : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) (hlanes : AnyStop ρ ∨ ks.size ≤ maxSteps) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hrm : Room ρ c.s 6 64) (hL : Kit.LanesAt c.m0.dmem la ks (hk.block WalkMem.lanesBytes))
    {r : Run} (hfp : r.fp = c.fp) (hpc : r.pc = c.pc) (j : Nat) :
    KeccakBodyCuts ρ.tr ρ.Stp true k c.R la r ks (fun a ↦ (c.s.slot a).1.word) (segCnt c.s) (keccakCells r.fp mo tail b8 cap out x) out c.cnt j flags none
      ⟨c.m0, Host.addrOf (k + Keccak.entry)⟩ := by
  unfold KeccakBodyCuts
  intro rc reads base writes prior rowOffset rows rowLen hl17 hcells hj _ lanes hin newLanes output placed counts row finish
  have hh := P.lanes.hdr
  set cells := keccakCells r.fp mo tail b8 cap out x with hcellsD
  have hj' : j = (c.rs 5).count := WalkMem.wordAt_unique (d := c.m0.dmem) hj (P.toOpPre.rows.tables 5 (by decide)).count
  have hce : cellsE c.fp (keccakOffsets mo tail b8 cap out x) = .ok cells := by
    rw [hcellsD, hfp]
    exact cellsE_ok fun i hi ↦ by
      have h := (hcells _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)).1
      rw [hfp] at h
      exact h
  have hrd := reads_limbs cells c.s fun a ha ↦ (hcells a ha).2
  set s1 := Reads.st cells c.s cells.length with hs1
  have hw1 : ∀ a, (s1.slot a).1.word = (c.s.slot a).1.word := by
    rw [hs1]
    exact (reads_words cells c.s cells.length).1
  have hrs : Room ρ s1 6 47 := hrm.uses (n := 6) (k := 0) (r := 47) (j := 17) (reads_uses hce hrd)
  have hrm1 : Room ρ s1 4 14 := hrs.mono (by decide) (by decide)
  -- To the reads' end.
  have E0 : Eventually ρ.tr (fun st ↦ ρ.Stp st ∨ (st.pc = Host.addrOf (k + 5683) ∧ ReadsDone c la hk out reads rc s1 st.data)) ⟨c.m0, Host.addrOf (k + Keccak.entry)⟩ := by
    refine (Cells.cells_spec hK Cl.errNew mo tail b8 cap out x flags P).bindR fun st1 h1 ↦ ?_
    rcases h1 with ⟨hpc1, cells', hce', hC⟩ | ⟨f, hce', -⟩ | hs
    rotate_left
    · rw [hce] at hce'; cases hce'
    · exact .done _ (.inl hs)
    obtain rfl : cells = cells' := Except.ok.inj (hce.symm.trans hce')
    obtain ⟨d1, a1⟩ := st1
    obtain rfl : a1 = _ := hpc1
    refine (Reads.reads_spec hK Cl.over Cl.pend Cl.errNew mo tail b8 cap out x flags cells d1 P sd hce hC (hrm.mono (by decide) (by decide))).monoR fun st2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, reads', s', hrd', hR⟩ | ⟨f, hrd', -⟩ | hs
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hrd.symm.trans hrd'))
      exact .inr ⟨hpc2, hR⟩
    · rw [hrd] at hrd'; cases hrd'
    · exact .inl hs
  refine E0.bindR fun st1 h1 ↦ ?_
  rcases h1 with hs | ⟨hpc1, hR⟩
  · exact .done _ (.inl hs)
  obtain ⟨d1, a1⟩ := st1
  obtain rfl : a1 = _ := hpc1
  -- Over the call of `keccak_input`.
  refine (Input.input_via hK Cl.keccakInput hlanes Cl.keccakFault Cl.lanesGrowOne P hR (hrs.mono (by decide) (by decide))).monoR fun read h ↦ h.imp_right fun ⟨⟨hpcI, hdI, hflI⟩, hGo⟩ ↦ ?_
  refine ⟨seg_cut (i := 5683) (by decide +kernel) (by decide +kernel) hpcI, hflI, by rw [hdI]; exact hR.limbs, fun i hi ↦ by rw [hdI]; exact hR.cnts i (by omega), hGo.bindR fun st2 h2 ↦ ?_⟩
  rcases h2 with ⟨hpc2, lanes', hin', hRo⟩ | ⟨hin', -⟩ | hs
  rotate_left
  · rw [show keccakInputOf flags reads = some lanes from hin] at hin'; cases hin'
  · exact .done _ (.inl hs)
  obtain rfl : lanes = lanes' := Option.some.inj ((show keccakInputOf flags reads = some lanes from hin).symm.trans hin')
  obtain ⟨d2, a2⟩ := st2
  obtain rfl : a2 = _ := hpc2
  -- The first round.
  refine (Rounds.prologue hK P hRo).monoR fun pushed ⟨hpcH, Hd⟩ ↦ .inr ?_
  have kept := fun {s : SegMem GPow} {m : MachineData} (M : MidL c la hk ks lanes s m) ↦ seg_mid hL hh M
  rw [← hj'] at kept
  refine ⟨seg_cut (i := 5836) (by decide +kernel) (by decide +kernel) hpcH, (kept Hd.toMidL).1, (kept Hd.toMidL).2, (Rounds.loop hK P 11 0 rfl pushed hpcH Hd).bindR fun st3 ⟨hpc3, hR3⟩ ↦ ?_⟩
  obtain ⟨d3, a3⟩ := st3
  obtain rfl : a3 = _ := hpc3
  -- The test of the base.
  refine (Base.base_cut hK P hR3 (hrs.mono (by decide) (by decide))).monoR fun permuted ⟨hpcB, hRB, hB⟩ ↦ ?_
  have hbase : base = c.fp + out := by rw [← hfp]
  rw [← hbase] at hpcB hB
  refine ⟨.inl ⟨?_, rfl⟩, fun i hi ↦ ?_, (kept hRB.toMidL).1, (kept hRB.toMidL).2, fun hlt hwr ↦ ?_⟩
  · by_cases h : base < maxCells
    · rw [ite_eq_left h] at hpcB ⊢
      exact seg_cut (i := 6768) (by decide +kernel) (by decide +kernel) hpcB
    · rw [ite_eq_right h] at hpcB ⊢
      exact seg_cut (i := 6756) (by decide +kernel) (by decide +kernel) hpcB
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hRB.lanesW i hi
  have B := hB hlt
  rw [ite_eq_left hlt] at hpcB
  obtain ⟨d4, a4⟩ := permuted
  obtain rfl : a4 = _ := hpcB
  -- From the row's entry, the row.
  have toRow : ∀ (pl : Vector UInt64 4) (s' : SegMem GPow) (st : MachineState), keccakWriteE base flags output s1 = .ok (pl, s') → pl.toArray = placed → st.pc = Host.addrOf (k + 8143) →
      RowPre c la hk ks lanes ⟨rc ++ ProverAsm.Model.Trace.readCountsN (outsOf base flags) (segCnt s1), (keccakFill flags reads).lane, pl⟩ s' st.data →
      Eventually ρ.tr (fun done ↦ ρ.Stp done ∨ (walkCut true k 1380 25 done ∧ ∃ h, WalkMem.RowsAt done.data.dmem rows h (j + 1) ∧
        ProverAsm.Contract.Layout.KrowAt done.data.dmem (WalkMem.rowAddr h 176 j) row)) st := fun pl s' st hw hpl hpcR hRow ↦ by
    have hwS : keccakWriteS base flags output s1 = .ok ((), s') := by
      rw [← keccakWriteE_fst, MachineM.map_apply, hw]
      rfl
    have h := seg_row hK Cl P sd hpcR hRow ((hrs.uses (n := 3) (k := 3) (r := 34) (j := 13) (write_uses hlt hwS)).mono (by decide) (by decide))
    have hc : ProverAsm.Model.Trace.readCountsN (cells ++ writes) (segCnt c.s) = rc ++ ProverAsm.Model.Trace.readCountsN (outsOf base flags) (segCnt s1) := by
      rw [readCountsN_append, ← reads_cnts cells c.s hrd]
      rfl
    have hrow : row = ⟨c.pc, c.fp, Array.ofFn (n := 30) fun i ↦ (rc ++ ProverAsm.Model.Trace.readCountsN (outsOf base flags) (segCnt s1)).getD i.val 0, c.cnt,
        (keccakFill flags reads).lane, pl.toArray⟩ := by
      rw [← hc, ← hpc, ← hfp, hpl]
    rw [hrow, hj']
    exact h
  cases hplace : flags.place with
  | none =>
    have hOF := Unplaced.ofFrame_of P
    have hwle : base + flags.written ≤ maxCells := by
      have h0 := (Unplaced.written_le hplace).1
      have h := hwr (base + (flags.written - 1)) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)
      omega
    refine (Unplaced.entry_head hK hOF mo tail b8 cap out x flags lanes _ s1 base d4 hplace P B (hrm1.mono (by decide) le_rfl)).monoR fun put h ↦ ?_
    rcases h with hH | hs
    swap
    · exact .inl hs
    have h13 : ∀ i < 13, Unplaced.outW output flags.outOdd i = cellsOfState output flags.outOdd ⟨i % 13, Nat.mod_lt _ (by decide)⟩ := fun _ _ ↦ rfl
    have n64 : ∀ n < 2 ^ 32, (BitVec.ofNat 64 n).toNat = n := fun n hn ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .inr ⟨seg_cut (i := 7336) (by decide +kernel) (by decide +kernel) hH.pc, hH.mid.rsp, by rw [hH.rbp]; rfl,
      by rw [hH.rcx]; exact n64 _ (lt_trans hlt (by decide)), fun i hi ↦ ?_, (kept hH.mid).1, (kept hH.mid).2, fun _ ↦ ?_⟩
    · have hi13 : i < 13 := lt_of_lt_of_le hi (Unplaced.written_le hplace).2
      have hc := hH.cellsW i hi13
      have e13 : reg put.data .r13 = c.R + BitVec.ofNat 64 552 := hH.r13
      refine ⟨?_, ?_⟩
      · rw [e13, show c.R + BitVec.ofNat 64 552 - 8#64 + BitVec.ofNat 64 (16 * i) = c.R + BitVec.ofNat 64 (544 + 16 * i) by
          rw [BitVec.ofNat_add 544, show (BitVec.ofNat 64 552) = BitVec.ofNat 64 544 + 8#64 from rfl]; ring]
        exact hc.1
      · rw [e13, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hc.2
    · refine (Unplaced.unplaced_loop (Unplaced.iter_ok hK Cl hOF) hplace P sd B.fit B.nbump (hrm1.mono (by decide) le_rfl) hH).bindR fun st5 h5 ↦ ?_
      have hrun := Unplaced.unplaced_run output hplace hlt.le s1
      rw [ite_eq_left hwle] at hrun
      rcases h5 with ⟨hpc5, pl, s', hw, hRow⟩ | ⟨f, hw, -⟩ | hs
      · refine toRow pl s' st5 hw ?_ hpc5 hRow
        rw [Unplaced.writeE_none hplace hrun] at hw
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj hw)
        simp only [placed, hplace]
        rfl
      · rw [hrun] at hw; cases hw
      · exact .done _ (.inl hs)
  | some cc =>
    have hwn : flags.written = placedCells cc := Placed.written_some hplace
    have hle : base + placedCells cc ≤ maxCells := by
      have h0 := (Placed.placedCells_le cc).1
      have h := hwr (base + (placedCells cc - 1)) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)
      omega
    have hprior : Placed.priorOf (Placed.getRun (Placed.outs cc base) s1).1 = prior := by
      rw [prior_words]
      simp only [hw1, prior, writes, hwn]
    have hfills : (Placed.placedFills cc base s1).toArray = placed := by
      simp only [Placed.placedFills, hprior, placed, hplace]
    refine (Placed.placed_cells hK Cl P hplace B hle (hrm1.mono (by decide) (by decide))).bindR fun st5 h5 ↦ ?_
    rcases h5 with ⟨hpc5, AC⟩ | hs
    swap
    · exact .done _ (.inl hs)
    obtain ⟨d5, a5⟩ := st5
    obtain rfl : a5 = _ := hpc5
    refine (Placed.Prior.prior_via hK Cl.over Cl.event Cl.placeValue P sd AC (hrm1.mono le_rfl (by decide))).monoR fun peek h ↦ h.imp_right fun ⟨⟨hpcP, ⟨_, hS⟩, ⟨_, _, hRw⟩, hLi⟩, hGo⟩ ↦ ?_
    have kP := seg_kept hL hh hS hRw
    rw [← hj'] at kP
    refine ⟨seg_cut (i := 7923) (by decide +kernel) (by decide +kernel) hpcP, hprior ▸ hLi, kP.1, kP.2, hGo.bindR fun st6 h6 ↦ ?_⟩
    rcases h6 with ⟨hpc6, hAP⟩ | hs
    swap
    · exact .done _ (.inl hs)
    obtain ⟨d6, a6⟩ := st6
    obtain rfl : a6 = _ := hpc6
    have hr : Room ρ (Placed.getRun (Placed.outs cc base) s1).2 1 4 :=
      (hrm1.uses (n := 1) (k := 3) (r := 14) (j := 0) ((getRun_uses _ _).mono (by have := (Placed.placedCells_le cc).2; rw [List.length_map, List.length_range]; omega) le_rfl)).mono
        le_rfl (by decide)
    refine (Placed.Put.put_start hK P hAP hr).monoR fun put h ↦ ?_
    rcases h with hH | hs
    swap
    · exact .inl hs
    have hH' := hH
    obtain ⟨hpcQ, σ, h1, tb1, hk', cp, pp, hv, W⟩ := hH'
    have kQ := seg_kept hL hh W.pat.lanes W.pat.rows
    rw [← hj'] at kQ
    refine .inr ⟨seg_cut (i := 7965) (by decide +kernel) (by decide +kernel) hpcQ, ?_, kQ.2, fun _ ↦ ?_⟩
    · have e : reg put.data .rax = hv.ptr := W.rax.trans (by simp)
      show LimbsAt put.data.dmem (reg put.data .rax) _
      rw [e, ← hprior]
      exact W.words
    · refine (Placed.placed_tail hK Cl P sd hplace hlt hle hR.cntsLen B.fit B.nbump hrm1 hH).bindR fun st7 h7 ↦ ?_
      rcases h7 with ⟨hpc7, s', hw, hRow⟩ | hs
      · exact toRow _ s' st7 hw hfills hpc7 hRow
      · exact .done _ (.inl hs)

end

theorem segment_keccak [Host] {Q : RunCfg} {T : Nat} (hE : Q.Ok) (hF : Q.Full) (C : SegWalk.HandlerCallees Q Q.rt (T - (SegWalk.Loop.walkFrame + 8)))
    (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop) (k : Nat) (w : SegWalk.Loop.Ctx) (x : SegWalk.Loop.LS) m tail b8 cap out v flags j (st : MachineState)
    (hp : Placed SegmentsSegment.code k) (hIs : w.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit Q.rt T) (P : SegWalk.Loop.OpPre w x (.keccak m tail b8 cap out v flags) st.data)
    (M : SegWalk.Loop.OpModel x) (hI : SegWalk.Loop.LoopIn Q w x st.data) (hroom : SegWalk.Room Q x.mem 6 64) (hks : x.ks.size ≤ maxSteps)
    (hpc : st.pc = Host.addrOf (k + SegWalk.Loop.opEntry 5)) :
    KeccakBodyCuts Q.tr Q.Stp true k w.R w.la x.r x.ks (fun i ↦ (x.mem.slot i).1.word) (segCnt x.mem) (keccakCells x.r.fp m tail b8 cap out v) out
      (x.r.bytecodeCount x.r.pc - 1) j flags none st := by
  obtain ⟨-, hLK, hrt, hS⟩ := hIs
  have hC : SegWalk.Keccak.SegKeccakCallees Q w.rt w.hS := by
    rw [hrt, show w.hS = T - (SegWalk.Loop.walkFrame + 8) from hS ▸ rfl]
    exact ⟨C.errNew, C.over, C.spread, C.pend, C.fixup, C.event, C.lanes, C.budget, C.keccakInput, C.keccakFault, C.placeValue, C.shuntNext, C.krowPushMut⟩
  obtain ⟨hk, hhdr, hlb, Pk, sd, hK⟩ := SegWalk.Keccak.handler_pre hE hF hp P M hI hroom
  have hL := P.on.held.lanes
  rw [hLK, hlb] at hL
  have hst : (⟨st.data, Host.addrOf (k + 4689)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 4689) = st.pc from hpc.symm]
  have R := seg_body hK hC (.inr hks) Pk sd hroom hL (r := x.r) rfl rfl j
  rw [← hst]
  exact R

/-! ## The serial walk -/

section
open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.E5 ProverX64V3Clmul.Execute.WalkMem.E5.Pre
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (emit_keccak)
open ProverX64V3Clmul.Execute.WalkMem.E5.Place (emit_keccak_placed)
open ProverAsm.Model.Trace (readCountsN countsOf rowCounts esCnt esBc)

/-- The handler's cells are the text's. -/
theorem kcells_eq (fp : Nat) (m : Vector Nat 4) (tail b8 cap out : Nat) (v : Vector Nat 2) : kcells (keccakOffsets m tail b8 cap out v) fp = keccakCells fp m tail b8 cap out v := by
  refine List.map_congr_left fun i _ ↦ ?_
  rw [cellParts_eq]
  rfl

/-- **The lanes' `Vec` from the bytes that `Held` gives.** -/
theorem laneVec_of_hold {d : DataMem} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState} (hV : VecHdrAt d la hk ks.size) (hL : LanesHold d hk.ptr ks) : laneVecAt d la ks := by
  refine ⟨hk, hV, fun j hj i hi ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hL j hj i hi

/-- **The kit of `execute_once` gives the lanes**: its `Held` (`rowsHeld`) says what the text asks for at the entry. -/
theorem laneVec_of_rowsHeld {d : DataMem} {rw la : BitVec 64} {es : List Emit} {ks : Array KeccakState} {bl : List Region} (h : rowsHeld.Held d rw la es ks bl) : laneVecAt d la ks := by
  obtain ⟨_, hk, -, -, hV, hL⟩ := h
  exact laneVec_of_hold hV hL

variable [Host] {k L : Nat} {w : WalkMem.Ctx} {x : WalkMem.LS}

/-- **The premise on the lanes is met** at a handler's entry with the kit of `execute_once` (`rowsHeld`). -/
theorem laneVec_of_pre {op : ProverAsm.Model.Execute.Op} {d : MachineData} (hK : w.K.Held = rowsHeld.Held) (P : WalkMem.OpPre w x L op d) : laneVecAt d.dmem w.la x.ks :=
  laneVec_of_rowsHeld (hK ▸ P.on.held.held)

/-- With no step added, the lanes are there and the `Krow` table has its first rows. -/
theorem ser_seen {n0 : Nat → Nat} {s : WalkMem.LS} {m : MachineData} (h : On (w.since x.es n0) s L m) (hes : s.es = x.es) :
    laneVecAt m.dmem w.la s.ks ∧ WordAt m.dmem (w.R + BitVec.ofNat 64 1648 + 24#64) 8 (n0 5) := by
  obtain ⟨hk, t, rh, hV, hL, he, hR, -⟩ := h.seen
  obtain rfl : t = [] := by simpa using he.symm.trans (hes.trans (List.append_nil _).symm)
  exact ⟨laneVec_of_hold hV hL, hR.2.1⟩

/-- **With one `KECCAK` step added, its row is there**, after the first rows. -/
theorem ser_row {n0 : Nat → Nat} {s : WalkMem.LS} {m : MachineData} {e : Emit} (h : On (w.since x.es n0) s L m) (hes : s.es = x.es ++ [e]) (ht : tableOf e.ins = 5) :
    ∃ hh, WalkMem.RowsAt m.dmem (w.R + BitVec.ofNat 64 1648) hh (n0 5 + 1) ∧
      ProverAsm.Contract.Layout.KrowAt m.dmem (WalkMem.rowAddr hh 176 (n0 5)) (krowOf e (rowCounts e (esCnt x.es)) (esBc x.es e.pc.toNat)) := by
  obtain ⟨hk, t, rh, -, -, he, hR, hF⟩ := h.seen
  obtain rfl : t = [e] := List.append_cancel_left (he.symm.trans hes)
  have hs : WalkMem.stepRows 5 x.es [e] = [rowFields e (rowCounts e (esCnt x.es)) (esBc x.es e.pc.toNat)] := by simp [WalkMem.stepRows, ht]
  rw [hs] at hR hF
  exact ⟨_, hR, krowAt_of (fun f hf ↦ hF 0 _ rfl f hf) ht (ProverAsm.Model.Trace.rowCounts_length _ _)⟩

omit [Host] in
/-- A `KECCAK` row has 30 counts. -/
theorem counts_of_table {i : LeanVM.Semantics.LeanIsaInstruction} (h : tableOf i = 5) : countsOf i = 30 := by
  cases i <;> simp [tableOf] at h
  rfl

omit [Host] in
theorem counts_split (y : Mem GPow) (l l' : List Nat) : readCountsN (l ++ l') y.cnt = (readsAll y l).1.map (·.2) ++ readCountsN l' (readsAll y l).2.cnt := by
  rw [WalkMem.E5.readCountsN_append, (readsAll_counts y l).1, (readsAll_counts y l).2]

/-- **The step's row is the text's.** -/
theorem keccak_row_eq {m : Vector Nat 4} {tail b8 cap out : Nat} {v : Vector Nat 2} {flags : KeccakFlags} {d : MachineData} (P : WalkMem.OpPre w x L (.keccak m tail b8 cap out v flags) d)
    (hpc32 : x.r.pc < 2 ^ 32) :
    tableOf (emitOf w.prog x.mem x.r (.keccak m tail b8 cap out v flags)).ins = 5 ∧
      krowOf (emitOf w.prog x.mem x.r (.keccak m tail b8 cap out v flags)) (rowCounts (emitOf w.prog x.mem x.r (.keccak m tail b8 cap out v flags)) (esCnt x.es))
          (esBc x.es (emitOf w.prog x.mem x.r (.keccak m tail b8 cap out v flags)).pc.toNat) =
        ⟨x.r.pc, x.r.fp, Array.ofFn (n := 30) fun i ↦ (readCountsN (keccakCells x.r.fp m tail b8 cap out v ++ (List.range flags.written).map (x.r.fp + out + ·)) x.mem.cnt).getD i.val 0,
          x.r.bytecodeCount x.r.pc - 1, (keccakFill flags ((keccakCells x.r.fp m tail b8 cap out v).map fun i ↦ ((x.mem.word i).c0, (x.mem.word i).c1))).lane,
          match flags.place with
          | some o => (placeFillsOf (((List.range flags.written).map (x.r.fp + out + ·)).map fun i ↦ ((x.mem.word i).c0, (x.mem.word i).c1)) (2 * o.val)).toArray
          | none => Array.replicate 4 0⟩ := by
  have hW : ∀ a, x.mem.used ≤ a → (x.mem.cells a).word = 0 := fun a ha ↦ by rw [P.clean a ha]; rfl
  have hfp : x.r.fp < 2 ^ 32 := WalkMem.E1.wordAt_lt P.on.held.fp
  have hlim : readLimbs x.mem (keccakOffsets m tail b8 cap out v) x.r.fp = (keccakCells x.r.fp m tail b8 cap out v).map fun i ↦ ((x.mem.word i).c0, (x.mem.word i).c1) := by
    rw [← kcells_eq]
    exact readsAll_limbs _ _ hW
  set e := emitOf w.prog x.mem x.r (.keccak m tail b8 cap out v flags) with he
  have H : tableOf e.ins = 5 ∧ e.pc.toNat = x.r.pc ∧ e.fp.toNat = x.r.fp ∧ e.fill = (keccakFill flags (readLimbs x.mem (keccakOffsets m tail b8 cap out v) x.r.fp)).lane ∧
      e.placed.toArray = (match flags.place with
        | some o => (placeFillsOf (((List.range flags.written).map (x.r.fp + out + ·)).map fun i ↦ ((x.mem.word i).c0, (x.mem.word i).c1)) (2 * o.val)).toArray
        | none => Array.replicate 4 0) := by
    cases hp : flags.place with
    | none =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := emit_keccak (prog := w.prog) P.ins hpc32 hfp hp hW
      refine ⟨h1, h2, h3, h5, Array.ext (by simp) fun i hi _ ↦ ?_⟩
      have hi4 : i < 4 := by simpa using hi
      have h := h4 i hi4
      rw [getElem!_pos e.placed i hi4] at h
      simpa using UInt64.toNat_inj.1 (h.trans (show 0 = (0 : UInt64).toNat from rfl))
    | some o =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := emit_keccak_placed (prog := w.prog) P.ins hpc32 hfp hp hW
      refine ⟨h1, h2, h3, h5, ?_⟩
      rw [h4]
      simp only [priorWords, List.map_map]
      rfl
  obtain ⟨ht, hpc, hfp', hfill, hplaced⟩ := H
  have h30 := counts_of_table ht
  refine ⟨ht, ?_⟩
  have hcs : (rowCounts e (esCnt x.es)).toArray = Array.ofFn (n := 30) fun i ↦ (readCountsN (keccakCells x.r.fp m tail b8 cap out v ++ (List.range flags.written).map (x.r.fp + out + ·)) x.mem.cnt).getD i.val 0 := by
    have hl : (rowCounts e (esCnt x.es)).length = 30 := (ProverAsm.Model.Trace.rowCounts_length _ _).trans h30
    refine Array.ext (by simp [hl]) fun i h1 h2 ↦ ?_
    have hi : i < 30 := by simpa using h2
    have h := (keccak_rowCounts (prog := w.prog) (x := x.mem) (r := x.r) h30 hi).trans
      (congrArg (fun l : List Nat ↦ l.getD i 0) (counts_split x.mem (kcells (keccakOffsets m tail b8 cap out v) x.r.fp) _)).symm
    rw [kcells_eq] at h
    simp only [List.getElem_toArray, Array.getElem_ofFn]
    rw [← List.getD_eq_getElem _ 0, ← P.rows.1]
    exact h
  unfold krowOf
  rw [hcs, hpc, hfp', hfill, hplaced, hlim, ← P.bc_prev.1]

omit [Host] in
theorem foldlM_err {σ : Type} {f : σ → Nat → Except Fault σ} {P : Fault → Prop} {e : Fault} : ∀ (l : List Nat) (s : σ), (∀ a ∈ l, ∀ s e, f s a = .error e → P e) → l.foldlM f s = .error e → P e
  | [], _, _, h => by cases h
  | a :: l, s, hP, h => by
    rw [List.foldlM_cons] at h
    cases hf : f s a with
    | error e' =>
      rw [hf] at h
      cases h
      exact hP a List.mem_cons_self s _ hf
    | ok s' =>
      rw [hf] at h
      exact foldlM_err l s' (fun b hb ↦ hP b (List.mem_cons_of_mem _ hb)) h

omit [Host] in
theorem putCounted_err {m : Mem GPow} {c : Nat} {v : E} {e : Fault} (h : m.putCounted c v = .error e) : e.IsConflict := by
  unfold Mem.putCounted at h
  cases hp : m.put c v with
  | error e' =>
    rw [hp] at h
    cases h
    exact Mem.put_error hp
  | ok m' =>
    rw [hp] at h
    cases h

omit [Host] in
/-- With its cells in range, `KECCAK`'s write fails only by a conflict. -/
theorem write_err {m : Mem GPow} {base : Nat} {flags : KeccakFlags} {out : KeccakState} {e : Fault} (hlt : base < maxCells) (hb : ∀ a ∈ (List.range flags.written).map (base + ·), a < maxCells)
    (h : keccakWrite m base flags out = .error e) : e.IsConflict := by
  have hc : ∀ j ∈ List.range flags.written, cellAt base j = .ok (base + j) := fun j hj ↦ WalkMem.E3.Set.cellAt_of_lt (hb _ (List.mem_map.2 ⟨j, hj, rfl⟩))
  cases hp : flags.place with
  | none =>
    rw [keccakWrite_none hp] at h
    refine foldlM_err _ _ (fun a ha s e' he ↦ ?_) h
    unfold unplacedStep at he
    rw [hc a ha] at he
    cases hq : s.putCounted (base + a) (cellsOfState out flags.outOdd ⟨a % 13, Nat.mod_lt _ (by decide)⟩) with
    | error e2 =>
      have he2 : (Except.error e2 : Except Fault (Mem GPow)) = .error e' := by simpa [hq, bind, Except.bind] using he
      cases he2
      exact putCounted_err hq
    | ok y => simp [hq, bind, Except.bind, pure, Except.pure] at he
  | some o =>
    have hle : base + flags.written ≤ maxCells := by
      by_cases h0 : flags.written = 0
      · omega
      · have := hb (base + (flags.written - 1)) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)
        omega
    rw [keccakWrite_place hp hle] at h
    refine foldlM_err _ _ (fun a _ s e' he ↦ ?_) h
    unfold placedStep at he
    cases hq : s.putCounted (base + a) (E.ofLimbs ((placeValue (priorWords m base flags.written) out o).getD a (0, 0)).1 ((placeValue (priorWords m base flags.written) out o).getD a (0, 0)).2 0) with
    | error e2 =>
      rw [hq] at he
      cases he
      exact putCounted_err hq
    | ok y => rw [hq] at he; cases he

end

section
open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.E5 ProverX64V3Clmul.Execute.WalkMem.E5.Pre

/-- **The serial walk's handler.** -/
theorem serial_keccak [Host] {K : WalkMem.MemWalkKit} {rt : Runtime} {S : Nat} (H : WalkLib rt S) (k : Nat) (w : WalkMem.Ctx) (x : WalkMem.LS) L m tail b8 cap out v flags j (st : MachineState)
    (hp : Placed ExecuteMem.code k) (_hK : w.K = K) (hrt : w.rt = rt) (hS : w.S = S) (P0 : WalkMem.OpPre w x L (.keccak m tail b8 cap out v flags) st.data) (hpc : st.pc = Host.addrOf (k + WalkMem.jtTarget 2 5))
    (conflict : Option Nat) (hconf : conflict = none → ∀ f, runOp w.plan x.ks x.mem x.r (.keccak m tail b8 cap out v flags) = .error f → ¬ f.IsConflict) :
    KeccakBodyCuts (step1 Host.exe) (FailStop ((∃ f, runOp w.plan x.ks x.mem x.r (.keccak m tail b8 cap out v flags) = .error f) ∧ w.Wide)) false k w.R w.la x.r x.ks x.mem.word
      x.mem.cnt (keccakCells x.r.fp m tail b8 cap out v) out (x.r.bytecodeCount x.r.pc - 1) j flags conflict st := by
  have C0 := H.callees.keccak
  subst hrt hS
  unfold KeccakBodyCuts
  intro rc reads base writes prior rowOffset rows rowLen hl17 hcells hj hlv lanes hin newLanes output placed counts row finish
  set offs := keccakOffsets m tail b8 cap out v with hoffs
  have hcellsE : keccakCells x.r.fp m tail b8 cap out v = kcells offs x.r.fp := (kcells_eq _ _ _ _ _ _ _).symm
  have hz : x.mem.ZeroAbove := fun c hc ↦ by rw [P0.clean c hc]; rfl
  have hw : ∀ i, x.mem.word i = (x.mem.cells i).word := Mem.word_eq_cells hz
  have hreads : reads = readLimbs x.mem offs x.r.fp := by
    show (keccakCells x.r.fp m tail b8 cap out v).map _ = _
    rw [hcellsE]
    exact (readsAll_limbs _ _ hz).symm
  have hrc : rc = rcOf x.mem offs x.r.fp := by
    show ProverAsm.Model.Trace.readCountsN (keccakCells x.r.fp m tail b8 cap out v) x.mem.cnt = _
    rw [hcellsE]
    exact (readsAll_counts _ _).1.symm
  have hin' : keccakInputOf flags (readLimbs x.mem offs x.r.fp) = some lanes := hreads ▸ hin
  have hlt17 : ∀ i < 17, cellOf offs x.r.fp i < maxCells ∧ (x.mem.word (cellOf offs x.r.fp i)).c2 = 0 := fun i hi ↦
    hcells _ (by rw [hcellsE]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have hok : ∀ i < 17, E5.keccakCellAt offs x.r.fp i = .ok (cellOf offs x.r.fp i) := fun i hi ↦ keccakCellAt_ok (cellParts_eq offs i) (hlt17 i hi).1
  have htop : ∀ p ∈ (readsAll x.mem (kcells offs x.r.fp)).1, p.1.c2 = 0 := fun p hpm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
    have hi' : i < (kcells offs x.r.fp).length := by rwa [readsAll_length] at hi
    rw [readsAll_word x.mem _ i hi', ← hw, kcells_get offs x.r.fp hi']
    exact (hlt17 i (by rwa [kcells_length] at hi')).2
  have hrds := keccakReads_all x.mem _ htop
  have hnf : ¬ ReadsFail x.mem offs x.r.fp := by
    rintro (⟨i, hi, h⟩ | h)
    · rw [hok i hi] at h; cases h
    · rw [show keccakReads x.mem ((List.range 17).map (cellOf offs x.r.fp)) = _ from hrds] at h; cases h
  -- The handler at the kit that counts from the entry.
  obtain ⟨hk, hV, hLa⟩ := hlv
  obtain ⟨rfl, -⟩ := vecHdrAt_unique hV P0.on.held.lanes
  obtain ⟨n0, hn0, Q⟩ := P0.since fun i hi t ht ↦ by
    have h := hLa i hi t ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact h
  obtain rfl : j = n0 5 := WalkMem.wordAt_unique (d := st.data.dmem) hj (by
    have h := (hn0 5 (by decide)).2.1
    rw [show w.rows + BitVec.ofNat 64 (32 * 5) = w.R + BitVec.ofNat 64 1648 by
      simp only [WalkMem.Ctx.rows, BitVec.add_assoc, ← BitVec.ofNat_add]] at h
    exact h)
  have C : KeccakCallees (w.since x.es n0).rt (w.since x.es n0).S := C0
  have hst : st = ⟨st.data, Host.addrOf (k + 3497)⟩ := by rw [show Host.addrOf (k + 3497) = st.pc from hpc.symm]
  rw [hst]
  refine reads_ok hp C.memGrow C.readsGrowOne C.execErrorNew babyBlocksPos Q (fun st' _ h ↦ .inl (h.resolve_right hnf)) fun st1 s1 pb hpc1 hpb hL1 ↦ ?_
  refine (input_ok hp C.keccakInput C.keccakFault babyBlocksPos Q.on hL1 hpc1 (fun st' _ h ↦ absurd (h.symm.trans hin') (by simp)) fun st2 s2 lanes' hpc2 hD2 ↦ ?_).mono
    fun read ⟨⟨hpcI, hdI, hflI, hliI⟩, hGo⟩ ↦ .inr ⟨mem_cut (i := 4151) (by decide +kernel) (by decide +kernel) hpcI, hflI, by rw [hreads]; exact hliI,
      fun i hi ↦ by rw [hdI, hrc]; exact hL1.cn i (by omega), hGo⟩
  obtain rfl : lanes' = lanes := Option.some.inj (hD2.input.symm.trans hin')
  refine push_ok hp C.lanesGrowOne Q.on Q.ksFit hD2 hpc2 (fun st' h ↦ .done _ (.inl h)) fun st3 s3 hpc3 hP ↦ ?_
  -- The first round.
  refine WalkMem.E2.ev_at hpc3 ((Rounds.rounds_cut hp hP.roundsPre).mono fun pushed ⟨⟨hpcH, hrsp, hdf, hkp, hso⟩, hGo⟩ ↦ .inr ?_)
  have hks : s3.ks = newLanes := hP.same.2.1
  have hes : s3.es = x.es := hP.same.2.2.1
  have seenH := ser_seen (hP.after hrsp hdf hkp hso) hes
  rw [hks] at seenH
  refine ⟨mem_cut (i := 4303) (by decide +kernel) (by decide +kernel) hpcH, seenH.1, seenH.2, hGo.bind fun st4 ⟨hpc4, hR4⟩ ↦ ?_⟩
  -- The test of the base.
  refine (WalkMem.E5.Out.base_cut hp Q.on (hP.afterRounds Q.on hR4) hpc4).mono fun permuted ⟨hpcB, hDB, hrcx⟩ ↦ ?_
  have seenB := ser_seen hDB.on hes
  rw [hks] at seenB
  refine ⟨.inr ⟨?_, rfl⟩, fun i hi ↦ ?_, seenB.1, seenB.2, fun hlt hwr ↦ ?_⟩
  · by_cases h : base < maxCells
    · rw [ite_eq_left h] at hpcB ⊢
      exact mem_cut (i := 5750) (by decide +kernel) (by decide +kernel) hpcB
    · rw [ite_eq_right h] at hpcB ⊢
      exact mem_cut (i := 5738) (by decide +kernel) (by decide +kernel) hpcB
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hDB.at752 i hi
  rw [ite_eq_left hlt] at hpcB
  have hrcx := hrcx hlt
  have hmemW : ∀ a, s3.mem.word a = x.mem.word a := fun a ↦ keccakReads_word hP.reads hz a
  have hrun := runOp_keccak_write w.plan x.ks x.mem x.r m tail b8 cap out v flags (cellOf offs x.r.fp) hok hP.reads hP.input hlt
  have hnerr : conflict = none → ∀ f, runOp w.plan x.ks x.mem x.r (.keccak m tail b8 cap out v flags) ≠ .error f := fun hc f hf ↦ by
    refine hconf hc f hf ?_
    rw [hrun] at hf
    cases hkw : keccakWrite s3.mem (x.r.fp + out) flags (keccakF1600 lanes') with
    | error e' =>
      rw [hkw] at hf
      cases hf
      exact write_err hlt hwr hkw
    | ok y => rw [hkw] at hf; cases hf
  have hpc32 : x.r.pc < 2 ^ 32 := WalkMem.E1.wordAt_lt (hP.words (20, 4, x.r.pc) (by simp [kWords]))
  obtain ⟨ht5, hrowE⟩ := keccak_row_eq P0 hpc32
  -- At the end of the row's push.
  have toRow : ∀ {s' : WalkMem.LS} {st' : MachineState}, Row.KPushAt 6631 (w.since x.es n0) k x L st.data (emitOf w.prog x.mem x.r (.keccak m tail b8 cap out v flags)) s' st' →
      walkCut false k 969 25 st' ∧ ∃ h, WalkMem.RowsAt st'.data.dmem rows h (n0 5 + 1) ∧ ProverAsm.Contract.Layout.KrowAt st'.data.dmem (WalkMem.rowAddr h 176 (n0 5)) row := fun {s' st'} hKP ↦ by
    obtain ⟨hpc', -, s'', hon, -, -, -, -, -, hes', -⟩ := hKP
    obtain ⟨hh, hR, hkr⟩ := ser_row hon hes' ht5
    rw [hrowE] at hkr
    exact ⟨mem_cut (i := 6606) (by decide +kernel) (by decide +kernel) hpc', hh, hR, hkr⟩
  have exit : ∀ {st' : MachineState}, conflict = none → WalkMem.E5.Out.OpExit (w.since x.es n0) k x L (.keccak m tail b8 cap out v flags) st.data st' →
      FailStop ((∃ f, runOp w.plan x.ks x.mem x.r (.keccak m tail b8 cap out v flags) = .error f) ∧ w.Wide) st' := fun {st'} hc h ↦ by
    rcases h with ⟨-, -, _, _, f, -, -, -, -, hf⟩ | h
    · exact absurd hf (hnerr hc f)
    · exact h
  cases hplace : flags.place with
  | none =>
    refine WalkMem.E5.Out.start_step hp Q.on hDB hpcB hplace hlt hrcx fun put hpcP hL0 ↦ .done _ (.inr ?_)
    have seenP := ser_seen hL0.run.on hL0.same.2.2.1
    rw [hL0.same.2.1, hks] at seenP
    have e13 : reg put.data .r13 = w.R + BitVec.ofNat 64 488 := hL0.r13
    refine ⟨mem_cut (i := 5940) (by decide +kernel) (by decide +kernel) hpcP, hL0.run.on.rsp, by rw [hL0.rbp]; rfl, ?_, fun i hi ↦ ?_, seenP.1, seenP.2, fun hc ↦ ?_⟩
    · rw [hL0.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (by decide))]
    · have hi13 : i < 13 := lt_of_lt_of_le hi hL0.le.2
      have h := hL0.cells i hi13
      have hm : (⟨i % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = ⟨i, hi13⟩ := Fin.ext (Nat.mod_eq_of_lt hi13)
      refine ⟨?_, ?_⟩
      · rw [hm, e13, show w.R + BitVec.ofNat 64 488 - 8#64 + BitVec.ofNat 64 (16 * i) = w.R + BitVec.ofNat 64 (480 + 16 * i) by
          rw [BitVec.ofNat_add 480, show (BitVec.ofNat 64 488) = BitVec.ofNat 64 480 + 8#64 from rfl]; ring]
        exact h.1
      · rw [hm, e13, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact h.2
    · refine (WalkMem.E5.Out.unplaced_row Row.row_in C hp Q hz hP hplace hlt hpcP hL0).mono fun done h ↦ ?_
      rcases h with ⟨_, _, -, hKP⟩ | h
      · exact .inr (toRow hKP)
      · exact .inl (exit hc h)
  | some o =>
    have hwn : flags.written = placedCells o := by simp [LeanVM.Semantics.KeccakFlagBits.written, hplace]
    have hn2 : 2 ≤ placedCells o := by
      have := o.isLt
      unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt LeanVM.Semantics.keccakValueBytes
      omega
    have hbn : x.r.fp + out + placedCells o ≤ maxCells := by
      have h := hwr (base + (placedCells o - 1)) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)
      have : base = x.r.fp + out := rfl
      omega
    have hprior : priorWords s3.mem (x.r.fp + out) (placedCells o) = prior := by
      show _ = (writes.map _)
      simp only [priorWords, hmemW, writes, hwn, List.map_map]
      rfl
    refine WalkMem.E5.Place.cells_run (F := False) hp C.shuntNext C.malloc babyBlocksPos Q.on hDB hpcB hplace hpb hlt hrcx (fun h ↦ absurd hbn (Nat.not_le.2 h)) (fun st1 s1 cb j1 hpc1 hC ↦ ?_)
      fun st' h ↦ .done _ (.inl (h.imp fun h ↦ h.1.elim))
    rcases hC.out with ⟨rfl, -, hst1, w464⟩ | ⟨hlt', hge, -⟩
    swap
    · omega
    have sV : ∀ {s' : WalkMem.LS} {d' : MachineData} {b : MachineState}, b.data.dmem = d'.dmem → On (w.since x.es n0) s' L d' → s'.ks = s3.ks → s'.es = s3.es →
        laneVecAt b.data.dmem w.la newLanes ∧ WordAt b.data.dmem rowLen 8 (n0 5) := fun hd hon' hks' hes' ↦ by
      have h := ser_seen hon' (hes'.trans hes)
      rw [hks', hks, ← hd] at h
      exact h
    refine (WalkMem.E5.Place.placed_open (F := False) C hp Q.on hplace hpb hDB hpc1 hC hbn hst1 w464 (fun st4 s4 pw pv cp hpc4 Q0 ↦ ?_) fun st' h ↦ ?_).monoR
      fun peek h ↦ h.imp (fun h ↦ h.imp False.elim) fun ⟨⟨hpcV, ⟨s', d', hd, hon', hks', hes'⟩, hLi⟩, hGo⟩ ↦
        ⟨mem_cut (i := 6391) (by decide +kernel) (by decide +kernel) hpcV, hprior ▸ hLi, (sV hd hon' hks' hes').1, (sV hd hon' hks' hes').2, hGo⟩
    swap
    · exact .done _ (.inl (h.imp False.elim))
    have s4' := ser_seen Q0.run.on (Q0.same.2.2.1.trans hes)
    refine .done _ (.inr ⟨mem_cut (i := 6411) (by decide +kernel) (by decide +kernel) hpc4, ?_, s4'.2, fun hc ↦ ?_⟩)
    · have e : reg st4.data .rbx = pv := Q0.rbx.trans (by simp)
      show SegWalk.LimbsAt st4.data.dmem (reg st4.data .rbx) _
      rw [e, ← hprior]
      exact Q0.words
    · refine (WalkMem.E5.Place.placed_row Row.row_in C hp Q hz hplace hDB hlt hbn hpc4 Q0).mono fun done h ↦ ?_
      rcases h with ⟨_, -, -, -, hKP⟩ | h
      · exact .inr (toRow hKP)
      · exact .inl (exit hc h)

end

/-! ## The row -/

/-- C6.16, the order inside the handler (`KeccakBodyCuts`), in both walks, from the handler's entry. A conflict of the model's serial write takes the row out of what is said (`C6.16:LateConflict`, open).
**Not said: first arrival.** -/
def KeccakBodyOrder [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  (WalkLib rt S → ∀ k (w : WalkMem.Ctx) (x : WalkMem.LS) L m tail b8 cap out v flags j (st : MachineState), Placed ExecuteMem.code k → w.K = K → w.rt = rt → w.S = S →
    WalkMem.OpPre w x L (.keccak m tail b8 cap out v flags) st.data → st.pc = Host.addrOf (k + WalkMem.jtTarget 2 5) →
    let conflict := match runOp w.plan x.ks x.mem x.r (.keccak m tail b8 cap out v flags) with
      | .error (.conflict a _ _) => some a
      | _ => none
    KeccakBodyCuts (step1 Host.exe) (FailStop ((∃ f, runOp w.plan x.ks x.mem x.r (.keccak m tail b8 cap out v flags) = .error f) ∧ w.Wide)) false k w.R w.la x.r x.ks x.mem.word
      x.mem.cnt (keccakCells x.r.fp m tail b8 cap out v) out (x.r.bytecodeCount x.r.pc - 1) j flags conflict st) ∧
  ∀ (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop), OnClaims rt T fun E ↦
    ∀ k (w : SegWalk.Loop.Ctx) (x : SegWalk.Loop.LS) m tail b8 cap out v flags j (st : MachineState), Placed SegmentsSegment.code k →
    w.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit E.rt T → SegWalk.Loop.OpPre w x (.keccak m tail b8 cap out v flags) st.data → SegWalk.Loop.OpModel x →
    SegWalk.Loop.LoopIn E w x st.data → SegWalk.Room E x.mem 6 64 → x.ks.size ≤ maxSteps → st.pc = Host.addrOf (k + SegWalk.Loop.opEntry 5) →
    KeccakBodyCuts E.tr AllocAbort true k w.R w.la x.r x.ks (fun a ↦ (x.mem.slot a).1.word) (segCnt x.mem) (keccakCells x.r.fp m tail b8 cap out v) out
      (x.r.bytecodeCount x.r.pc - 1) j flags none st

theorem KeccakBodyOrder_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : KeccakBodyOrder K rt S T := by
  refine ⟨fun H k w x L m tail b8 cap out v flags j st hp hK hrt hS P hpc ↦ serial_keccak H k w x L m tail b8 cap out v flags j st hp hK hrt hS P hpc _ fun hc f hf ↦ ?_,
    fun reads Ent F S0 tb R W Z m0 d0 h h1 h2 h3 h4 h5 k w x m tail b8 cap out v flags j st hp hIs P M hI hroom hks hpc ↦ ?_⟩
  · rw [hf] at hc
    cases f <;> first | exact fun h ↦ h | cases hc
  · obtain ⟨hE, hF, C⟩ := claimCallees F S0 tb R W Z m0 d0 h h1 h2 h3 h4 h5
    exact segment_keccak hE hF C reads Ent k w x m tail b8 cap out v flags j st hp hIs P M hI hroom hks hpc

#guard_axioms KeccakBodyOrder_holds
#guard_axioms laneVec_of_pre

end Deployment.C6.Target
