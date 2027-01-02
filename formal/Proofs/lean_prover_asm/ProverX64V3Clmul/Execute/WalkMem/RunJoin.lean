module

public import ProverX64V3Clmul.Execute.WalkMem.RunPages
public import ProverX64V3Clmul.Execute.WalkMem.RunTables
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
import ProverAsm.Heavy

/-!
# The finished run as `cpu::Execution`

At the end of the walk, `execute_once` moves the `Mem`'s and the `Run`'s fields into the `Execution` that it returns. The heap
stays.

- `runExec`: the `Execution` of the walk's state, its steps' rows the trace;
- `OkMoved`: the 296 bytes of the result against the `Mem` and the `Run` before the move;
- `runAt_of`: they are the run as `Contract.Prove.RunAt` asks for it, and its blocks are `Contract.Prove.runBlocks`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym (addr_add toNat_add_ofNat)
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Contract.Prove (RunTrace RunPtrs RunAt Moved runBlocks TraceBody)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- **The `Execution` of a finished run**: the memory `y`, the steps' number, the execution counts `bc` of the `pcs`
instructions, the steps `es`, one past the highest count `n`. -/
def runExec {Block : Type} (y : Mem GPow) (steps pcs : Nat) (bc : Nat → Nat) (n : Nat) (es : List Emit) :
    Execution (EntryTypes RunTrace Block) where
  mem := ⟨y.cells, y.pages, y.used.nextPowerOfTwo⟩
  cycles := steps
  memUsed := y.used
  unconstrainedReads := y.unwrittenReads.toList
  trace := ⟨runTables es, (Array.range pcs).map bc, n⟩

/-- Where the heap of a `Mem` with the headers `h` is. -/
def MemHdrs.runPtrs (h : MemHdrs) : RunPtrs := ⟨h.pg, h.pt.ptr, h.pt.cap.toNat, h.rd.ptr, h.rd.cap.toNat⟩

/-- The heap blocks of the run, in `Contract.Prove.runBlocks`' order. -/
def okBlocks (h : MemHdrs) (np : Nat) (rh : List RowsHdr) (hc : VecHdr) : List Region :=
  pageRegs h.pg np ++ h.pt.block 8 ++ h.rd.block 4 ++ (rowSetBlocks rh ++ hc.block 4)

/-- **The result's 296 bytes** at `a` in `d`, against the `Mem` at `ma` and the `Run` at `ra` in `d1`: the page table's and the
unwritten reads' `Vec`s, the `RowSet` and the counts' `Vec` moved; the memory's length `len`, one past the highest count `n`, the
steps and the cells used written. -/
structure OkMoved (d1 d : DataMem) (a ma ra : BitVec 64) (len n steps used : Nat) : Prop where
  pages : Moved d1 d ma a 24
  len : UsizeAt d (off a 24) len
  reads : Moved d1 d (off ma 24) (off a 32) 24
  rows : Moved d1 d (off ra 48) (off a 56) 192
  counts : Moved d1 d (off ra 24) (off a 248) 24
  n : UsizeAt d (off a 272) n
  steps : UsizeAt d (off a 280) steps
  used : UsizeAt d (off a 288) used

end

public section

/-- The fields of the steps' rows lie in their rows. -/
private theorem stepRows_in {j : Nat} {es es' : List Emit} {i : Nat} {fs : List (Nat × Nat × Nat)}
    (h : (stepRows j es es')[i]? = some fs) : ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes.getD j 0 := by
  have hm : fs ∈ stepRows j es es' := List.mem_of_getElem? h
  clear h
  induction es' generalizing es with
  | nil => simp [stepRows] at hm
  | cons e es' ih =>
    rw [stepRows, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · next hj =>
        rw [List.mem_singleton] at hm
        subst hm
        rw [← hj]
        exact rowFields_le e _ _
      · simp at hm
    · exact ih hm

variable {Block : Type} {σ : RtState} {d1 d : DataMem} {a ma ra : BitVec 64} {hm : MemHdrs} {y : Mem GPow} {hs : VecHdr}
  {ent : Nat → BitVec 64 × Nat} {hc : VecHdr} {pcs : Nat} {r : ProverAsm.Model.Execute.Run} {rh : List RowsHdr}
  {es : List Emit} {len n : Nat}

/-- A word moved with its struct. -/
theorem moved_usize {p q : BitVec 64} {k o v : Nat} (h : Moved d1 d p q k) (ho : o + 8 ≤ k)
    (hw : WordAt d1 (p + BitVec.ofNat 64 o) 8 v) : UsizeAt d (off q o) v :=
  usize_of_word (WordAt.of_shift hw fun i hi ↦ by rw [addr_add, addr_add]; exact h _ (by omega))

/-- **The finished run is the `Execution` that the caller reads**, and its blocks. `hlive`: the run's blocks are live at the end of
the walk; `hag`: the move leaves them alone. -/
theorem runAt_of (hM : MemFullAt d1 ma hm y) (hR : SegRun.RunAt d1 ra hs ent hc pcs r)
    (hH : RowSetHolds d1 (ra + 48#64) rh fun j ↦ stepRows j [] es) (hF : RowSetForm rh)
    (hpc : hc.ptr ≠ 0 ∧ hc.ptr.toNat % 4 = 0) (hlive : ∀ b ∈ okBlocks hm y.pages rh hc, b ∈ σ.live)
    (hL : LiveMapped σ d1) (hO : OkMoved d1 d a ma ra y.used.nextPowerOfTwo n r.steps y.used)
    (hag : ∀ q, InRegions (okBlocks hm y.pages rh hc) q → d.get? q = d1.get? q) :
    RunAt d a (runExec (Block := Block) y r.steps pcs r.bytecodeCount n es) hm.runPtrs ∧
      runBlocks d a (runExec (Block := Block) y r.steps pcs r.bytecodeCount n es) hm.runPtrs =
        okBlocks hm y.pages rh hc := by
  have mPg : ∀ b ∈ pageRegs hm.pg y.pages, b ∈ okBlocks hm y.pages rh hc := fun b hb ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
  have mPt : ∀ b ∈ hm.pt.block 8, b ∈ okBlocks hm y.pages rh hc := fun b hb ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  have mRd : ∀ b ∈ hm.rd.block 4, b ∈ okBlocks hm y.pages rh hc := fun b hb ↦
    List.mem_append_left _ (List.mem_append_right _ hb)
  have mRs : ∀ b ∈ rowSetBlocks rh, b ∈ okBlocks hm y.pages rh hc := fun b hb ↦
    List.mem_append_right _ (List.mem_append_left _ hb)
  have mC : ∀ b ∈ hc.block 4, b ∈ okBlocks hm y.pages rh hc := fun b hb ↦
    List.mem_append_right _ (List.mem_append_right _ hb)
  have agV : ∀ {v : VecHdr} {k : Nat}, (∀ b ∈ v.block k, b ∈ okBlocks hm y.pages rh hc) → ∀ i < v.cap.toNat, ∀ j < k,
      d.get? (v.ptr + BitVec.ofNat 64 (k * i) + BitVec.ofNat 64 j) =
        d1.get? (v.ptr + BitVec.ofNat 64 (k * i) + BitVec.ofNat 64 j) := fun hv i hi j hj ↦ by
    obtain ⟨b, hb, hin⟩ := VecHdr.inBlock hi hj
    exact hag _ ⟨b, hv b hb, hin⟩
  have hP := hM.mem.pages
  have hcap := hM.ptCap
  obtain ⟨hrV, hrE⟩ := hM.reads
  -- a page of the walk's end
  have page : ∀ p < y.pages, UsizeAt d1 (off hm.pt.ptr (8 * p)) (hm.pg p).toNat ∧ hm.pg p ≠ 0 ∧
      NoWrap (hm.pg p) (32 * 2 ^ 16) := fun p hp ↦ by
    have hmem : (hm.pg p, pageBytes) ∈ pageRegs hm.pg y.pages := List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
    obtain ⟨-, hn, h0, -⟩ := hL _ (hlive _ (mPg _ hmem))
    exact ⟨usize_of_word (hP.ptr p hp), h0, hn⟩
  -- the trace
  have hrows : RowSetHolds d (off a 56) rh fun j ↦ stepRows j [] es :=
    hH.move (fun _ _ _ h ↦ stepRows_in h) hO.rows fun p ⟨b, hbm, hin⟩ ↦ hag p ⟨b, mRs b hbm, hin⟩
  have hvc : VecHdrAt d (off (off a 56) 192) hc pcs := by
    rw [show off (off a 56) 192 = off a 248 from addr_add _ _ _]
    exact VecHdrAt.of_shift hR.counts hO.counts
  have hB : ∀ b ∈ rowSetBlocks rh, NoWrap b.1 b.2 ∧ b.2 < 2 ^ 63 := fun b hbm ↦ by
    obtain ⟨-, h1, -, h2, -⟩ := hL b (hlive b (mRs b hbm))
    exact ⟨h1, Nat.lt_trans h2 (by decide)⟩
  have hc63 : hc.cap.toNat < 2 ^ 63 := by
    by_cases h0 : hc.cap = 0
    · rw [h0]; decide
    · have h1 := (hL (hc.ptr, 4 * hc.cap.toNat) (hlive _ (mC _ (by
        unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _)))).2.2.2.1
      dsimp only at h1
      omega
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tables_of hrows hF hB
  have htr : TraceBody d (off a 56) (runExec (Block := Block) y r.steps pcs r.bytecodeCount n es).trace := by
    refine ⟨t0, t1, t2, t3, t4, t5, ⟨hc.ptr, ⟨_, usize_of_word hvc.1, usize_of_word hvc.2.1, ?_, ?_, hc63, hpc⟩,
      fun i hi ↦ ?_⟩, ?_⟩
    · show UsizeAt d _ ((Array.range pcs).map r.bytecodeCount).size
      rw [Array.size_map, Array.size_range]
      exact usize_of_word hvc.2.2.1
    · show ((Array.range pcs).map r.bytecodeCount).size ≤ _
      rw [Array.size_map, Array.size_range]
      exact hvc.2.2.2
    · have hi' : i < pcs := by simpa [runExec] using hi
      have e : ((Array.range pcs).map r.bytecodeCount)[i]'(by simpa using hi') = r.bytecodeCount i := by simp
      exact (congrArg (WordAt d (off hc.ptr (4 * i)) 4) e).mpr (WordAt.of_shift (hR.count i hi') fun j hj ↦
        agV mC i (Nat.lt_of_lt_of_le hi' hR.counts.2.2.2) j hj)
    · rw [show off (off a 56) 216 = off a 272 from addr_add _ _ _]
      exact hO.n
  have u0 := moved_usize (o := 0) hO.pages (by decide) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hP.hdr.1)
  rw [ProverAsm.Contract.Layout.off_zero] at u0
  have r0 := moved_usize (o := 0) hO.reads (by decide) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hrV.1)
  rw [ProverAsm.Contract.Layout.off_zero] at r0
  refine ⟨{ pagesCap := u0
            pagesBuf := moved_usize (o := 8) hO.pages (by decide) hP.hdr.2
            np := moved_usize (o := 16) hO.pages (by decide) hP.len
            npLe := hP.le
            cap63 := by show hm.pt.cap.toNat < _; omega
            bufOk := ⟨hM.ptForm.1, hM.ptForm.2, ?_⟩
            memLen := hO.len
            page := fun p hp ↦ ?_
            urCap := r0
            urBuf := ?_
            urLen := ?_
            urLe := ?_
            reads := fun i hi ↦ ?_
            trace := htr
            cycles := hO.steps
            memUsed := hO.used }, ?_⟩
  · -- the page table's buffer
    show NoWrap hm.pt.ptr (8 * y.pages)
    have hle := hP.le
    by_cases h0 : hm.pt.cap = 0
    · rw [h0] at hle
      have hz : y.pages = 0 := Nat.le_zero.mp (by simpa using hle)
      rw [hz]
      exact Nat.le_of_lt hm.pt.ptr.isLt
    · have h1 := (hL (hm.pt.ptr, 8 * hm.pt.cap.toNat) (hlive _ (mPt _ (by
        unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _)))).2.1
      unfold NoWrap at h1 ⊢
      dsimp only at h1
      omega
  · -- a page
    have hp : p < y.pages := hp
    obtain ⟨h1, h0, h2⟩ := page p hp
    refine ⟨usizeAt_congr h1 fun i hi ↦ agV mPt p (Nat.lt_of_lt_of_le hp hP.le) i hi, h0, h2, fun i hi ↦ ?_⟩
    have hpg : (hm.pg p, pageBytes) ∈ okBlocks hm y.pages rh hc :=
      mPg _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
    have hcell := hP.cell (2 ^ 16 * p + i) (by unfold SegRun.pageCells; omega)
    unfold SegRun.cellAddr SegRun.pageCells SegRun.cellBytes at hcell
    rw [show (2 ^ 16 * p + i) / 65536 = p by omega, show (2 ^ 16 * p + i) % 65536 = i by omega] at hcell
    have hc1 := cellAt_build hcell
    have key : ∀ j < 32, d.get? (hm.pg p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) =
        d1.get? (hm.pg p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [addr_add]
      exact hag _ ⟨_, hpg, inRange_off0 (by show _ < 32 * 65536; omega)⟩
    refine ⟨bytesAt_congr hc1.1 fun j hj ↦ key j ?_, ProverAsm.Contract.Layout.Agree.wordAt hc1.2 fun j hj ↦ ?_⟩
    · rw [show ∀ x : LeanVM.Parameters.E, x.toBytes.length = 24 from fun x ↦ by
        simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
          LeanVM.Protocol.KeccakHash.wordBytes]] at hj
      omega
    · rw [addr_add, addr_add]
      have := key (24 + j) (by omega)
      rwa [addr_add] at this
  · rw [show off a 40 = off (off a 32) 8 from (addr_add a 32 8).symm]
    exact moved_usize (o := 8) hO.reads (by decide) hrV.2.1
  · rw [show off a 48 = off (off a 32) 16 from (addr_add a 32 16).symm]
    show UsizeAt d _ y.unwrittenReads.toList.length
    rw [Array.length_toList]
    exact moved_usize (o := 16) hO.reads (by decide) hrV.2.2.1
  · show y.unwrittenReads.toList.length ≤ _
    rw [Array.length_toList]
    exact hrV.2.2.2
  · have hi' : i < y.unwrittenReads.size := by simpa [runExec] using hi
    have e : y.unwrittenReads.toList[i]'(by simpa using hi') = y.unwrittenReads[i] := by simp
    exact (congrArg (WordAt d (off hm.rd.ptr (4 * i)) 4) e).mpr
      (WordAt.of_shift (hrE i hi') fun j hj ↦ agV mRd i (Nat.lt_of_lt_of_le hi' hrV.2.2.2) j hj)
  · -- the blocks
    have hcz : ∀ v : VecHdr, ∀ k, (if v.cap.toNat = 0 then [] else [(v.ptr, k * v.cap.toNat)]) = v.block k := fun v k ↦ by
      unfold VecHdr.block
      by_cases h0 : v.cap = 0
      · simp [h0]
      · have h1 : v.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq e)
        rw [ite_eq_right h1, ite_eq_right h0]
    unfold runBlocks okBlocks RunPtrs.blocks
    rw [rowSet_traceBlocks hrows hvc]
    show RunPtrs.pageBlocks hm.runPtrs y.pages ++ (if hm.pt.cap.toNat = 0 then [] else [(hm.pt.ptr, 8 * hm.pt.cap.toNat)]) ++
      (if hm.rd.cap.toNat = 0 then [] else [(hm.rd.ptr, 4 * hm.rd.cap.toNat)]) ++ _ = _
    rw [hcz, hcz]
    rfl

end

#guard_axioms runAt_of

end ProverX64V3Clmul.Execute.WalkMem
