import ProverX64V3Clmul.Execute.WalkRows
import ProverX64V3Clmul.Execute.WalkCuts
import ProverX64V3Clmul.Execute.WalkMem.RunTables
import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Model
import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.RowFirst
import ProverX64V3Clmul.Execute.SegWalk.Jump.RowFirst
import ProverAsm.Heavy

/-!
# C6.15, the observation: JUMP's row is there before its target is resolved

`JumpRowBeforeTarget`: from JUMP's entry in either walk, every run comes to the branch on the condition with the row in its table, or to the block of the first read whose word is not in `K`, where no row was pushed.
The target's two lookups come after the branch.

The premises on the host are C6.11's (`Runtime.Witness.Joint.walkRows_joint`); no state at the handler is shown.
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

/-- C6.15 JUMP's transient row (`execute.rs::walk`). The stores at 484_674
and 520_927, including the row count, precede the condition branch and both
taken-target lookups. The three checked values and three distinct access
counts, including when addresses alias or the jump is untaken, are already
present. The returned error still takes/drops the rows under `BothWalks`. -/
def JumpBeforeTarget [Host] (step : MachineState → (MachineState → Prop) → Prop) (stop : MachineState → Prop) (seg : Bool) (k : Nat) (R : BitVec 64) (r : Run)
    (word : Nat → E) (count : Nat → Nat) (a b d bc j : Nat) (st : MachineState) : Prop :=
  let cells := [r.fp + a, r.fp + b, r.fp + d]
  let rc := ProverAsm.Model.Trace.readCountsN cells count
  let offset := if seg then 1280 else 1616
  WordAt st.data.dmem (R + BitVec.ofNat 64 (offset + 24)) 8 j →
  (∀ addr ∈ cells, addr < maxCells) →
  match cells.findIdx? (fun addr ↦ (ProverAsm.Model.Execute.asBase (word addr)).isNone) with
  | some bad =>
    let cut := (if seg then [1588, 1589, 1599] else [1071, 1072, 1082]).getD bad 0
    Eventually step (fun fault ↦ stop fault ∨
      (walkCut seg k cut 0 fault ∧ rspOf fault.data = R ∧
       WordAt fault.data.dmem (R + BitVec.ofNat 64 (offset + 24)) 8 j)) st
  | none =>
    Eventually step (fun row ↦ stop row ∨
      (walkCut seg k (if seg then 927 else 674) (if seg then 19 else 18) row ∧ rspOf row.data = R ∧
        WordAt row.data.dmem (R + BitVec.ofNat 64 (if seg then 24 else 96)) 8
          (word (r.fp + a)).c0.lane.toNat ∧
        (if seg then
          WordAt row.data.dmem (R + 160#64) 8 (word (r.fp + b)).c0.lane.toNat ∧
          WordAt row.data.dmem (R + 32#64) 8 (word (r.fp + d)).c0.lane.toNat
         else (reg row.data .rbp).toNat = (word (r.fp + b)).c0.lane.toNat ∧
           WordAt row.data.dmem (R + 128#64) 8 (word (r.fp + d)).c0.lane.toNat) ∧
        ∃ h, WalkMem.RowsAt row.data.dmem (R + BitVec.ofNat 64 offset) h (j + 1) ∧
          ProverAsm.Contract.Layout.JrowAt row.data.dmem (WalkMem.rowAddr h 24 j)
            ⟨r.pc, r.fp, rc.getD 0 0, rc.getD 1 0, rc.getD 2 0, bc⟩)) st

/-- C6.15, the observation inside the handler: JUMP's row is there before its target is resolved (`JumpBeforeTarget`), in both walks, from the handler's entry.
**Not said: first arrival.** -/
def JumpRowBeforeTarget [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  (WalkLib rt S → ∀ k (w : WalkMem.Ctx) (x : WalkMem.LS) L a b d j (st : MachineState), Placed ExecuteMem.code k → w.K = K → w.rt = rt → w.S = S →
    WalkMem.OpPre w x L (.jump a b d) st.data → st.pc = Host.addrOf (k + WalkMem.jtTarget 2 4) →
    JumpBeforeTarget (step1 Host.exe) (FailStop ((∃ f, runOp w.plan x.ks x.mem x.r (.jump a b d) = .error f) ∧ w.Wide)) false k w.R x.r x.mem.word x.mem.cnt a b d
      (x.r.bytecodeCount x.r.pc - 1) j st) ∧
  ∀ (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop), OnClaims rt T fun E ↦
    ∀ k (w : SegWalk.Loop.Ctx) (x : SegWalk.Loop.LS) a b d j (st : MachineState), Placed SegmentsSegment.code k → w.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit E.rt T →
    SegWalk.Loop.OpPre w x (.jump a b d) st.data → SegWalk.Loop.OpModel x → SegWalk.Loop.LoopIn E w x st.data → SegWalk.Room E x.mem 6 64 →
    st.pc = Host.addrOf (k + SegWalk.Loop.opEntry 4) →
    JumpBeforeTarget E.tr AllocAbort true k w.R x.r (fun i ↦ (x.mem.slot i).1.word) (segCnt x.mem) a b d (x.r.bytecodeCount x.r.pc - 1) j st

/-! ## The model: which read fails -/

theorem asBase_none {v : E} : (ProverAsm.Model.Execute.asBase v).isNone = true ↔ ¬ (v.c1 = 0 ∧ v.c2 = 0) := by
  unfold ProverAsm.Model.Execute.asBase
  split <;> simp_all

/-- The first cell whose word is not in `K`. -/
theorem firstBad (word : Nat → E) (a b d : Nat) :
    [a, b, d].findIdx? (fun i ↦ (ProverAsm.Model.Execute.asBase (word i)).isNone) =
      if ¬ ((word a).c1 = 0 ∧ (word a).c2 = 0) then some 0 else if ¬ ((word b).c1 = 0 ∧ (word b).c2 = 0) then some 1
      else if ¬ ((word d).c1 = 0 ∧ (word d).c2 = 0) then some 2 else none := by
  simp only [List.findIdx?_cons, asBase_none, List.findIdx?_nil]
  split <;> [rfl; split] <;> [rfl; split] <;> rfl

/-- A table of the segment's frame, as the serial rows' shape. -/
theorem rowsAt_of_table {d : DataMem} {a : BitVec 64} {x : SegWalk.RowTable} (h : SegWalk.RowTableAt d a x) :
    WalkMem.RowsAt d a ⟨x.outer, x.chunks.map Prod.fst⟩ x.count := by
  refine ⟨by simpa using h.outer, h.count, by simpa using h.nChunks, fun i hi ↦ ?_⟩
  have hi' : i < x.chunks.length := by simpa using hi
  have hc := h.chunks i hi'
  rw [h.lens i hi'] at hc
  simp only [List.getElem_map]
  exact ⟨h.caps i hi', hc⟩

theorem mem_cut {k n delta i : Nat} [Host] {st : MachineState} (h : ExecuteMem.code[i]? = some (.label (walkBlock false n))) (hl : i + delta < ExecuteMem.code.length)
    (hpc : st.pc = Host.addrOf (k + (i + delta))) : walkCut false k n delta st := ⟨i, h, hl, by rw [hpc, Nat.add_assoc]⟩

theorem seg_cut {k n delta i : Nat} [Host] {st : MachineState} (h : SegmentsSegment.code[i]? = some (.label (walkBlock true n))) (hl : i + delta < SegmentsSegment.code.length)
    (hpc : st.pc = Host.addrOf (k + (i + delta))) : walkCut true k n delta st := ⟨i, h, hl, by rw [hpc, Nat.add_assoc]⟩

/-! ## The serial walk -/

theorem serial_row [Host] {K : WalkMem.MemWalkKit} {rt : Runtime} {S : Nat} (H : WalkLib rt S) (k : Nat) (w : WalkMem.Ctx) (x : WalkMem.LS) L a b d j (st : MachineState)
    (hp : Placed ExecuteMem.code k) (_hK : w.K = K) (hrt : w.rt = rt) (hS : w.S = S) (P : WalkMem.OpPre w x L (.jump a b d) st.data) (hpc : st.pc = Host.addrOf (k + WalkMem.jtTarget 2 4)) :
    JumpBeforeTarget (step1 Host.exe) (FailStop ((∃ f, runOp w.plan x.ks x.mem x.r (.jump a b d) = .error f) ∧ w.Wide)) false k w.R x.r x.mem.word x.mem.cnt a b d
      (x.r.bytecodeCount x.r.pc - 1) j st := by
  have C := H.callees
  subst hrt hS
  intro hj hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
  have hz : x.mem.ZeroAbove := fun c hc ↦ by rw [P.clean c hc]; rfl
  have hw : ∀ i, x.mem.word i = (x.mem.cells i).word := ProverAsm.Model.Execute.Mem.word_eq_cells hz
  have w0 : (x.mem.read (x.r.fp + a)).1 = x.mem.word (x.r.fp + a) := (WalkMem.read_word _ _).trans (hw _).symm
  have w1 : (WalkMem.E3.Jump.readD x.mem (x.r.fp + a) (x.r.fp + b)).1 = x.mem.word (x.r.fp + b) :=
    (WalkMem.read_word _ _).trans (((WalkMem.E5.read_words _ _).1 _).trans (hw _).symm)
  have w2 : (WalkMem.E3.Jump.readF x.mem (x.r.fp + a) (x.r.fp + b) (x.r.fp + d)).1 = x.mem.word (x.r.fp + d) :=
    (WalkMem.read_word _ _).trans (((WalkMem.E5.read_words _ _).1 _).trans (((WalkMem.E5.read_words _ _).1 _).trans (hw _).symm))
  have hst : (⟨st.data, Host.addrOf (k + 3590)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 3590) = st.pc from hpc.symm]
  have R := WalkMem.E3.Jump.jump_row hp C.memGrow C.readsGrowOne WalkMem.babyBlocksPos C.malloc C.drowVecGrowOne P hlt
  rw [hst] at R
  rw [firstBad]
  by_cases h0 : (x.mem.word (x.r.fp + a)).c1 = 0 ∧ (x.mem.word (x.r.fp + a)).c2 = 0
  swap
  · rw [ite_eq_left h0]
    refine R.mono fun st' h ↦ ?_
    rcases h with h | ⟨s, m, hA, -⟩ | ⟨i, s, hi, hon, hc, ⟨rfl, -⟩ | ⟨-, hk, -⟩ | ⟨-, hk, -⟩⟩
    · exact .inl h
    · exact absurd (w0 ▸ hA.kc) h0
    · exact .inr ⟨mem_cut (i := 7359) (by decide +kernel) (by decide +kernel) hi, hon.rsp, hc j hj⟩
    · exact absurd (w0 ▸ hk) h0
    · exact absurd (w0 ▸ hk) h0
  rw [ite_eq_right (not_not.2 h0)]
  by_cases h1 : (x.mem.word (x.r.fp + b)).c1 = 0 ∧ (x.mem.word (x.r.fp + b)).c2 = 0
  swap
  · rw [ite_eq_left h1]
    refine R.mono fun st' h ↦ ?_
    rcases h with h | ⟨s, m, hA, -⟩ | ⟨i, s, hi, hon, hc, ⟨-, hk⟩ | ⟨rfl, -⟩ | ⟨-, -, hk, -⟩⟩
    · exact .inl h
    · exact absurd (w1 ▸ hA.kd) h1
    · exact absurd h0 (w0 ▸ hk)
    · exact .inr ⟨mem_cut (i := 7375) (by decide +kernel) (by decide +kernel) hi, hon.rsp, hc j hj⟩
    · exact absurd (w1 ▸ hk) h1
  rw [ite_eq_right (not_not.2 h1)]
  by_cases h2 : (x.mem.word (x.r.fp + d)).c1 = 0 ∧ (x.mem.word (x.r.fp + d)).c2 = 0
  swap
  · rw [ite_eq_left h2]
    refine R.mono fun st' h ↦ ?_
    rcases h with h | ⟨s, m, hA, -⟩ | ⟨i, s, hi, hon, hc, ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨rfl, -⟩⟩
    · exact .inl h
    · exact absurd (w2 ▸ hA.kf) h2
    · exact absurd h0 (w0 ▸ hk)
    · exact absurd h1 (w1 ▸ hk)
    · exact .inr ⟨mem_cut (i := 7470) (by decide +kernel) (by decide +kernel) hi, hon.rsp, hc j hj⟩
  rw [ite_eq_right (not_not.2 h2)]
  refine R.mono fun st' h ↦ ?_
  rcases h with h | ⟨s, m, hA, hP⟩ | ⟨i, s, hi, hon, hc, ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨-, -, -, hk⟩⟩
  · exact .inl h
  rotate_left
  · exact absurd h0 (w0 ▸ hk)
  · exact absurd h1 (w1 ▸ hk)
  · exact absurd h2 (w2 ▸ hk)
  obtain ⟨hpc', -, hfk, hrbp, s', hon, -, -, -, -, -, -, -, -, hout⟩ := hP
  have hnw := hon.frame_noWrap
  have c96 := hfk.slotWord (by decide) hnw (o := 96) (by decide) (by decide) (by decide) hA.c96
  have f128 := hfk.slotWord (by decide) hnw (o := 128) (by decide) (by decide) (by decide) hA.f128
  have hta : ∀ q : WalkMem.Ctx, q.rows + BitVec.ofNat 64 (32 * 4) + 24#64 = q.slot 1640 := fun q ↦ by
    rw [WalkMem.E3.Jump.rows4, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← q.slot_shift]
  obtain ⟨hcnt, hfs⟩ := hout j (by rw [show WalkMem.E3.Jump.jumpPush.j = 4 from rfl, hta]; exact hA.run.rowsW j hj)
  obtain ⟨n, hn⟩ := hon.rowsAt (j := 4) (by decide)
  obtain rfl : n = j + 1 := WalkMem.wordAt_unique (d := st'.data.dmem) hn.2.1 hcnt
  rw [WalkMem.E3.Jump.rows4] at hn
  have hpcLt := WalkMem.E1.wordAt_lt hA.run.pc
  have hfpLt : x.r.fp < 2 ^ 32 := WalkMem.E1.wordAt_lt P.on.held.fp
  obtain ⟨ht, h3, hepc, hefp⟩ := WalkMem.E3.Jump.emit_jump (c := w) (s0 := x) hA.op.ins hpcLt hfpLt
  have hcs := ProverAsm.Model.Trace.rowCounts_three h3.1 (show (emitOf w.prog x.mem x.r (.jump a b d)).cells = [x.r.fp + a, x.r.fp + b, x.r.fp + d] from rfl) (ProverAsm.Model.Trace.esCnt x.es)
  have hJ := WalkMem.jrowAt_of hfs ht (ProverAsm.Model.Trace.rowCounts_length _ _)
  refine .inr ⟨mem_cut (i := 4033) (by decide +kernel) (by decide +kernel) hpc', hon.rsp, w0 ▸ c96, ⟨?_, w2 ▸ f128⟩, _, hn, ?_⟩
  · have h := congrArg BitVec.toNat (hrbp.trans hA.rbp)
    rw [w1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] at h
    exact h
  · rw [hcs, hepc, ← P.bc_prev.1, ← P.rows.1] at hJ
    unfold WalkMem.jrowOf at hJ
    rw [hepc, hefp] at hJ
    exact hJ

/-! ## The segment walk -/

/-- A read's word is the slot's, and the machine after it has the same words. -/
theorem seg_read (s : SegMem GPow) (c : Nat) : (s.read c).1 = (s.slot c).1.word ∧ ∀ i, ((s.read c).2.2.slot i).1.word = (s.slot i).1.word :=
  ⟨by rw [SegWalk.Deref.Read.read_fst, SegWalk.Arith.Reads.slot_ensure], SegWalk.Arith.Reads.slot_word_read s c⟩

theorem readK_inv {s s1 : SegMem GPow} {c : Nat} {v : LeanVM.Parameters.K} (h : SegWalk.Jump.readK s c = .ok (v, s1)) :
    ((s.slot c).1.word.c1 = 0 ∧ (s.slot c).1.word.c2 = 0) ∧ v = (s.slot c).1.word.c0 ∧ ∀ i, (s1.slot i).1.word = (s.slot i).1.word := by
  have h1 := SegWalk.Jump.readK_snd h
  rw [SegWalk.Jump.readK, SegWalk.Jump.kRes_eq, (seg_read s c).1] at h
  unfold ProverAsm.Model.Execute.inK at h
  split at h
  · next hk =>
    refine ⟨hk, ?_, h1 ▸ (seg_read s c).2⟩
    injection h with h
    injection h with h _
    exact h.symm
  · cases h

theorem inK_bad {v : E} {e : ProverAsm.Model.Execute.Fault} (h : ProverAsm.Model.Execute.inK v = .error e) : ¬ (v.c1 = 0 ∧ v.c2 = 0) := fun hk ↦ by
  rw [WalkMem.E3.Jump.inK_ok hk] at h
  cases h

theorem readsE_inv {s s3 : SegMem GPow} {a b d : Nat} {cv dv fv : LeanVM.Parameters.K} (h : SegWalk.Jump.readsE s a b d = .ok ((cv, dv, fv), s3)) :
    (((s.slot a).1.word.c1 = 0 ∧ (s.slot a).1.word.c2 = 0) ∧ cv = (s.slot a).1.word.c0) ∧ (((s.slot b).1.word.c1 = 0 ∧ (s.slot b).1.word.c2 = 0) ∧ dv = (s.slot b).1.word.c0) ∧
      ((s.slot d).1.word.c1 = 0 ∧ (s.slot d).1.word.c2 = 0) ∧ fv = (s.slot d).1.word.c0 := by
  unfold SegWalk.Jump.readsE at h
  rcases h1 : SegWalk.Jump.readK s a with e | ⟨v1, s1⟩
  · simp [h1] at h
  rcases h2 : SegWalk.Jump.readK s1 b with e | ⟨v2, s2⟩
  · simp [h1, h2] at h
  rcases h3' : SegWalk.Jump.readK s2 d with e | ⟨v3, s3'⟩
  · simp [h1, h2, h3'] at h
  simp only [h1, h2, h3', ProverAsm.Model.Execute.Except.ok_bind', Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
  obtain ⟨a1, a2, a3⟩ := readK_inv h1
  obtain ⟨b1, b2, b3⟩ := readK_inv h2
  obtain ⟨c1, c2, -⟩ := readK_inv h3'
  rw [a3] at b1 b2
  rw [b3, a3] at c1 c2
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩

theorem rowAt_addr (x : SegWalk.RowTable) (j : Nat) : WalkMem.rowAddr ⟨x.outer, x.chunks.map Prod.fst⟩ 24 j = SegWalk.rowAt x 4 j := by
  unfold WalkMem.rowAddr SegWalk.rowAt
  congr 2
  rcases h : x.chunks[j / SegWalk.chunkRows]? with _ | v <;>
    simp [List.getD_eq_getElem?_getD, h, show WalkMem.chunkRows = SegWalk.chunkRows from rfl]

theorem segment_row [Host] {Q : RunCfg} {T : Nat} (hE : Q.Ok) (hF : Q.Full) (C : SegWalk.HandlerCallees Q Q.rt (T - (SegWalk.Loop.walkFrame + 8)))
    (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop) (k : Nat) (w : SegWalk.Loop.Ctx) (x : SegWalk.Loop.LS) a b d j (st : MachineState)
    (hp : Placed SegmentsSegment.code k) (hIs : w.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit Q.rt T) (P : SegWalk.Loop.OpPre w x (.jump a b d) st.data)
    (M : SegWalk.Loop.OpModel x) (hI : SegWalk.Loop.LoopIn Q w x st.data) (hroom : SegWalk.Room Q x.mem 6 64) (hpc : st.pc = Host.addrOf (k + SegWalk.Loop.opEntry 4)) :
    JumpBeforeTarget Q.tr Q.Stp true k w.R x.r (fun i ↦ (x.mem.slot i).1.word) (segCnt x.mem) a b d (x.r.bytecodeCount x.r.pc - 1) j st := by
  obtain ⟨-, -, hrt, hS⟩ := hIs
  have hC : SegWalk.Jump.Callees Q w.rt w.hS := by
    rw [hrt, show w.hS = T - (SegWalk.Loop.walkFrame + 8) from hS ▸ rfl]
    exact ⟨C.errNew, C.readK, ⟨C.fixup, C.chunks, C.budget⟩, C.find, C.cacheInsert⟩
  intro hj hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
  have hst : (⟨st.data, Host.addrOf (k + 4782)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 4782) = st.pc from hpc.symm]
  have R := SegWalk.Jump.jump_row hE hF hp hC hI hroom P M hlt
  rw [hst] at R
  have h24 : ∀ R : BitVec 64, R + BitVec.ofNat 64 (SegWalk.rowsOff 4) + 24#64 = R + BitVec.ofNat 64 (1280 + 24) := fun R ↦ by
    rw [show SegWalk.rowsOff 4 = 1280 from rfl, BitVec.add_assoc, BitVec.ofNat_add]
  have hjr : j = (x.rs 4).count := WalkMem.wordAt_unique (d := st.data.dmem) hj (by
    have h := ((P.toOp M).rows.tables 4 (by decide)).count
    rwa [h24] at h)
  have bad : ∀ {st' : MachineState} {s : SegMem GPow}, SegWalk.Jump.Mid (w.opc x st.data) s st'.data → rspOf st'.data = w.R ∧ WordAt st'.data.dmem (w.R + BitVec.ofNat 64 (1280 + 24)) 8 j :=
    fun M' ↦ by
      obtain ⟨_, _, _, -, hr, -⟩ := M'.step
      have h := (hr.tables 4 (by decide)).count
      rw [h24] at h
      exact ⟨M'.rsp, hjr ▸ h⟩
  rw [firstBad]
  by_cases h0 : (x.mem.slot (x.r.fp + a)).1.word.c1 = 0 ∧ (x.mem.slot (x.r.fp + a)).1.word.c2 = 0
  swap
  · rw [ite_eq_left h0]
    refine R.monoR fun st' h ↦ ?_
    rcases h with h | ⟨-, _, _, _, _, hrd, -⟩ | ⟨i, _, s', _, hi, M', -, -, -, -, -, -, ⟨rfl, -, -⟩ | ⟨-, -, _, _, _, hk, -⟩ | ⟨-, -, _, _, _, _, _, hk, -⟩⟩
    · exact .inl h
    · exact absurd (readsE_inv hrd).1.1 h0
    · exact .inr ⟨seg_cut (i := 9952) (by decide +kernel) (by decide +kernel) hi, bad M'⟩
    · exact absurd (readK_inv hk).1 h0
    · exact absurd (readK_inv hk).1 h0
  rw [ite_eq_right (not_not.2 h0)]
  by_cases h1 : (x.mem.slot (x.r.fp + b)).1.word.c1 = 0 ∧ (x.mem.slot (x.r.fp + b)).1.word.c2 = 0
  swap
  · rw [ite_eq_left h1]
    refine R.monoR fun st' h ↦ ?_
    rcases h with h | ⟨-, _, _, _, _, hrd, -⟩ | ⟨i, _, s', _, hi, M', -, -, -, -, -, -, ⟨-, -, _, hk⟩ | ⟨rfl, -, -⟩ | ⟨-, -, _, _, _, _, _, hk, hk', -⟩⟩
    · exact .inl h
    · exact absurd (readsE_inv hrd).2.1.1 h1
    · exact absurd h0 ((seg_read x.mem _).1 ▸ inK_bad hk)
    · exact .inr ⟨seg_cut (i := 9959) (by decide +kernel) (by decide +kernel) hi, bad M'⟩
    · exact absurd ((readK_inv hk).2.2 _ ▸ (readK_inv hk').1) h1
  rw [ite_eq_right (not_not.2 h1)]
  by_cases h2 : (x.mem.slot (x.r.fp + d)).1.word.c1 = 0 ∧ (x.mem.slot (x.r.fp + d)).1.word.c2 = 0
  swap
  · rw [ite_eq_left h2]
    refine R.monoR fun st' h ↦ ?_
    rcases h with h | ⟨-, _, _, _, _, hrd, -⟩ | ⟨i, _, s', _, hi, M', -, -, -, -, -, -, ⟨-, -, _, hk⟩ | ⟨-, -, _, _, _, hk, hk'⟩ | ⟨rfl, -, -⟩⟩
    · exact .inl h
    · exact absurd (readsE_inv hrd).2.2.1 h2
    · exact absurd h0 ((seg_read x.mem _).1 ▸ inK_bad hk)
    · exact absurd h1 (by have h := inK_bad hk'; rwa [(seg_read _ _).1, (readK_inv hk).2.2] at h)
    · exact .inr ⟨seg_cut (i := 10047) (by decide +kernel) (by decide +kernel) hi, bad M'⟩
  rw [ite_eq_right (not_not.2 h2)]
  refine R.monoR fun st' h ↦ ?_
  rcases h with h | ⟨hpc', cv, dv, fv, s3, hrd, hT⟩ | ⟨i, _, s', _, hi, M', -, -, -, -, -, -, ⟨-, -, _, hk⟩ | ⟨-, -, _, _, _, hk, hk'⟩ | ⟨-, -, _, _, _, _, _, hk, hk', hk''⟩⟩
  · exact .inl h
  rotate_left
  · exact absurd h0 ((seg_read x.mem _).1 ▸ inK_bad hk)
  · exact absurd h1 (by have h := inK_bad hk'; rwa [(seg_read _ _).1, (readK_inv hk).2.2] at h)
  · exact absurd h2 (by have h := inK_bad hk''; rwa [(seg_read _ _).1, (readK_inv hk').2.2, (readK_inv hk).2.2] at h)
  obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl⟩ := readsE_inv hrd
  obtain ⟨_, _, _, rs', -, hra, -, -, -, -, hnew⟩ := hT.step
  have hcount : (rs' 4).count = j + 1 := by rw [hnew.count 4 (by decide), hjr]; rfl
  have hR := rowsAt_of_table (hra.tables 4 (by decide)).toRowTableAt
  rw [hcount] at hR
  refine .inr ⟨seg_cut (i := 5134) (by decide +kernel) (by decide +kernel) hpc', hT.rsp, hT.cW, ⟨hT.dW, hT.fW⟩, _, hR, ?_⟩
  rw [rowAt_addr]
  have hcl : SegWalk.Jump.cellsOf (w.opc x st.data) = [x.r.fp + a, x.r.fp + b, x.r.fp + d] := by
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := SegWalk.Jump.op_facts P M
    unfold SegWalk.Jump.cellsOf
    rw [e1, e2, e3]
    rfl
  have fld : ∀ q ∈ SegWalk.drowFields x.r.pc x.r.fp (ProverAsm.Model.Trace.readCountsN [x.r.fp + a, x.r.fp + b, x.r.fp + d] (segCnt x.mem)) (x.r.bytecodeCount x.r.pc - 1),
      WordAt st'.data.dmem (SegWalk.rowAt (rs' 4) 4 j + BitVec.ofNat 64 q.1) q.2.1 q.2.2 := fun q hq ↦ by
    rw [← hcl] at hq
    exact hjr ▸ (hnew.new q hq).2
  have f := fun {o n v} (h : (o, n, v) ∈ _) ↦ fld (o, n, v) h
  exact ⟨WalkMem.word_zero' (f (by simp [SegWalk.drowFields])), f (by simp [SegWalk.drowFields]), f (by simp [SegWalk.drowFields, ProverAsm.Model.Trace.readCountsN, List.range_succ]),
    f (by simp [SegWalk.drowFields, ProverAsm.Model.Trace.readCountsN, List.range_succ]), f (by simp [SegWalk.drowFields, ProverAsm.Model.Trace.readCountsN, List.range_succ]),
    f (by simp [SegWalk.drowFields, ProverAsm.Model.Trace.readCountsN, List.range_succ])⟩

theorem JumpRowBeforeTarget_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : JumpRowBeforeTarget K rt S T := by
  refine ⟨fun H k w x L a b d j st hp hK hrt hS P hpc ↦ serial_row H k w x L a b d j st hp hK hrt hS P hpc, fun reads Ent F S0 tb R W Z m0 d0 h h1 h2 h3 h4 h5 k w x a b d j st hp hIs P M hI hroom hpc ↦ ?_⟩
  obtain ⟨hE, hF, C⟩ := claimCallees F S0 tb R W Z m0 d0 h h1 h2 h3 h4 h5
  exact segment_row hE hF C reads Ent k w x a b d j st hp hIs P M hI hroom hpc

#guard_axioms JumpRowBeforeTarget_holds

end Deployment.C6.Target
