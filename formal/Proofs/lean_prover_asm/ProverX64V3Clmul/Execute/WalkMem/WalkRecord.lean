module

public import ProverAsm.Model.Execute.EmitBc
public import ProverAsm.Model.Segments.RowsPc
public import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld
public import ProverX64V3Clmul.Execute.WalkMem.HolePost
public import ProverX64V3Clmul.Execute.WalkMem.RunRecord
public import ProverX64V3Clmul.Pool.FinishCall.Entry
import ProverAsm.Heavy

/-!
# The rows that a walk leaves are those of its recorded steps (x86-64)

`WalkMemPost.recorded`: where a call of `walk::<Mem>` succeeds, the `Run`'s `RowSet` holds the six tables that `record` makes of the steps before the call and of the walk's own.

- `walkEmits_pc`: each step of a walk is of an instruction of the plan; `walk_steps_le`: a walk ends within the step limit.
- `counts_reached`, `steps_counted`: so the steps before a walk are of the plan's instructions too, as the run's counts are theirs.
-/

namespace ProverAsm.Model.Execute

open LeanVM.Semantics (KeccakState LeanIsaProgram)

public section

variable {T : Type} [GPowTable T]

/-- **Each step of a walk is of an instruction of the plan.** -/
theorem walkEmits_pc {plan : Plan} (hpos : 0 < plan.prog.size) (prog : LeanIsaProgram) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    ∀ e ∈ walkEmits plan prog stop ks m r, e.pc.toNat < plan.prog.size := by
  rw [walkEmits]
  split
  · exact fun _ h ↦ absurd h List.not_mem_nil
  · exact fun _ h ↦ absurd h List.not_mem_nil
  · next hh =>
    split
    · exact fun _ h ↦ absurd h List.not_mem_nil
    · split
      · exact fun _ h ↦ absurd h List.not_mem_nil
      · next m' r' ks' hs =>
        have h1 := walkStep_steps hs
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · rw [stepEmit_pc hs, UInt32.toNat_ofNat']
          have := walkHead_pc_le hh
          have := Nat.mod_le r.pc (2 ^ 32)
          omega
        · exact walkEmits_pc hpos prog stop ks' m' r' e he
termination_by maxSteps - r.steps
decreasing_by omega

/-- **A walk that succeeds ends within the step limit**, if it starts within it. -/
theorem walk_steps_le (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) (hr : r.steps ≤ maxSteps) :
    ∀ {b : Bool} {m' : Mem T} {r' : Run} {ks' : Array KeccakState}, walk plan stop ks m r = .ok (b, m', r', ks') → r'.steps ≤ maxSteps := by
  intro b m' r' ks' h
  rcases hh : walkHead plan r with e | hd
  · rw [walk, hh] at h; cases h
  cases hd
  · cases hs : plan.reached stop r
    · rcases hw : walkStep plan ks m r with e | ⟨m1, r1, ks1⟩
      · rw [walk] at h
        simp only [hh, hs, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i x hx; rw [hw] at hx; cases hx
      · have h1 := walkStep_steps hw
        rw [walk_eq_step hh hs, hw] at h
        exact walk_steps_le plan stop ks1 m1 r1 (by omega) (by simpa [Except.bind] using h)
    · rw [walk] at h
      simp only [hh, hs, ↓reduceIte] at h
      cases h
      exact hr
  · rw [walk] at h
    simp only [hh] at h
    cases h
    exact hr
termination_by maxSteps - r.steps
decreasing_by omega

/-- **The interpreter counts no instruction past the plan's**: each step counts its own pc, which the loop's head bounds. -/
theorem counts_reached {plan : Plan} (hpos : 0 < plan.prog.size) {s t : WalkState T} (h : ProverAsm.Model.Segments.Reaches (ProverAsm.Model.Segments.execInterp plan) s t)
    (hs : ∀ i, plan.prog.size ≤ i → s.2.1.bytecodeCount i = 0) : ∀ i, plan.prog.size ≤ i → t.2.1.bytecodeCount i = 0 := by
  induction h with
  | refl => exact hs
  | @step s u _ hh hw _ ih =>
    refine ih fun i hi ↦ ?_
    have hh : walkHead plan s.2.1 = .ok false := hh
    have hw : walkStep plan s.2.2 s.1 s.2.1 = .ok u := hw
    have := walkHead_pc_le hh
    rw [walkStep_bc hw]
    show (if i = s.2.1.pc then s.2.1.bytecodeCount i + 1 else s.2.1.bytecodeCount i) = 0
    rw [ite_eq_right (by omega)]
    exact hs i hi

omit [GPowTable T] in
/-- **The steps that the counts count are of the plan's instructions**, where no other instruction is counted. -/
theorem steps_counted {plan : Plan} {x : WalkState T} {es : List ProverAsm.Model.Trace.Emit} (hc : x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es)
    (h0 : ∀ i, plan.prog.size ≤ i → x.2.1.bytecodeCount i = 0) : ∀ e ∈ es, e.pc.toNat < plan.prog.size := fun e he ↦ Nat.lt_of_not_le fun hle ↦ by
  have h1 := h0 _ hle
  rw [hc] at h1
  have : 0 < ProverAsm.Model.Trace.esBc es e.pc.toNat := List.countP_pos_iff.2 ⟨e, he, decide_eq_true rfl⟩
  omega

end

end ProverAsm.Model.Execute

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState LeanIsaProgram)
open ProverAsm.Model.Execute (Mem Run Plan Stop walk walkEmits walkEmits_pc walk_steps_le maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit esCnt esBc record RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Pool.FinishCall (RowSetIn)
open ProverX64V3Clmul.Trace.Append (RowsIn)

public section

/-- **A table as the build reads it, in the terms of `RowsIn`.** -/
theorem rowsIn_of_body {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {d : DataMem} {a : BitVec 64} {rows : Array α} (hw : NoWrap a 32)
    (h : ProverAsm.Contract.Prove.RowsBody size rowAt d a rows) : RowsIn size rowAt d a rows :=
  .of_rowsAt (ProverAsm.Contract.Prove.rowsAt_iff.2 ⟨hw, h⟩)

variable [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan} {prog : LeanIsaProgram} {x : Mem GPow × Run × Array KeccakState}
  {es : List Emit} {stop : Stop} {bl : List Region} {tb : Option GPowHdr} {m m' : MachineData}

omit [Host] in
/-- **The steps' counts and places where a walk succeeds**: each step's pc is in the plan and its cells are below the memory's length, and no count reaches `2 ^ 32`. -/
theorem steps_in {es : List Emit} {m1 : Mem GPow} {r1 : Run} (hpc : ∀ e ∈ es, e.pc.toNat < plan.prog.size) (hs : r1.steps ≤ maxSteps) (hc : CountsOk m1 r1)
    (c1 : m1.cnt = esCnt es) (c2 : r1.bytecodeCount = esBc es) :
    (∀ e ∈ es, e.pc.toNat < plan.prog.size ∧ ∀ c ∈ e.cells, c < m1.used) ∧ (∀ c, esCnt es c < 2 ^ 32) ∧ ∀ i, esBc es i < 2 ^ 32 := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc
  have hb : 30 * maxSteps < 2 ^ 32 := by decide
  refine ⟨fun e he ↦ ⟨hpc e he, fun c hce ↦ Nat.lt_of_not_le fun hle ↦ ?_⟩, fun c ↦ ?_, fun i ↦ ?_⟩
  · have hpos : 0 < esCnt es c := List.count_pos_iff.2 (List.mem_flatMap.2 ⟨e, he, hce⟩)
    rw [← c1] at hpos
    have h0 : m1.cnt c = 0 := by
      show (m1.cells c).count = 0
      rw [h4 c hle]
      rfl
    omega
  · rw [← c1]
    have : m1.cnt c ≤ m1.counts := h1 c
    omega
  · rw [← c2]
    have := h3 i
    omega

/-- **The rows at a walk's successful end are those of its recorded steps**, the steps `es` before the call and the walk's own: `hK`, the kit reads the rows as memory has
them; `hes`, the steps before are of the plan's instructions; `hsz`, the run is within the step limit. -/
theorem WalkMemPost.recorded (hK : K.Held = RowsHeld) (hes : ∀ e ∈ es, e.pc.toNat < plan.prog.size) (hsz : x.2.1.steps ≤ maxSteps)
    (P : WalkMemPre K rt S σ plan prog x es stop bl tb m) (h : WalkMemPost K rt S σ plan prog x es stop bl m m')
    {b : Bool} {m1 : Mem GPow} {r1 : Run} {ks1 : Array KeccakState} (hw : walk plan stop x.2.2 x.1 x.2.1 = .ok (b, m1, r1, ks1)) :
    RowSetIn m'.dmem (reg m .rcx + 48#64) (record (es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1)
      ⟨RowSet.new, Array.replicate plan.prog.size 0, Array.replicate m1.used 0⟩).rows.toTables := by
  obtain ⟨σ', bl', eb, tn, tb', hrt, -, -, hls, -, -, -, hres⟩ := h.1
  rw [hw] at hres
  obtain ⟨-, hO, -, -, -, -, -, hc, c1, c2⟩ := hres
  obtain ⟨hm, hs, ent, hcv, pcs, rh, hk, -, -, -, -, hrs, -, hH, hbl, hform, -⟩ := hO.objs
  have hpos : 0 < plan.prog.size := by
    obtain ⟨ph, hS, -⟩ := P.shared
    exact (K.shared_plan _ _ _ _ _ hS).nonempty
  -- the steps are in the arrays of `record`
  obtain ⟨a1, a2, a3⟩ := steps_in (es := es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1)
    (fun e he ↦ (List.mem_append.1 he).elim (hes e) (walkEmits_pc hpos prog stop _ _ _ e)) (walk_steps_le plan stop _ _ _ hsz hw) hc c1 c2
  rw [RunRecord.record_tables_of a1 a2 a3]
  -- the rows in memory, by the headers that the objects have
  rw [hK] at hH
  obtain ⟨rh0, hk0, -, hR, -⟩ := hH
  obtain rfl : rh0 = rh := List.ext_getElem (hR.1.trans hrs.1.symm) fun j h1 h2 ↦ by
    obtain ⟨_, hn⟩ := hrs.2 j h2
    have hj : j < 6 := by rw [← hR.1]; exact h1
    have := (rowsAt_unique (hR.2 j hj).1 hn).1
    rwa [tableHdr_eq hR.1 hj] at this
  have la : LiveApart σ' m'.dmem := hrt.2.2.1
  have hB : ∀ r ∈ rowSetBlocks rh0, NoWrap r.1 r.2 ∧ r.2 < 2 ^ 63 := fun r hr ↦ by
    have hl : r ∈ σ'.live := (hls r).2 (.inr (List.mem_append_left _ (List.mem_append_left _ (by
      rw [hbl]
      exact List.mem_append_left _ (List.mem_append_right _ hr)))))
    exact ⟨(la.2.2 r hl).2.1, Nat.lt_trans (la.2.2 r hl).2.2.2.1 (by decide)⟩
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tables_of hR hform hB
  have nw : ∀ k ≤ 160, NoWrap (reg m .rcx + 48#64 + BitVec.ofNat 64 k) 32 := fun k hk ↦ by
    have h0 : NoWrap (reg m .rcx) SegRun.runBytes := P.disj.1 _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
    have h1 : 240 ≤ SegRun.runBytes := by decide
    unfold NoWrap at h0 ⊢
    bv_omega
  exact ⟨rowsIn_of_body (nw 0 (by decide)) t0, rowsIn_of_body (nw 32 (by decide)) t1, rowsIn_of_body (nw 64 (by decide)) t2,
    rowsIn_of_body (nw 96 (by decide)) t3, rowsIn_of_body (nw 128 (by decide)) t4, rowsIn_of_body (nw 160 (by decide)) t5⟩

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.WalkMemPost.recorded
