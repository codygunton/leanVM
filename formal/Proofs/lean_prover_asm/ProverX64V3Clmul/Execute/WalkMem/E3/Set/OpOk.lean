module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.NewPush
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Post
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): `OpOk 2`

`opOk_set`: from the handler's entry (3490, `set_entry`), the cell `a = fp + o`

- at or past `MAX_CELLS`: `ExecError::new(OutOfMemory)` and the error exit (`set_oom`);
- else, past `Mem::grow` when `a ≥ used` (`SetSt.grow`, then `wGrowRet` to 3673), the lookup with the
  `Mem` `ensure a` (`set_store`): a conflict, `Mem::conflict`'s error (`set_conflict`); else the
  store, `Mem::spread` when the cell was linked (`set_post`), the bump (`set_bump`) and the step's
  row pushed into the last chunk (`set_push`) or a new one (`set_newChunk`), at the back edge.

The model's step is `runOp_set_ok`/`runOp_set_error`/`runOp_set_oom` with `put` by its store
(`store_ok`, `store_conflict`, `put_of_store`); the counts stay in range (`CountsIn`) as `put` keeps
them (`sameCounts_put`) and the bump adds one.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverAsm.Model.Execute (Op Mem CellState maxCells maxSteps runOp emitOf)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData} {o : Nat} {kv : E}

/-! ## `OpPost`'s branches -/

/-- The error exit is `OpPost`'s third branch. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E3.OpErr.post {op : Op} {st : MachineState}
    (h : OpErr c k s L op m st) : OpPost c k s L op m st := by
  obtain ⟨hks, hpc, s', eb, f, hon, hstep, herr, hnew, hrun⟩ := h
  unfold OpPost
  exact .inl ⟨hks, .inr (.inr ⟨hpc, s', eb, f, hon, hstep, herr, hnew, hrun⟩)⟩

/-- A stop is `OpPost`'s last branch. -/
theorem stop_post {op : Op} {st : MachineState} (h : FailStop ((∃ f, runOp c.plan s.ks s.mem s.r op = .error f) ∧ c.Wide) st) : OpPost c k s L op m st := by
  unfold OpPost
  exact .inr h

/-! ## Out of memory -/

/-- **The cell past `MAX_CELLS`** (3653, memory as at the entry): `ExecError::new`'s
`OutOfMemory` at the result and the error exit, `runOp`'s error; or a stop. -/
theorem set_oom (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h : OpPre c s L (.set o kv) m) {st0 : MachineState}
    (hpc : st0.pc = Host.addrOf (k + 3653)) (hon0 : On c s L st0.data)
    (hd0 : st0.data.dmem = m.dmem) (hge : maxCells ≤ s.r.fp + o) :
    Eventually (step1 Host.exe) (OpPost c k s L (.set o kv) m) st0 := by
  -- The program word, slot `72`, as `wErr` loads it into RSI.
  have hprog : (Sym.load 0 80 8).eval (c.env st0.data [] [] (Host.addrOf (k + 3661)).toBitVec) =
      c.ph.program :=
    (slot_load (o := 72) (by rw [hd0]; exact h.iter.2.2.2.2.2.1)).trans (by simp)
  refine (oom_exit hpl hS hbaby wErr oom_leaf wErrRet oomRet_leaf hon0 hpc hprog).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, -, -⟩ | hstop)
  · unfold OpPost
    exact .inl ⟨KeepsLocals.slots (KeepsLocals.congr kl hd0.symm), .inr (.inr ⟨hpc3, s', eb,
      .outOfMemory, hon, hstep.congr hd0.symm (h.on.rsp.trans hon0.rsp.symm), herr, hfresh,
      runOp_set_oom _ _ _ _ _ _ hge⟩)⟩
  · exact stop_post (hstop.with ⟨_, runOp_set_oom _ _ _ _ _ _ hge⟩)

/-! ## From the lookup to the back edge -/

omit [Host] in
/-- The store's `linked` flag, as a `decide`. -/
theorem linked_beq (x : CellState) : (x == .linked) = decide (x = .linked) := by
  cases x <;> decide

/-- **From the lookup** (3673): `SetSt` with the cell `a = fp + o` in range and the `Mem` the
entry's `ensure a`. A conflict: the error exit; else the store, the spread of a linked cell, the
bump and the row's push, at the back edge with `runOp`'s step; or a stop. -/
theorem set_store (hpl : Placed ExecuteMem.code k) (hcf : MemConflictSpec c.rt c.S)
    (hsp : MemSpreadSpec c.rt c.S) (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) (hbaby : BabyBlocksPos)
    (hpre : OpPre c s L (.set o kv) m) {s' : LS} {m1 : MachineData}
    (h : SetSt c s L m (s.r.fp + o) kv s' m1) (hx : s'.mem = s.mem.ensure (s.r.fp + o)) :
    Eventually (step1 Host.exe) (OpPost c k s L (.set o kv) m) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  have hfa : s.r.fp + o < maxCells := h.lt
  have hfp : s.r.fp < 2 ^ 32 := E1.wordAt_lt hpre.on.held.fp
  have hlt : s.r.fp + o < s'.mem.used := by
    rw [hx, Mem.used_ensure]; omega
  obtain ⟨hle0, hc0, hbc0, hst0⟩ := hpre.cnt
  have hmax : maxSteps = 134217728 := by decide
  refine set_look hpl h hlt (fun st hpc hS hc ↦ ?_) (fun st hpc hS hnc hcl h12 h13 ↦ ?_)
  · -- Written with another word: `Mem::conflict`.
    obtain ⟨d, pc⟩ := st
    dsimp only at hpc hS
    subst hpc
    rw [hx] at hc
    have hrun := runOp_set_error (plan := c.plan) (ks := s.ks) (r := s.r) hfa (put_of_store_error (store_conflict s.mem _ kv hc))
    exact (set_conflict hpl hcf hbaby hS hlt ⟨_, hrun, rfl⟩).mono fun st h ↦
      h.elim OpErr.post fun h ↦ stop_post (h.with ⟨_, hrun⟩)
  -- The store: `put` is the stored `Mem`, spread if the cell was linked.
  have hput := put_of_store (store_ok s.mem _ kv (by rw [← hx]; exact hnc))
  rw [← hx, linked_beq] at hput
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc hS hcl h12 h13
  subst hpc
  refine set_post hpl hsp hbaby hS (by simpa using hlt) hcl h12 h13 (fun st h ↦ h.post)
    (fun st h ↦ stop_post h)
    (fun hb ⟨e, he⟩ ↦ ⟨e, runOp_set_error hfa (by rw [hput, hb]; exact he), spread_tag he⟩)
    fun st2 s2 hpc2 hB hx2 ↦ ?_
  -- `put`'s `Mem`, the bump's room.
  have hput2 : s.mem.put (s.r.fp + o) kv = .ok s2.mem := hput.trans hx2
  have hsc := Mem.sameCounts_put hput2
  have hcnt : (s2.mem.cells (s.r.fp + o)).count + 1 < 2 ^ 32 := by
    rw [hsc.1]
    have := hle0 (s.r.fp + o)
    omega
  obtain ⟨d2, pc2⟩ := st2
  dsimp only at hpc2 hB
  subst hpc2
  -- The row's count: the cell's before the bump, `put` keeping it, the steps' (`OpPre.rows`).
  have hcs : ∀ m3 : MachineData, reg m3 .r14 = BitVec.ofNat 64 (s2.mem.cells (s.r.fp + o)).count →
      [(reg m3 .r14).toNat % 2 ^ 32] =
        rowCounts (emitOf c.prog s.mem s.r (.set o kv)) (esCnt s.es) := fun m3 h14 ↦ by
    obtain ⟨i1, i2, hI⟩ : ∃ a b, ProverAsm.Model.Trace.insAt c.prog s.r.pc = .setConstant a b := by
      have := hpre.ins
      revert this
      cases ProverAsm.Model.Trace.insAt c.prog s.r.pc <;> simp [OpIns]
    rw [rowCounts_one (a := s.r.fp + o) (by simp [emitOf, hI, countsOf]) rfl, ← hpre.rows.1,
      ← ProverAsm.Model.Execute.Mem.cnt_put hput2, h14, E1.toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  refine set_bump hpl hB hcnt fun st3 hbr hP h14 ↦ ?_
  -- At the back edge: `OpPost`'s first branch.
  have fin : ∀ st, PushPost c k s L m (emitOf c.prog s.mem s.r (.set o kv))
      (s2.mem.bump (s.r.fp + o)).2 st ∨ AllocAbort st → OpPost c k s L (.set o kv) m st := by
    rintro st (⟨hpc, hks, s3, hon, hstep, hmem, hr, hks3, hes, hrdi, h1232⟩ | hstop)
    swap
    · exact stop_post hstop
    unfold OpPost
    refine .inl ⟨hks, .inl ⟨s3, hon, hstep, ?_, hes, hpc, hrdi, by rw [hr], by rw [hr]; exact hfp,
      h1232, ?_⟩⟩
    · rw [runOp_set_ok hfa hput2, hmem, hr, hks3]
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hmem]
      exact (hle0.put hput2).bump _
    · show s3.mem.counts ≤ 30 * (s.r.steps + 1)
      rw [hmem, Mem.bump_counts, hsc.1, hsc.2]
      have := hle0 (s.r.fp + o)
      omega
    · show s3.r.bytecodeCount i ≤ s.r.steps + 1
      rw [hr]
      exact hbc0 i
  have hbc : (s.r.bytecodeCount s.r.pc - 1) % 2 ^ 32 = esBc s.es s.r.pc := by
    rw [Nat.mod_eq_of_lt hpre.bc_prev.2]; exact hpre.bc_prev.1
  have hit := hpre.iter.keep hP.keeps
  obtain ⟨d3, pc3⟩ := st3
  rcases hbr with ⟨hpc3, hmod⟩ | ⟨hpc3, hmod, hbx, h12'⟩ <;> dsimp only at hpc3 <;> subst hpc3
  · exact (set_newChunk hpl hmal hgo hP hit hmod hpre.ins (hcs _ h14) hbc).mono fin
  · exact (set_push hpl hP hit hmod hbx h12' hpre.ins (hcs _ h14) hbc).mono fin

/-! ## The handler -/

/-- **`Set`'s handler meets `OpOk 2`**, given its callees' contracts. -/
theorem opOk_set {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hg : MemGrowSpec rt S) (hcf : MemConflictSpec rt S) (hsp : MemSpreadSpec rt S)
    (hmal : MallocSpec rt S) (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) :
    OpOk K rt S 2 := by
  intro k hpl c s L op m hK hrt hSS ht hpre
  obtain ⟨o, kv, rfl⟩ : ∃ o kv, op = .set o kv := by
    cases op <;> simp [opTag] at ht
    exact ⟨_, _, rfl⟩
  subst hK hrt hSS
  have hbaby : BabyBlocksPos := babyBlocksPos
  show Eventually (step1 Host.exe) (OpPost c k s L (.set o kv) m) ⟨m, Host.addrOf (k + 3490)⟩
  refine set_entry hpl hpre (fun st hpc hon hd hge ↦ set_oom hpl hS hbaby hpre hpc hon hd hge) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hle⟩ | ⟨hpc, hgt⟩) hE <;> dsimp only at hpc hE <;> subst hpc
  · -- `a ≥ used`: `Mem::grow`, then back to the lookup.
    refine SetSt.grow hpl hg hbaby wGrow (grow_leaf _ (by simp)) (hE.toSet hpre.on) hle
      (fun st h ↦ .done _ (stop_post h)) fun st2 hpc2 σ' hm' tb' hS2 ↦ ?_
    have hwf : (c.env st2.data [] [] 0).WFRo := hS2.on.env_wf (by simp) (by simp) (by simp)
    have hm : Match (c.env st2.data [] [] 0) sNone st2.data :=
      hS2.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl wGrowRet hwf ⟨trivial, trivial⟩ hpc2 hm
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    obtain ⟨hmem, hrsp, h15, hbx, hbp, h14⟩ := growRet_leaf wGrowRet.S0 (by simp)
    have hS3 := hS2.noWrite hwf hm3 hmem hrsp h15 hbx hbp h14
    obtain ⟨d3, pc3⟩ := st3
    dsimp only at hpc3 hS3
    subst hpc3
    refine set_store hpl hcf hsp hmal hgo hbaby hpre hS3 ?_
    show s.mem.grow _ = _
    unfold Mem.ensure
    simp only [hle, ↓reduceIte]
  · -- `a < used`: the lookup.
    exact set_store hpl hcf hsp hmal hgo hbaby hpre (hE.toSet hpre.on) (ensure_of_lt hgt).symm

end

#guard_axioms opOk_set

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
