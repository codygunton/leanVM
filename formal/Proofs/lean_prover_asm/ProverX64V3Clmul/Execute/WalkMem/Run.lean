module

public import ProverX64V3Clmul.Execute.WalkMem.Loop
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverX64V3Clmul.Execute.WalkMem.ModelStreams

/-!
# `walk::<Mem>` meets its contract, from its pieces and its handlers

`walk_spec`: given the loop's own code (`Pieces`) and every handler's obligation (`HandlerOk`),
`walk::<Mem>` meets `WalkMemRetSpecIn`. The chain:

- `hint_step`: a hint handler, from its entry to the next hint or the error exit (`HintOk`);
- `hints_run`: the hint loop, by induction on the hints left, to the dispatch or the error exit;
- `op_step`: an op handler, from its entry to the back edge, the head or the error exit (`OpOk`);
- `head_run`: the loop, by induction on the steps left, from the head to the return;
- `walk_spec`: the prologue, then the loop.

Each handler's `Step` extends the run since the entry (`Acc.step`); the model's pass is
`walk_pass` (`WalkMem/Model.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop ExecError RHint Op Fault HintList runHint runOp walk
  walkEmits walkHead hintStep maxSteps emitOf)
open ProverAsm.Model.Hints (GPow)


public section

/-! ## The model -/

section
variable {T : Type} [ProverAsm.Model.Execute.GPowTable T]

/-- **An instruction's counts**: from the steps' `es` counts, the pc's one more (`opFrom`), the
instruction `op` gives the steps' and its row's (`emitOf`). -/
theorem step_rows {plan : Plan} {prog : LeanIsaProgram} {ks ks' : Array KeccakState}
    {m m' : Mem T} {r r' : Run} {op : Op} {es : List ProverAsm.Model.Trace.Emit}
    (h0 : m.cnt = esCnt es ∧ r.bytecodeCount = cntBump (esBc es) r.pc) (hpc : r.pc < 2 ^ 32)
    (hr : runOp plan ks m r op = .ok (m', r', ks')) :
    m'.cnt = esCnt (es ++ [emitOf prog m r op]) ∧
      r'.bytecodeCount = esBc (es ++ [emitOf prog m r op]) := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [ProverAsm.Model.Execute.runOp_cnt plan prog ks m r op _ hr i, esCnt_append, h0.1]
  · have hepc : (emitOf prog m r op).pc.toNat = r.pc := by
      cases op <;> simp only [emitOf] <;> exact Nat.mod_eq_of_lt hpc
    rw [runOp_bc hr, h0.2, esBc_append, hepc]
    unfold cntBump
    by_cases h : i = r.pc
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Hints keep the pc, `fp` and the step count. -/
theorem fold_regs : ∀ {hs : List (RHint × Nat)} {m m' : Mem T} {r r' : Run},
    hs.foldlM hintStep (m, r) = .ok (m', r') → r'.pc = r.pc ∧ r'.fp = r.fp ∧ r'.steps = r.steps
  | [], m, m', r, r', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | x :: hs, m, m', r, r', h => by
    simp only [List.foldlM_cons] at h
    cases hx : hintStep (m, r) x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      obtain ⟨m1, r1⟩ := y
      have h1 := ProverAsm.Model.Execute.runHint_frame (m := m) (r := r) hx
      have h2 := fold_regs (hs := hs) h
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2.1⟩

theorem hintsUpTo_regs {hs : List (RHint × Nat)} {i : Nat} {m m' : Mem T} {r r' : Run}
    (h : hintsUpTo hs i m r = .ok (m', r')) : r'.pc = r.pc ∧ r'.fp = r.fp ∧ r'.steps = r.steps :=
  fold_regs h

/-- The hints at a pc with a list are the list's. -/
theorem hintsAt_of {plan : Plan} {pc : Nat} {l : HintList} (h : plan.lists pc = some l) :
    plan.hintsAt pc = l.hints := by
  simp only [Plan.hintsAt, h]

end

/-! ## The frame's locals across a handler -/

/-- A word whose bytes stay holds. -/
theorem wordAt_keep {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hk : ∀ p, InRange a n p → d'.get? p = d.get? p) : WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [hk _ (SegWalk.inRange_of_lt a hi)]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hk _ (SegWalk.inRange_of_lt a (List.mem_range.mp hi))]

section
variable [Host] {c : Ctx} {hl : Bool} {m m' : MachineData}

omit [Host] in
theorem IterLocals.keep {pc steps fp : Nat} (h : IterLocals c pc steps fp m.dmem)
    (hk : KeepsLocals c hl m m') : IterLocals c pc steps fp m'.dmem := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold KeepsLocals iterBytes at hk
  exact ⟨wordAt_keep h1 fun p hp ↦ hk p (.inr (.inl (.inl hp))),
    wordAt_keep h2 fun p hp ↦ hk p (.inr (.inl (.inr (.inl hp)))),
    wordAt_keep h3 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inl hp))))),
    wordAt_keep h4 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inl hp)))))),
    wordAt_keep h5 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inl hp))))))),
    wordAt_keep h6 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))),
    wordAt_keep h7 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))),
    wordAt_keep h8 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (hp))))))))))⟩

omit [Host] in
theorem HintLoop.keep {i n : Nat} {hp sp : BitVec 64} (h : HintLoop c i n hp sp m.dmem)
    (hk : KeepsLocals c true m m') : HintLoop c i n hp sp m'.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold KeepsLocals hintLoopBytes at hk
  exact ⟨wordAt_keep h1 fun p hp ↦ hk p (.inr (.inr ⟨rfl, .inl hp⟩)),
    wordAt_keep h2 fun p hp ↦ hk p (.inr (.inr ⟨rfl, .inr (.inl hp)⟩)),
    wordAt_keep h3 fun p hp ↦ hk p (.inr (.inr ⟨rfl, .inr (.inr (.inl hp))⟩)),
    wordAt_keep h4 fun p hp ↦ hk p (.inr (.inr ⟨rfl, .inr (.inr (.inr hp))⟩))⟩

end

/-! ## The handlers -/

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

omit [Host] in
theorem hintTag_lt (h : RHint) : hintTag h < 16 := by cases h <;> simp [hintTag]

omit [Host] in
theorem opTag_lt (op : Op) : opTag op < 6 := by cases op <;> simp [opTag]

omit [Host] in
/-- A machine state at the pc it names. -/
theorem state_eta {st : MachineState} {pc : Int64} (h : st.pc = pc) : st = ⟨st.data, pc⟩ := by
  cases st; simp only at h; subst h; rfl

/-- **A hint handler**: from its entry, the next hint or the error exit. -/
theorem hint_step {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (hok : ∀ t : Fin 16, HintOkIf W K rt S t)
    (hpl : Placed ExecuteMem.code k) (hK : c.K = K) (hrt : c.rt = rt) (hS : c.S = S) {s0 : LS}
    {i : Nat} {st : MachineState} (hS : HintSt k c a L s0 i st) :
    Eventually (step1 Host.exe)
      (fun st ↦ NextSt k c a L s0 i st ∨ ErrSt k c a L st ∨ WStop W c a st) st := by
  obtain ⟨s, l, hp, sp, h, sid, hi, pass, hl, hh, hup, same, ptrs, pre, acc, hpc⟩ := hS
  rw [state_eta hpc]
  refine (hok ⟨hintTag h, hintTag_lt h⟩ k hpl c s L i l.hints.length hp sp h sid st.data hK hrt hS rfl
    pre).mono fun st' hpost ↦ ?_
  have hregs := hintsUpTo_regs hup
  -- The hint's error is the walk's.
  have hfail : ∀ f, runHint s.mem s.r h sid = .error f → ∃ e, walk c.plan c.stop a.x0.2.2 a.x0.1 a.x0.2.1 = .error e := fun f hrun ↦ by
    have hf : (c.plan.hintsAt s0.r.pc).foldlM hintStep (s0.mem, s0.r) = .error f := by
      rw [hintsAt_of hl]
      refine hints_error hi hup ?_
      rw [hh]
      exact hrun
    exact ⟨_, pass.rel.1 ▸ walk_hintErr pass.head pass.notReached (pass.lim.2 ▸ pass.lim.1) hf (ks := s0.ks)⟩
  rcases hpost with ⟨hkeep, ⟨hpc', s', hon', hst, hrun, hks, hes, hrh, hhk⟩ |
    ⟨hpc', s', eb, f, hon', hst, herr, heb, hrun, -, -⟩⟩ | hstop
  · refine .inl ⟨hpc', s', l, hp, sp, hi, pass, hl, ?_, ?_, ptrs, hon', ?_,
      pre.loop.keep hkeep, acc.step pre.on hst⟩
    · rw [hintsUpTo_succ hi hup, hh]
      exact hrun
    · exact ⟨hks.trans same.1, hes.trans same.2.1, hrh.trans same.2.2.1, hhk.trans same.2.2.2⟩
    · have := pre.iter.keep hkeep
      rwa [hregs.1, hregs.2.2, hregs.2.1] at this
  · refine .inr (.inl ⟨hpc', s', eb, hon', acc.step pre.on hst, herr.1, ?_⟩)
    have hf : (c.plan.hintsAt s0.r.pc).foldlM hintStep (s0.mem, s0.r) = .error f := by
      rw [hintsAt_of hl]
      refine hints_error hi hup ?_
      rw [hh]
      exact hrun
    have he := walk_hintErr pass.head pass.notReached
      (pass.lim.2 ▸ pass.lim.1) hf (ks := s0.ks)
    exact ⟨⟨_, pass.rel.1 ▸ he, herr.errIs pass.pcAt rfl⟩, heb⟩
  · exact .inr (.inr (hstop.imp (And.imp_left fun ⟨f, hrun⟩ ↦ hfail f hrun)))

/-- **The hint loop**, by induction on the hints left: the dispatch or the error exit. -/
theorem hints_run {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (hP : Pieces W K rt S k)
    (hok : ∀ t : Fin 16, HintOkIf W K rt S t) (hpl : Placed ExecuteMem.code k) (hK : c.K = K)
    (hrt : c.rt = rt) (hS : c.S = S) {s0 : LS} :
    ∀ f i st, (c.plan.hintsAt s0.r.pc).length ≤ i + f → TopSt k c a L s0 i st →
      Eventually (step1 Host.exe)
        (fun st ↦ DispSt k c a L s0 st ∨ ErrSt k c a L st ∨ WStop W c a st) st := by
  intro f
  induction f with
  | zero =>
    intro i st hf hH
    obtain ⟨-, -, l, -, -, hi, -, hl, -⟩ := hH
    rw [hintsAt_of hl] at hf
    omega
  | succ f ih =>
    intro i st hf hH
    refine (hP.top c a L s0 i st hK hrt hS hH).bind fun st0 h0 ↦ ?_
    rcases h0 with h0 | h0
    · refine (hint_step hok hpl hK hrt hS h0).bind fun st1 h1 ↦ ?_
      rcases h1 with h1 | h1 | h1
      · refine (hP.next c a L s0 i st1 hK hrt hS h1).bind fun st2 h2 ↦ ?_
        rcases h2 with h2 | h2 | h2
        · exact ih (i + 1) st2 (by omega) h2
        · exact .done _ (.inl h2)
        · exact .done _ (.inr (.inr h2))
      · exact .done _ (.inr (.inl h1))
      · exact .done _ (.inr (.inr h1))
    · exact .done _ (.inr (.inr h0))

/-- **An op handler**: from its entry, the back edge, the head or the error exit. -/
theorem op_step {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (hok : ∀ t : Fin 6, OpOkIf W K rt S t)
    (hpl : Placed ExecuteMem.code k) (hK : c.K = K) (hrt : c.rt = rt) (hS : c.S = S) {s0 : LS}
    {st : MachineState} (hS : OpSt k c a L s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ BackSt k c a L s0 st ∨
      HeadSt k c a L (s0.r.steps + 1) st ∨ ErrSt k c a L st ∨ WStop W c a st) st := by
  obtain ⟨s, m1, r1, op, pass, hf, hop, hfrom, hks, hes, pre, acc, hpc⟩ := hS
  rw [state_eta hpc]
  refine (hok ⟨opTag op, opTag_lt op⟩ k hpl c s L op st.data hK hrt hS rfl pre).mono fun st' hpost ↦ ?_
  have hregs := fold_regs hf
  have hm : s.mem = (opFrom m1 r1).1 := (Prod.mk.inj hfrom).1
  have hr : s.r = (opFrom m1 r1).2 := (Prod.mk.inj hfrom).2
  have hpc0 : s.r.pc = s0.r.pc := by rw [hr]; exact hregs.1
  have hst0 : s.r.steps = s0.r.steps := by rw [hr]; exact hregs.2.2
  have hlim : s0.r.steps < maxSteps := pass.lim.2 ▸ pass.lim.1
  have hpc32 : s.r.pc < 2 ^ 32 := by
    have := (c.K.shared_plan _ _ _ _ _ pre.on.held.shared).fits
    have := pass.pcLt
    omega
  rcases hpost with ⟨-, ⟨s', hon', hst, hrun, hes', hpc', hrdi, hpc1, -, h1232, hcnt⟩ |
    ⟨s', r', hon', hst, hrun, hsr, hes', hpc', hregs', hpclt, -, hcnt⟩ |
    ⟨hpc', s', eb, f, hon', hst, herr, heb, hrun⟩⟩ | hstop
  · -- the back edge
    have hrows := step_rows (prog := c.prog) pre.rows hpc32 hrun
    rw [← hes'] at hrows
    have hcnt : CountsOk s'.mem _ := ⟨hcnt, ProverAsm.Model.Segments.runOp_clean pre.clean hrun⟩
    rw [hks, hm, hr] at hrun
    obtain ⟨hw, he⟩ := walk_pass (prog := c.prog) pass.head pass.notReached hlim hf hop hrun
    have hstr := walk_pass_streams hlim hf hop hrun
    have hfp' := walk_pass_fp hlim pass.fpLt hf hop hrun
    have hsz := walk_pass_sizes hlim pass.sizes hf hop hrun
    refine .inl ⟨hpc', s', pass, ⟨hw.symm.trans pass.rel.1, ?_⟩, hon', acc.step pre.on hst,
      by rw [hrdi, hpc0], by rw [hpc1, hpc0], hfp', hst0 ▸ h1232, hst0 ▸ hcnt, hrows, hstr, hsz⟩
    · rw [pass.rel.2, he, hes', hes, hm, hr, List.append_assoc]
      rfl
  · -- the head
    have hrows := step_rows (prog := c.prog) pre.rows hpc32 hrun
    rw [← hes'] at hrows
    have hcnt : CountsOk s'.mem _ := ⟨hcnt, ProverAsm.Model.Segments.runOp_clean pre.clean hrun⟩
    rw [hks, hm, hr] at hrun
    obtain ⟨hw, he⟩ := walk_pass (prog := c.prog) pass.head pass.notReached hlim hf hop hrun
    have hstr := walk_pass_streams hlim hf hop hrun
    have hfp' := walk_pass_fp hlim pass.fpLt hf hop hrun
    have hsz := walk_pass_sizes hlim pass.sizes hf hop hrun
    have hsr' : s'.r = { r' with steps := s0.r.steps + 1 } := by rw [hsr, hst0]
    refine .inr (.inl ⟨hpc', s', ⟨hon', hregs', acc.step pre.on hst, ⟨?_, ?_⟩, ?_, hpclt, by rw [hsr']; exact hfp',
      pass.wf, pass.ins, hcnt, ⟨hrows.1, by rw [hsr']; exact hrows.2⟩,
      by rw [hsr']; exact pass.streams.of_size hstr, by rw [hsr']; exact hsz⟩, by rw [hsr']⟩)
    · rw [hsr', ← hw]; exact pass.rel.1
    · rw [pass.rel.2, he, hes', hes, hm, hr, hsr', List.append_assoc]
      rfl
    · obtain ⟨hl1, hl2⟩ := pass.lim
      rw [hsr']
      show maxSteps ≤ L ∧ s0.r.steps + 1 ≤ L ∧ (s0.r.steps + 1 < L → L = maxSteps)
      exact ⟨hl2 ▸ le_refl _, by omega, fun _ ↦ hl2⟩
  · -- an error
    rw [hks, hm, hr] at hrun
    have he := walk_opErr pass.head pass.notReached hlim hf hop hrun
    exact .inr (.inr (.inl ⟨hpc', s', eb, hon', acc.step pre.on hst, herr.1,
      ⟨_, pass.rel.1 ▸ he, herr.errIs pass.pcAt rfl⟩, heb⟩))
  · -- a stop
    refine .inr (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, hrun⟩ ↦ ?_))))
    rw [hks, hm, hr] at hrun
    exact ⟨_, pass.rel.1 ▸ walk_opErr pass.head pass.notReached hlim hf hop hrun⟩

/-- **The loop**, by induction on the steps left: from the head, the return. -/
theorem head_run {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (hP : Pieces W K rt S k)
    (hh : ∀ t : Fin 16, HintOkIf W K rt S t) (ho : ∀ t : Fin 6, OpOkIf W K rt S t) (hpl : Placed ExecuteMem.code k)
    (hK : c.K = K) (hrt : c.rt = rt) (hS : c.S = S) :
    ∀ f n o st, L ≤ n + f → HeadSt k (c.withPc o) a L n st →
      Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ WStop W c a st) st := by
  intro f
  induction f with
  | zero =>
    intro n o st hf hH
    refine (hP.head (c.withPc o) a L n st hK hrt hS hH).bind fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1 | ⟨s0, hn, h1 | h1⟩
    · exact hP.exit (c.withPc none) a L st1 hK hrt hS h1
    · exact hP.err (c.withPc none) a L st1 hK hrt hS h1
    · exact .done _ (.inr h1)
    · obtain ⟨-, -, -, -, -, -, pass, -⟩ := h1
      have := pass.lim.1; omega
    · obtain ⟨-, -, pass, -⟩ := h1
      have := pass.lim.1; omega
  | succ f ih =>
    intro n o st hf hH
    refine (hP.head (c.withPc o) a L n st hK hrt hS hH).bind fun st1 h1 ↦ ?_
    -- a pass from the dispatch on
    have hdisp : ∀ s0 : LS, s0.r.steps = n → ∀ st2,
        DispSt k (c.withPc (some s0.r.pc)) a L s0 st2 →
        Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ WStop W c a st) st2 := by
      intro s0 hn st2 h2
      refine (hP.disp (c.withPc (some s0.r.pc)) a L s0 st2 hK hrt hS h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3
      · refine (op_step (c := c.withPc (some s0.r.pc)) ho hpl hK hrt hS h3).bind fun st4 h4 ↦ ?_
        rcases h4 with h4 | h4 | h4 | h4
        · refine (hP.back (c.withPc (some s0.r.pc)) a L s0 st4 hK hrt hS h4).bind fun st5 h5 ↦ ?_
          rcases h5 with h5 | h5
          · exact ih (s0.r.steps + 1) _ st5 (by omega) h5
          · exact .done _ (.inr h5)
        · exact ih (s0.r.steps + 1) _ st4 (by omega) h4
        · exact hP.err (c.withPc (some s0.r.pc)) a L st4 hK hrt hS h4
        · exact .done _ (.inr h4)
      · exact .done _ (.inr h3)
    rcases h1 with h1 | h1 | h1 | ⟨s0, hn, h1 | h1⟩
    · exact hP.exit (c.withPc none) a L st1 hK hrt hS h1
    · exact hP.err (c.withPc none) a L st1 hK hrt hS h1
    · exact .done _ (.inr h1)
    · refine (hints_run (c := c.withPc (some s0.r.pc)) hP hh hpl hK hrt hS
        (c.plan.hintsAt s0.r.pc).length 0 st1 (by dsimp only [Ctx.withPc]; omega) h1).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2 | h2
      · exact hdisp s0 hn st2 h2
      · exact hP.err (c.withPc (some s0.r.pc)) a L st2 hK hrt hS h2
      · exact .done _ (.inr h2)
    · exact hdisp s0 hn st1 h1

end

/-! ## The contract -/

/-- **`walk::<Mem>` meets its contract**, its code at `k`, given its loop's own code and its
handlers. -/
theorem walk_spec [Host] {W : Prop} {k : Nat} {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hpl : Placed ExecuteMem.code k) (hP : Pieces W K rt S k) (hok : ∀ h, HandlerOkIf W K rt S h) :
    WalkMemRetSpecIn K rt S := by
  have hh : ∀ t : Fin 16, HintOkIf W K rt S t := fun t ↦ hok (.hint t)
  have ho : ∀ t : Fin 6, OpOkIf W K rt S t := fun t ↦ hok (.op t)
  intro σ plan prog x es stop bl tb hin m hpre
  rw [hpl.label ExecuteMem.entry_at, show ExecuteMem.entryOffset = 0 from rfl, Nat.add_zero]
  refine (hP.entry σ plan prog x es stop bl tb m hin hpre).bind fun st h ↦ ?_
  rcases h with h | ⟨c, L, hK, hrt, hS, hm, hplan, hprog, hstop, hH⟩
  · exact .done _ (.inr h)
  refine (head_run hP hh ho hpl hK hrt hS L x.2.1.steps c.pc st (by omega) hH).mono fun st' h' ↦ ?_
  rcases h' with ⟨hpc, hrsp, hpost⟩ | h'
  · subst hK hrt hS hm hplan hprog hstop
    exact .inl ⟨hpc, hrsp, hpost⟩
  · subst hplan hstop
    exact .inr (h'.imp And.left)

end

end ProverX64V3Clmul.Execute.WalkMem
