module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpRowOf
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): the loop's obligation

`jump_ok`: op `4` (`Jump`) meets `Loop.OpOk`, given the handler's callees' contracts (`Callees`) on
the callees' stack below the walk's frame, and the program's length as `JUMP` reads it
(`PlanLenLaw`, a law of the shared objects: at most `MAX_INDEX`, its word apart from the g-power
table). From the loop's `OpPre` and `OpModel`: the handler's precondition (`OpPre.toOp`), its op's
fields (`LoopKit.opAt_jump`), the frame's words (`JumpFrame`), what `ExecError::new` reads off the
rows' blocks (`readsOff`, from `SitesOk` and `errConsts`), the program's length (`planLen`), the
rows' blocks no constant (`regionsRo`); then the handler's contract (`jump_spec`), lifted by
`op_post_fp` (the handler writes `fp` at `124`) with the error exits' `ExitOk`. The model: a step
records one row, drains the pending counts and leaves the pc a `u32` (`jump_ok_eq`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (opTag)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan runOpS maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The program's length as `JUMP` reads it** (`ops.len()`, the program's word `16`, the bound
of `g_log_below(d, prog.len())`), a law of the shared objects `K.Shared` as `SharedLaws`' are: at
most `MAX_INDEX` (`GPow::find`'s bound), its word apart from the g-power table. -/
def PlanLenLaw (K : WalkKit GPow) (LK : LoopKit) : Prop :=
  ∀ d pl ga plan g ph, K.Shared d pl ga plan g → WalkMem.PlanAt LK.HintAt LK.OpAt d pl ph plan →
    plan.prog.size ≤ ProverAsm.Model.Hints.maxIndex ∧ Apart (ph.program + 16#64) 8 ga gpowBytes

/-- **The handler's callees' contracts**, under the run `E` with `S` bytes of stack: `ExecError::new`,
`{closure#17}` (`ReadKE`), the row's (`RowKit.Callees`), `GPow::find` on the stack below its
frame and the cache's insert (the inlined `g_log_below` copies'). -/
structure Callees [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop where
  errNew : ExecErrorNewE E rt S
  readK : ReadKE E rt S
  row : RowKit.Callees E Row.jumpT rt S
  find : FindE E rt S
  cacheInsert : CacheInsertE E rt S

end

public section

/-! ## The model -/

/-- **`Machine::row(t)`** records at most one row and drains the pending counts. -/
theorem row_facts (s : SegMem GPow) (t : Nat) :
    (∀ u, (s.row t).seg.rows u ≤ s.seg.rows u + 1) ∧ (s.row t).seg.pending = #[] ∧
      (s.row t).seg.nbump = 0 := by
  refine ⟨fun u ↦ ?_, rfl, rfl⟩
  simp only [SegMem.row, ProverAsm.Model.Segments.setAt]
  by_cases hu : u = t
  · subst hu
    simp
  · simp [hu]

/-- **A step of `Jump`**: the run's other fields kept, the pc advanced or a logarithm below the
program's length, at most one row recorded, the pending counts drained. -/
theorem jump_ok_eq {plan : Plan} {ks : Array KeccakState} {r r' : Run} {oc od of : Nat}
    {s s' : SegMem GPow} (h : runOpS (M := SegMem GPow) plan ks r (.jump oc od of) s =
      .ok ((r', ks), s')) :
    (r'.nextFree = r.nextFree ∧ r'.steps = r.steps ∧ r'.streams = r.streams ∧
      r'.bytecodeCount = r.bytecodeCount) ∧ (r'.pc = r.pc + 1 ∨ r'.pc < plan.prog.size) ∧
      (∀ t, s'.seg.rows t ≤ s.seg.rows t + 1) ∧ s'.seg.pending = #[] ∧ s'.seg.nbump = 0 := by
  rw [jump_step] at h
  split at h
  case isFalse => cases h
  rw [jumpRun_eq] at h
  rcases h1 : readK s (r.fp + oc) with e | ⟨cv, s1⟩
  · simp [h1] at h
  rcases h2 : readK s1 (r.fp + od) with e | ⟨dv, s2⟩
  · simp [h1, h2] at h
  rcases h3 : readK s2 (r.fp + of) with e | ⟨fv, s3⟩
  · simp [h1, h2, h3] at h
  simp only [h1, h2, h3, ProverAsm.Model.Execute.Except.ok_bind'] at h
  have hr3 : s3.seg.rows = s.seg.rows := by rw [readK_rows h3, readK_rows h2, readK_rows h1]
  obtain ⟨hrow, hpend, hnb⟩ := row_facts s3 4
  have hrow' : ∀ t, (s3.row 4).seg.rows t ≤ s.seg.rows t + 1 := fun t ↦ hr3 ▸ hrow t
  unfold branchE at h
  split at h
  case isFalse =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, .inl rfl, hrow', hpend, hnb⟩
  rw [takenE_eq] at h
  generalize hq1 : (s3.row 4).gLogBelow dv plan.prog.size = q1 at h
  obtain ⟨o1, s4⟩ := q1
  cases o1 with
  | none =>
    rw [gLogThen_none rfl] at h
    cases h
  | some e1 =>
    rw [gLogThen_some rfl] at h
    generalize hq2 : s4.gLogBelow fv maxCells = q2 at h
    obtain ⟨o2, s5⟩ := q2
    cases o2 with
    | none =>
      rw [gLogThen_none rfl] at h
      cases h
    | some e2 =>
      rw [gLogThen_some rfl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, -⟩, rfl⟩ := h
      have r4 := gLogBelow_rows (s := s3.row 4) (x := dv) (b := plan.prog.size)
      have p4 := gLogBelow_pending (s := s3.row 4) (x := dv) (b := plan.prog.size)
      have n4 := gLogBelow_nbump (s := s3.row 4) (x := dv) (b := plan.prog.size)
      have r5 := gLogBelow_rows (s := s4) (x := fv) (b := maxCells)
      have p5 := gLogBelow_pending (s := s4) (x := fv) (b := maxCells)
      have n5 := gLogBelow_nbump (s := s4) (x := fv) (b := maxCells)
      rw [hq1] at r4 p4 n4
      rw [hq2] at r5 p5 n5
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, .inr (SegWalk.gLogBelow_some_lt (h := hq1)), fun t ↦ ?_, ?_, ?_⟩
      · rw [r5, r4]
        exact hrow' t
      · rw [p5, p4, hpend]
      · rw [n5, n4, hnb]

/-! ## From the loop -/

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {s : LS} {m : MachineData}

/-- **What a call on the segment writes is among the loop's own regions** (`LS.ownRegions`). -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Loop.On.segW_own (h : On c s m) {q : BitVec 64}
    (hq : SegW c.sa s.h s.mem.seg c.pg c.n q) : InRegions (s.ownRegions c) q := by
  rcases hq with hin | ⟨r, hr, hin⟩ | hin
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)), hin⟩
  · exact ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩
  · obtain ⟨kc, hkc, -, hin⟩ := hin
    have hj : kc / pageCells < c.n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
    have hpg : (c.pg (kc / pageCells), cellBytes * pageCells) ∈ pageRegs c.pg c.n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
    have hpm : (c.pg (kc / pageCells), cellBytes * pageCells) ∈
        segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ hpg))))
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpg)))), inRange_of_off
      (h.on.held.disj.1 _ hpm) (o := cellBytes * (kc % pageCells)) (k := cellBytes) (by
        have := Nat.mod_lt kc (show 0 < pageCells by decide)
        simp only [cellBytes] at *; omega) hin⟩

/-- **What `ExecError::new` reads lies off the rows' blocks** (`ReadsOff`): the sites by
`SitesOk`, the strings by `errConsts`, both apart from the loop's regions. -/
theorem readsOff (h : On c s m) (q : BitVec 64) (sid : Nat) :
    ReadsOff (c.hctx s q sid m) (rowBlocks s.rs) := by
  have H := h.held
  have hrow : ∀ {p}, InRegions (rowBlocks s.rs) p → InRegions (s.regions c) p :=
    fun ⟨b, hb, hp⟩ ↦ ⟨b, List.mem_append_right _ (LS.rows_blocks hb), hp⟩
  refine ⟨⟨_, h.sites_foot q sid, fun p hp hr ↦ (H.sites.2 p hp).2.1 (hrow hr)⟩,
    fun r hr i hi hin ↦ ?_⟩
  obtain ⟨hnw, -, hap, -, -⟩ := H.errConsts.2 r hr
  obtain ⟨x, hx, hx'⟩ := hrow hin
  exact not_inRange_of_apart' hnw (H.disj.1 x hx) (hap x hx) (inRange_off0 hi) hx'

/-- **The program's length** (`PlanLen`) at an op handler's context: its word `PlanAt`'s, among
the shared reads (`planReads`), so apart from the loop's own regions, none of the runtime's,
`TABLE`'s or the callees' stack; at most `MAX_INDEX` and apart from the g-power table
(`PlanLenLaw`). -/
theorem planLen (h : On c s m) (PL : PlanLenLaw c.K c.LK) :
    PlanLen (c.opc s m) c.plan := by
  have H := h.held
  obtain ⟨hle, hga⟩ := PL _ _ _ _ _ _ H.shared H.plan
  have hL : lenAddr (c.opc s m) = c.ph.program + 16#64 := by
    show BitVec.ofNat 64 c.ph.program.toNat + 16#64 = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hnw16, hr16⟩ : NoWrap (c.ph.program + 8#64) 16 ∧
      ∀ j < 16, c.K.reads (c.ph.program + 8#64 + BitVec.ofNat 64 j) :=
    H.planReads _ (.inr (.inl rfl))
  have e : c.ph.program + 16#64 = c.ph.program + 8#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hnw : NoWrap (c.ph.program + 16#64) 8 := by
    unfold NoWrap at hnw16 ⊢
    rw [e, toNat_add_of_lt (by omega)]
    omega
  have hr : ∀ i < 8, c.K.reads (c.ph.program + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := hr16 (8 + i) (by omega)
    rwa [e, BitVec.add_assoc (c.ph.program + 8#64), ← BitVec.ofNat_add]
  -- Apart from the loop's own regions the shared reads miss.
  have hap : ∀ r ∈ c.loopRegs, Apart (c.ph.program + 16#64) 8 r.1 r.2 := fun r hrm ↦
    LoopEnv.apart_of_forall hnw (H.disj.1 r ((c.loopRegs_sublist s).subset hrm)) (by decide)
      (c.loopRegs_pos r hrm) fun j hj hin ↦ H.reads _ ⟨r, c.loopRegs_own s r hrm, hin⟩ (hr j hj)
  refine ⟨?_, hle, ?_, ⟨?_, ?_, ?_⟩, fun i hi ↦ ?_⟩
  · rw [hL]
    exact H.plan.opsLen
  · rw [hL]
    exact hnw
  · rw [hL]
    exact hap _ (List.mem_of_getElem? c.loopRegs_frame)
  · rw [hL]
    exact hap _ (List.mem_append_right _ List.mem_cons_self)
  · rw [hL]
    exact hga
  rw [hL]
  obtain ⟨ho, -, htb, hstk⟩ := H.readsOk _ (hr i hi)
  refine ⟨ho, fun hsc ↦ ?_, fun hw ↦ H.reads _ (h.segW_own hw) (hr i hi), htb,
    fun ⟨b, hb, hp⟩ ↦ H.reads _ ⟨b, List.mem_append_right _ (LS.rows_blocks hb), hp⟩ (hr i hi)⟩
  change scratchRet m (c.hS + 8) _ at hsc
  unfold scratchRet at hsc
  rw [h.rsp, show c.hS + 8 + 8 = c.hS + 16 by omega] at hsc
  exact hstk hsc

omit [Host] in
/-- **The program's length** is the run's to read, among the loop's shared reads. -/
theorem len_reads [Kraken.Labels] (h : On c s m) (hI : LoopIn E c s m) : Reads E (InRange (lenAddr (c.opc s m)) 8) := by
  obtain ⟨-, hr⟩ := h.held.planReads _ (.inr (.inl rfl))
  have hL : lenAddr (c.opc s m) = c.ph.program + 16#64 := by
    show BitVec.ofNat 64 c.ph.program.toNat + 16#64 = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine hI.at fun j hj ↦ ?_
  have := hr (8 + j) (by dsimp only; omega)
  rwa [hL, show c.ph.program + 16#64 = c.ph.program + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc (c.ph.program + 8#64),
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

/-- `Jump`'s frame writes but `fp`'s (`124`). -/
def fwRest : List (Nat × Nat) :=
  [(24, 8), (32, 8), (48, 8), (64, 8), (96, 8), (112, 8), (144, 4), (160, 8), (192, errBytes),
    (528, 32), (rowsOff 4, 32), (2456, 3 * faultBytes)]

omit [Host] in
/-- **`Jump`'s frame writes miss the loop's kept bytes but `fp`'s.** -/
theorem fw_keep (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64}
    (hw : fw (c.opc s m) p) (hk : KeepB c p) : InRange (c.slot 124) 4 p := by
  unfold fw frameW at hw
  rcases hw with hw | ⟨q, hq, hw⟩
  · exact (frameW_free (l := fwRest) (by decide) hnw (Or.inl hw) hk).elim
  by_cases hq4 : q = (124, 4)
  · subst hq4
    exact hw
  have hq' : q ∈ fwRest := by
    simp only [fwRest, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    tauto
  exact (frameW_free (l := fwRest) (by decide) hnw (Or.inr ⟨q, hq', hw⟩) hk).elim

/-- **`Jump`'s error exits** reach the walk's (10251). -/
theorem exits_ok (hE : E.Ok) (hpl : Placed code k) : ∀ e ∈ errExits, ExitOk E k e [] := by
  intro e he
  simp only [errExits, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact exit_9593 hE hpl
  · exact Arith.exits_ok hE hpl 9660 (by simp [Arith.errExits])
  · exact exit_10464 hE hpl
  · exact exit_10053 hE hpl
  · exact exit_9580 hE hpl

/-- **`Jump`'s op, frame words, row count and read-only data** from the loop's `OpPre` and `OpModel`. -/
theorem op_facts {oc od of : Nat} (P : Loop.OpPre c s (.jump oc od of) m) (M : OpModel s) :
    JumpAt (c.opc s m) oc od of ∧ JumpFrame (c.opc s m) ∧ s.mem.seg.rows 4 < 2 ^ 32 ∧ ∀ p, RoByte p → ¬ InRegions (rowBlocks s.rs) p := by
  have h := P.on
  obtain ⟨h1, h2, h3⟩ := c.LK.opAt_jump _ _ _ _ _ P.opBytes.2
  exact ⟨⟨h1.2, h2.2, h3.2⟩,
    ⟨⟨h.slot (w := (176, 8, (c.sa + 48#64).toNat)) (by simp [slotWords]),
      h.slot (w := (488, 8, (c.sa + 24#64).toNat)) (by simp [slotWords]),
      h.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords])⟩,
      h.slot (w := (496, 8, (c.sa + 192#64).toNat)) (by simp [slotWords])⟩,
    lt_of_le_of_lt (M.rows _) (lt_trans M.lim (by decide)),
    fun p hp ⟨b, hb, hpb⟩ ↦ h.held.regionsRo b (List.mem_append_right _ (LS.rows_blocks hb)) p hpb hp⟩

/-- **`Jump` from the loop**: at the handler's entry (directive 4782) in the loop's `OpPre` for
`.jump oc od of`, the op's state `OpModel`, the handler's callees' contracts on the callees' stack,
the program's length law: `OpPost`. -/
theorem jump_post (hR : E.Ok) (hF : E.Full) (hpl : Placed code k) {oc od of : Nat} (hC : Callees E c.rt c.hS) (hI : LoopIn E c s m) (hroom : Room E s.mem 6 64)
    (PL : PlanLenLaw c.K c.LK) (P : Loop.OpPre c s (.jump oc od of) m) (M : OpModel s) :
    Eventually E.tr (OpPost E c k s (.jump oc od of) m) ⟨m, Host.addrOf (k + 4782)⟩ := by
  have h := P.on
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  obtain ⟨hJ, hfr, hrows, hRo⟩ := op_facts P M
  have hRd : ReadsOff (c.opc s m).toHCtx (rowBlocks (c.opc s m).rs) :=
    readsOff h (opAddr c s.r.pc) 0
  have hS : Spec E k (c.opc s m) c.plan s.ks s.r oc od of :=
    jump_spec hpl hR hF (hI.octx hroom _ _) hI.cache (len_reads h hI) hC.errNew hC.readK hC.row hC.find hC.cacheInsert hRd (P.toOp M) (hroom.mono (by decide) (by decide)) hJ hfr
      (planLen h PL) M.pcNext hrows M.fit M.cnt_lt hRo rfl rfl
  refine hS.bindR fun st hst ↦
    op_post_fp (fw := fw (c.opc s m)) (exits := errExits) (sc := []) hR hI P
      (fun p hw hk ↦ fw_keep hnw hw hk) (by decide) (exits_ok hR hpl) (by decide) ?_
  rcases hst with ⟨hpc, r', s', hrun, hN⟩ | ⟨e, he, hpc, f, hrun, hE⟩ | hs
  · obtain ⟨hr', hpcB, hrows', hpend, hnb⟩ := jump_ok_eq hrun
    have hpcLt : r'.pc < 2 ^ 32 := by
      rcases hpcB with h1 | h1
      · rw [h1]
        exact M.pcNext
      · exact lt_trans h1 h.held.plan.fits
    exact .inl ⟨hpc, r', s', _, _, hrun, hN,
      opFields_of (by have := M.pcNext; omega) (lt_of_wordAt4 (P.toOp M).opLocals.fp32)
        (fun prog e he ↦ runOpE_jump c.plan prog s.ks s.r oc od of s.mem _ _ he)
        (fun ins hi ↦ by cases ins <;> first | exact ⟨rfl, rfl⟩ | exact False.elim hi) (by decide), hr', hpcLt, hrows', hpend, hnb⟩
  · exact .inr (.inl ⟨e, he, hpc, f, _, hrun, hE⟩)
  · exact .inr (.inr hs)

/-- **`Jump` meets the loop's obligation** (`OpOk`, op `4`), given the handler's callees'
contracts (`Callees`) on the callees' stack below the walk's frame and its return slot, and the
program's length law (`PlanLenLaw`). -/
theorem jump_ok {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hR : E.Ok) (hF : E.Full) (hC : Callees E rt (S - (walkFrame + 8))) (PL : PlanLenLaw K LK) : OpOk E K LK rt S 4 := by
  intro k hpl c s op m hIs htag P M hI hroom _
  obtain ⟨hK, hLK, hrt, hS⟩ := hIs
  have hC' : Callees E c.rt c.hS := by
    subst hrt hS
    exact hC
  have PL' : PlanLenLaw c.K c.LK := by
    subst hK hLK
    exact PL
  obtain ⟨oc, od, of, rfl⟩ : ∃ oc od of, op = .jump oc od of := by
    cases op with
    | jump oc od of => exact ⟨oc, od, of, rfl⟩
    | _ => simp only [opTag] at htag; omega
  exact jump_post hR hF hpl hC' hI hroom PL' P M

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Jump.jump_ok_eq
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Jump.readsOff
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Jump.planLen
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Jump.jump_ok

end ProverX64V3Clmul.Execute.SegWalk.Jump
