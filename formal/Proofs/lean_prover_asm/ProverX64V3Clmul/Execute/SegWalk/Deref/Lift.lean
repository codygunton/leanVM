module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpRowOf
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Count
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Plan
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the loop's obligation

`deref_ok`: op `3` (`Deref`) meets `Loop.OpOk`, given the handler's callees' contracts
(`Callees`) on the callees' stack below the walk's frame, and the program's length law
(`Jump.PlanLenLaw`: the pc is below the program's length, at most `MAX_INDEX`, so `pc + 2`, the
exponent the `Pc` mode writes, is a `u32`). From the loop's `OpPre` and `OpModel`: the handler's
precondition (`OpPre.toOp`), its op's fields (`LoopKit.opAt_deref`), the frame's words
(`DerefFrame`), room for three bumps (`OpModel.fit`), table `3`'s rows below `2^32`; then the
handler's contract (`deref_spec`), lifted by `op_post` with the error exits' `ExitOk`.

The model (`deref_ok_eq`): a step advances the pc, records one row and drains the pending counts.
Every part before the row keeps the rows: the read (`Arith.Reads.rows_read`), both `g_log_below`s
(`gLogBelow_rows`, each result generalized first), the mode's write (`writeOf_rows`: `deref_cell`,
`g_note`, `g_pow`, `put`), the bumps (`RowKit.bump_rows`).
-/

/-! ## `deref_cell`, `g_note` and `g_pow` keep the rows -/

namespace ProverAsm.Model.Segments.SegMem

open ProverAsm.Model.Hints (GPow)

variable {T : Type}

public section

/-- **One direction of `link` keeps the rows.** -/
theorem linkTo_rows (s : SegMem T) (x y : Nat) : (s.linkTo x y).seg.rows = s.seg.rows := by
  have hs : ((s.ensure x).slot x).2.seg.rows = s.seg.rows := slot_rows _ x
  unfold linkTo setSlot
  dsimp only
  split
  · split <;> exact hs
  · exact hs

/-- **`link` keeps the rows.** -/
theorem link_rows (s : SegMem T) (a b : Nat) : (s.link a b).seg.rows = s.seg.rows := by
  unfold link
  rw [linkTo_rows, linkTo_rows]

/-- **`deref_cell` keeps the rows**: an event, the two slots, then a `put` or a `link`. -/
theorem derefCell_rows (s : SegMem T) (a2 a3 : Nat) :
    (s.derefCell a2 a3).seg.rows = s.seg.rows := by
  have key : ∀ A : SegMem T, A.seg.rows = s.seg.rows →
      (let (c2, s) := A.slot a2
       let (c3, s) := s.slot a3
       if c2.state = ProverAsm.Model.Execute.CellState.written then s.put a3 c2.word
       else if c3.state = ProverAsm.Model.Execute.CellState.written then s.put a2 c3.word
       else s.link a2 a3).seg.rows = s.seg.rows := by
    intro A hA
    rcases h2 : A.slot a2 with ⟨c2, B⟩
    have hB : B.seg.rows = s.seg.rows := by rw [← hA, ← slot_rows A a2, h2]
    have hC : (B.slot a3).2.seg.rows = s.seg.rows := by rw [slot_rows, hB]
    dsimp only
    split
    · rw [put_rows, hC]
    · split
      · rw [put_rows, hC]
      · rw [link_rows, hC]
  exact key (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) (by split <;> rfl)

/-- **`g_note` keeps the rows.** -/
theorem gNote_rows (s : SegMem GPow) (k : Nat) : (s.gNote k).seg.rows = s.seg.rows := by
  unfold gNote
  split <;> rfl

/-- **`g_pow` keeps the rows.** -/
theorem gPow_rows (s : SegMem GPow) (k : Nat) : (s.gPow k).2.seg.rows = s.seg.rows := by
  unfold gPow
  split <;> rfl

end

end ProverAsm.Model.Segments.SegMem

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (opTag)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan Machine runOpS maxCells cellAt asBase)
open ProverAsm.Model.Execute.Except (ok_bind')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The handler's callees' contracts** under the run `ρ`, with `S` bytes of stack: `ExecError::new`, the bumps'
and the row's (`Bumps.BumpsCallees`), `GPow::find` and the cache's
insert (the inlined `g_log_below` copies'), the events' `grow_one`, `spread` (`put`'s), `link`
(`deref_cell`'s). -/
structure Callees [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop where
  errNew : ExecErrorNewE ρ rt S
  bumps : Bumps.BumpsCallees ρ rt S
  find : FindE ρ rt S
  cacheInsert : CacheInsertE ρ rt S
  event : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 rt S
  spread : SpreadE ρ rt S
  link : LinkE ρ rt S

end

public section

/-! ## The model -/

/-- **The mode's write keeps the rows.** -/
theorem writeOf_rows (mode : DerefMode) (pc fp : Nat) (s : SegMem GPow) (a2 a3 : Nat) :
    (writeOf mode pc fp s a2 a3).seg.rows = s.seg.rows := by
  cases mode
  · exact SegMem.derefCell_rows s a2 a3
  · simp only [writeOf, SegMem.put_rows, SegMem.gPow_rows, SegMem.gNote_rows]
  · simp only [writeOf, SegMem.put_rows, SegMem.gPow_rows, SegMem.gNote_rows]

/-- **`a2` keeps the rows** of the first `g_log_below`'s machine `q.2`: the second
`g_log_below`'s result generalized before its machine is used. -/
theorem a2Res_rows {q : Option Nat × SegMem GPow} {pAddr : K} {o2 : Nat} {p : E} {a2 : Nat}
    {s2 : SegMem GPow} (h : a2Res q pAddr o2 p = .ok (a2, s2)) : s2.seg.rows = q.2.seg.rows := by
  obtain ⟨o, s1⟩ := q
  have hg : ∀ {a : Nat} {s3 : SegMem GPow},
      gLogRes (Machine.gLogBelow s1 (pAddr * g ^ o2) maxCells) (.wildPointer p) = .ok (a, s3) →
      s3.seg.rows = s1.seg.rows := by
    intro a s3 h
    have hr := gLogBelow_rows s1 (pAddr * g ^ o2) maxCells
    rw [← gLogBelow_seg] at hr
    generalize hq : Machine.gLogBelow s1 (pAddr * g ^ o2) maxCells = q at h hr
    obtain ⟨_ | k, s4⟩ := q
    · cases h
    · simp only [gLogRes, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hr
  cases o with
  | none => exact hg h
  | some b =>
    unfold a2Res at h
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · exact hg h

/-- **A step of `Deref`**: the pc advanced, the run's other fields kept, at most one row
recorded, the pending counts drained. Both `g_log_below` results are generalized before their
machines are used. -/
theorem deref_ok_eq {plan : Plan} {ks : Array KeccakState} {r r' : Run} {o1 o2 o3 : Nat}
    {mode : DerefMode} {s s' : SegMem GPow}
    (h : runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) s = .ok ((r', ks), s')) :
    r' = { r with pc := r.pc + 1 } ∧ (∀ t, s'.seg.rows t ≤ s.seg.rows t + 1) ∧
      s'.seg.pending = #[] ∧ s'.seg.nbump = 0 := by
  rw [deref_step] at h
  rcases h1 : cellAt r.fp o1 with f | a1 <;> rw [h1] at h
  · cases h
  rw [ok_bind'] at h
  rcases hb : asBase (s.read a1).1 with _ | pAddr <;> rw [hb] at h
  · cases h
  dsimp only at h
  have r1 := gLogBelow_rows (s.read a1).2.2 pAddr maxCells
  generalize hq : (s.read a1).2.2.gLogBelow pAddr maxCells = q at h r1
  rcases h2 : a2Res q pAddr o2 (s.read a1).1 with f | ⟨a2, s2⟩ <;> rw [h2] at h
  · cases h
  rw [ok_bind', tailM_seg] at h
  rcases h3 : cellAt r.fp o3 with f | a3 <;> rw [h3] at h
  · cases h
  rw [ok_bind'] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, rfl⟩ := h
  have e : (((writeOf mode r.pc r.fp s2 a2 a3).bump a2).2.bump a3).2.seg.rows = s.seg.rows := by
    rw [RowKit.bump_rows, RowKit.bump_rows, writeOf_rows, a2Res_rows h2, r1,
      Arith.Reads.rows_read]
  obtain ⟨hrow, hpend, hnb⟩ := Jump.row_facts (((writeOf mode r.pc r.fp s2 a2 a3).bump a2).2.bump a3).2 3
  refine ⟨rfl, fun t ↦ ?_, hpend, hnb⟩
  have ht := hrow t
  rw [e] at ht
  exact ht

/-! ## From the loop -/

variable [Host] {ρ : RunCfg} {k : Nat} {c : Ctx} {s : LS} {m : MachineData}

/-- **`Deref`'s error exits** reach the walk's (10251). -/
theorem exits_ok (hR : ρ.Ok) (hpl : Placed code k) : ∀ e ∈ errExits, ExitOk ρ k e [] := by
  intro e he
  simp only [errExits, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Arith.exits_ok hR hpl 9660 (by simp [Arith.errExits])
  · exact Arith.exits_ok hR hpl 9884 (by simp [Arith.errExits])
  · exact exit_9580 hR hpl
  · exact exit_10190 hR hpl

/-- **`Deref` from the loop**: at the handler's entry (directive 4602) in the loop's `OpPre` for
`.deref o1 o2 o3 mode`, the op's state `OpModel`, the handler's callees' contracts on the callees'
stack, the program's length law: `OpPost`. -/
theorem deref_post (hR : ρ.Ok) (hF : ρ.Full) (hpl : Placed code k) {o1 o2 o3 : Nat} {mode : DerefMode}
    (hC : Callees ρ c.rt c.hS) (PL : Jump.PlanLenLaw c.K c.LK)
    (P : Loop.OpPre c s (.deref o1 o2 o3 mode) m) (M : OpModel s) (hI : LoopIn ρ c s m) (hroom : Room ρ s.mem 6 64) :
    Eventually ρ.tr (OpPost ρ c k s (.deref o1 o2 o3 mode) m)
      ⟨m, Host.addrOf (k + 4602)⟩ := by
  have h := P.on
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hD : DerefAt (c.opc s m) o1 o2 o3 mode := by
    obtain ⟨h0, h1, h2, h3⟩ := c.LK.opAt_deref _ _ _ _ _ _ P.opBytes.2
    exact ⟨h0.2.trans (by cases mode <;> rfl), h1.2, h2.2, h3.2⟩
  have hfr : DerefFrame (c.opc s m) :=
    ⟨⟨h.slot (w := (176, 8, (c.sa + 48#64).toNat)) (by simp [slotWords]),
      h.slot (w := (488, 8, (c.sa + 24#64).toNat)) (by simp [slotWords]),
      h.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords])⟩,
      h.slot (w := (496, 8, (c.sa + 192#64).toNat)) (by simp [slotWords])⟩
  have hrows : s.mem.seg.rows 3 < 2 ^ 32 :=
    lt_of_le_of_lt (M.rows _) (lt_trans M.lim (by decide))
  -- The pc is below the program's length, at most `MAX_INDEX = 2^30`.
  have hpc2 : s.r.pc + 2 < 2 ^ 32 := by
    have hle := (PL _ _ _ _ _ _ h.held.shared h.held.plan).1
    have hlt := P.pcLt
    unfold ProverAsm.Model.Hints.maxIndex at hle
    omega
  have hS : Spec ρ k (c.opc s m) c.plan s.ks s.r o1 o2 o3 mode :=
    deref_spec hR hF hpl (hI.octx hroom _ _) hI.cache hC.errNew hC.bumps hC.find hC.cacheInsert hC.event hC.spread hC.link
      (P.toOp M) hfr hD M.fit hpc2 hrows M.cnt_lt rfl rfl hroom
  refine hS.bindR fun st hst ↦
    op_post (fw := fw (c.opc s m)) (exits := errExits) (sc := []) hR hI P
      (fun p hw hk ↦ frameW_free (by decide) hnw hw hk) (by decide) (exits_ok hR hpl) (by decide) ?_
  rcases hst with ⟨hpc, r', s', a2, hrun, hN, hem⟩ | ⟨e, he, hpc, f, hrun, hE⟩ | hs
  · obtain ⟨rfl, hrows', hpend, hnb⟩ := deref_ok_eq hrun
    exact .inl ⟨hpc, _, s', _, _, hrun, hN,
      opFields_of (by have := M.pcNext; omega) (lt_of_wordAt4 (P.toOp M).opLocals.fp32) hem
        (fun ins hi ↦ by cases ins <;> first | exact ⟨rfl, rfl⟩ | exact False.elim hi) (by decide), ⟨rfl, rfl, rfl, rfl⟩, M.pcNext, hrows', hpend, hnb⟩
  · exact .inr (.inl ⟨e, he, hpc, f, _, hrun, hE⟩)
  · exact .inr (.inr hs)

/-- **`Deref` meets the loop's obligation** (`OpOk`, op `3`), given the handler's callees'
contracts (`Callees`) on the callees' stack below the walk's frame and its return slot, and the
program's length law (`Jump.PlanLenLaw`). -/
theorem deref_ok (hR : ρ.Ok) (hF : ρ.Full) {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hC : Callees ρ rt (S - (walkFrame + 8))) (PL : Jump.PlanLenLaw K LK) : OpOk ρ K LK rt S 3 := by
  intro k hpl c s op m hIs htag P M hI hroom _
  obtain ⟨hK, hLK, hrt, hS⟩ := hIs
  have hC' : Callees ρ c.rt c.hS := by
    subst hrt hS
    exact hC
  have PL' : Jump.PlanLenLaw c.K c.LK := by
    subst hK hLK
    exact PL
  obtain ⟨o1, o2, o3, mode, rfl⟩ : ∃ o1 o2 o3 mode, op = .deref o1 o2 o3 mode := by
    cases op with
    | deref o1 o2 o3 mode => exact ⟨o1, o2, o3, mode, rfl⟩
    | _ => simp only [opTag] at htag; omega
  exact deref_post hR hF hpl hC' PL' P M hI hroom

end

#guard_axioms ProverAsm.Model.Segments.SegMem.derefCell_rows
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.deref_ok_eq
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.deref_ok

end ProverX64V3Clmul.Execute.SegWalk.Deref
