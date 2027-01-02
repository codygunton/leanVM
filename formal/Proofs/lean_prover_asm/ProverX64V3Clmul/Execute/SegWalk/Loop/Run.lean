module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Loop.AccStep
public import ProverX64V3Clmul.Execute.SegWalk.Loop.RoomFit
public import ProverX64V3Clmul.Execute.SegWalk.Loop.PassRow
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Heavy

/-!
# `walk::<Segment>` meets its contract, from its pieces and its handlers

`walk_spec_of_pieces`: given the loop's own code (`Pieces`) and every handler's obligation
(`HandlerOk`), `walk::<Segment>` meets `SegWalkE`. The chain, as `walk::<Mem>`'s
(`WalkMem/Run.lean`):

- `hint_step`: a hint handler, from its entry to the next hint or the error exit (`HintOk`);
- `hints_run`: the hint loop, by induction on the hints left, to the dispatch or the error exit;
- `op_step`: an op handler, from its entry to the back edge or the error exit (`OpOk`);
- `head_run`: the loop, by induction on the steps left, from the head to the return;
- `walk_spec_of_pieces`: the prologue, then the loop.

Each handler's `Step` extends the run since the entry (`Acc.step`). The model's pass is
`segInterp`'s step (`step_ok`, `step_hintErr`, `step_opErr`): the hints keep the pc, `fp` and the
step count (`fold_regs`), an op the step count (`runOpS_steps`); a pass keeps the segment's own
ranges (`fold_grows`, `SegMem.grows_preserves`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan RHint Op Fault HintList walkHead maxSteps runHintS runOpS
  stepAtS walkStepM MachineM ResS PresS allocateS runArithS runHintS_pres runOpS_pres WalkState
  cellBumps three_le_cellBumps)
open ProverAsm.Model.Segments (SegMem SegOut Walk segInterp segPassRow reached toSegMem)
open ProverAsm.Model.Segments.SegMem (Grows grows_preserves gGrow_grows)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (hintTag opTag OpIns)

public section

/-! ## The model -/

section Regs
variable {M : Type} [ProverAsm.Model.Execute.Machine M]

/-- `r'` keeps `r`'s pc, `fp` and step count. -/
abbrev SameRegs (r r' : Run) : Prop :=
  r'.pc = r.pc ∧ r'.fp = r.fp ∧ r'.steps = r.steps ∧ r'.bytecodeCount = r.bytecodeCount

/-- One step of `regs`: a split, a pure, a throw, or a bind past a value it does not read. -/
local syntax "regs_step" : tactic

local macro_rules | `(tactic| regs_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ProverAsm.Model.Execute.ResS.pure ⟨rfl, rfl, rfl, rfl⟩
  | with_reducible exact ProverAsm.Model.Execute.ResS.pure rfl
  | with_reducible exact ProverAsm.Model.Execute.ResS.throw _
  | with_reducible refine ProverAsm.Model.Execute.ResS.bind (ProverAsm.Model.Execute.ResS.triv _) fun _ _ ↦ ?_)

theorem allocateS_regs (r : Run) (ptr size : Nat) :
    ResS (SameRegs r) (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; repeat' regs_step

/-- **A hint keeps the pc, `fp` and the step count.** -/
theorem runHintS_regs (r : Run) (h : RHint) (sid : Nat) :
    ResS (SameRegs r) (runHintS r h sid : MachineM M Run) := by
  unfold runHintS
  cases h <;> repeat' (first | exact allocateS_regs _ _ _ | regs_step)

theorem runArithS_steps (isXor : Bool) (r : Run) (a b c : Nat) :
    ResS (fun r' : Run ↦ r'.steps = r.steps) (runArithS isXor r a b c : MachineM M Run) := by
  unfold runArithS; repeat' regs_step

theorem runArithS_counts (isXor : Bool) (r : Run) (a b c : Nat) :
    ResS (fun r' : Run ↦ r'.bytecodeCount = r.bytecodeCount)
      (runArithS isXor r a b c : MachineM M Run) := by
  unfold runArithS; repeat' regs_step

/-- **An op keeps the bytecode counts.** -/
theorem runOpS_counts (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : Run × Array KeccakState ↦ x.1.bytecodeCount = r.bytecodeCount)
      (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  unfold runOpS
  cases op <;> dsimp only
  case xor => exact ResS.bind (runArithS_counts _ _ _ _ _) fun _ h ↦ ResS.pure h
  case mul => exact ResS.bind (runArithS_counts _ _ _ _ _) fun _ h ↦ ResS.pure h
  all_goals repeat' regs_step

/-- **An op keeps the step count.** -/
theorem runOpS_steps (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : Run × Array KeccakState ↦ x.1.steps = r.steps)
      (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  unfold runOpS
  cases op <;> dsimp only
  case xor => exact ResS.bind (runArithS_steps _ _ _ _ _) fun _ h ↦ ResS.pure h
  case mul => exact ResS.bind (runArithS_steps _ _ _ _ _) fun _ h ↦ ResS.pure h
  all_goals repeat' regs_step

end Regs

/-- **The hints keep the pc, `fp` and the step count.** -/
theorem fold_regs : ∀ (hs : List (RHint × Nat)) (r : Run) (s : SegMem GPow) {r' : Run}
    {s' : SegMem GPow}, hs.foldlM hintStepS r s = .ok (r', s') → SameRegs r r'
  | [], r, s, r', s', h => by
    simp only [List.foldlM_nil, MachineM.pure_apply] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | x :: hs, r, s, r', s', h => by
    rw [List.foldlM_cons, MachineM.bind_apply] at h
    cases hx : hintStepS r x s with
    | error e => rw [hx] at h; cases h
    | ok p =>
      rw [hx] at h
      obtain ⟨r1, s1⟩ := p
      have h1 := runHintS_regs r x.1 x.2 s r1 s1 hx
      have h2 := fold_regs hs r1 s1 h
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
        h2.2.2.2.trans h1.2.2.2⟩

theorem hintsUpTo_regs {hs : List (RHint × Nat)} {i : Nat} {r r' : Run} {s s' : SegMem GPow}
    (h : hintsUpTo hs i r s = .ok (r', s')) : SameRegs r r' :=
  fold_regs _ r s h

/-- **The hints keep the segment's own ranges** (and memory but for their cells). -/
theorem fold_grows {hs : List (RHint × Nat)} {r r' : Run} {s s' : SegMem GPow}
    (h : hs.foldlM hintStepS r s = .ok (r', s')) : Grows s s' :=
  PresS.foldlM (f := hintStepS) (fun b x ↦ runHintS_pres (grows_preserves s) b x.1 x.2) hs r s r'
    s' (Grows.refl s) h

theorem hintsUpTo_grows {hs : List (RHint × Nat)} {i : Nat} {r r' : Run} {s s' : SegMem GPow}
    (h : hintsUpTo hs i r s = .ok (r', s')) : Grows s s' :=
  fold_grows h

/-- The hints at a pc with a list are the list's. -/
theorem hintsAt_of {plan : Plan} {pc : Nat} {l : HintList} (h : plan.lists pc = some l) :
    plan.hintsAt pc = l.hints := by
  simp only [Plan.hintsAt, h]

theorem gGrow_rows (s : SegMem GPow) (k : Nat) : (s.gGrow k).seg.rows = s.seg.rows := by
  unfold SegMem.gGrow; split <;> rfl

theorem gGrow_pending (s : SegMem GPow) (k : Nat) : (s.gGrow k).seg.pending = s.seg.pending := by
  unfold SegMem.gGrow; split <;> rfl

theorem gGrow_nbump (s : SegMem GPow) (k : Nat) : (s.gGrow k).seg.nbump = s.seg.nbump := by
  unfold SegMem.gGrow; split <;> rfl

/-- `stepAtS` on the segment's machine, the hints run to `(r1, m1)`: the op from `opFrom`. -/
theorem stepAtS_ok {plan : Plan} {ks : Array KeccakState} {r r1 : Run} {m m1 : SegMem GPow}
    (hf : (plan.hintsAt r.pc).foldlM hintStepS r m = .ok (r1, m1)) :
    stepAtS (M := SegMem GPow) plan ks r m =
      runOpS plan ks (opFrom m1 r1).2 plan.prog[r1.pc]! (opFrom m1 r1).1 := by
  unfold stepAtS
  simp only [MachineM.bind_apply]
  erw [hf]
  simp only [Except.bind, ProverAsm.Model.Execute.Machine.gGrowS]
  rfl

/-- `stepAtS` on the segment's machine, a hint failing. -/
theorem stepAtS_hintErr {plan : Plan} {ks : Array KeccakState} {r : Run} {m : SegMem GPow}
    {f : Fault} (hf : (plan.hintsAt r.pc).foldlM hintStepS r m = .error f) :
    stepAtS (M := SegMem GPow) plan ks r m = .error f := by
  unfold stepAtS
  simp only [MachineM.bind_apply]
  erw [hf]
  rfl

/-- `walkStepM`'s checks pass. -/
theorem walkStepM_checks {m : SegMem GPow} {r : Run} (hlim : r.steps < maxSteps)
    (hab : m.seg.abandoned = false) :
    ¬ (maxSteps ≤ r.steps ∨ ProverAsm.Model.Execute.Machine.abandoned m = true) := by
  rintro (h | h)
  · omega
  · change m.seg.abandoned = true at h
    rw [hab] at h; cases h

section Step
variable {plan : Plan} {a : Start} {s0 : LS}

/-- **A pass of the model** from the loop's state `s0`: the hints to `(r1, m1)`, the op from
`opFrom` to `(r', ks', m')`, the step counted. -/
theorem step_ok (hlim : s0.r.steps < maxSteps) (hab : s0.mem.seg.abandoned = false)
    {r1 : Run} {m1 : SegMem GPow}
    (hf : (plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .ok (r1, m1))
    {r' : Run} {ks' : Array KeccakState} {m' : SegMem GPow}
    (hop : runOpS plan s0.ks (opFrom m1 r1).2 plan.prog[r1.pc]! (opFrom m1 r1).1 =
      .ok ((r', ks'), m')) :
    (segInterp plan).step (xOf a s0) =
      .ok ((m'.mem, a.x0.1.2), ({ r' with steps := s0.r.steps + 1 }, m'.seg, ks')) := by
  have hst : stepAtS (M := SegMem GPow) plan s0.ks s0.r s0.mem = .ok ((r', ks'), m') := by
    rw [stepAtS_ok hf]; exact hop
  change Except.map _ (walkStepM plan s0.ks s0.mem s0.r) = _
  unfold walkStepM
  split
  · exact absurd ‹_› (walkStepM_checks hlim hab)
  · rw [hst]; rfl

/-- **A failing hint fails the pass.** -/
theorem step_hintErr (hlim : s0.r.steps < maxSteps) (hab : s0.mem.seg.abandoned = false)
    {f : Fault} (hf : (plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .error f) :
    (segInterp plan).step (xOf a s0) = .error ⟨s0.r.pc, f⟩ := by
  have hst : stepAtS (M := SegMem GPow) plan s0.ks s0.r s0.mem = .error f := stepAtS_hintErr hf
  change Except.map _ (walkStepM plan s0.ks s0.mem s0.r) = _
  unfold walkStepM
  split
  · exact absurd ‹_› (walkStepM_checks hlim hab)
  · rw [hst]; rfl

/-- **A failing op fails the pass.** -/
theorem step_opErr (hlim : s0.r.steps < maxSteps) (hab : s0.mem.seg.abandoned = false)
    {r1 : Run} {m1 : SegMem GPow}
    (hf : (plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .ok (r1, m1)) {f : Fault}
    (hop : runOpS plan s0.ks (opFrom m1 r1).2 plan.prog[r1.pc]! (opFrom m1 r1).1 = .error f) :
    (segInterp plan).step (xOf a s0) = .error ⟨s0.r.pc, f⟩ := by
  have hst : stepAtS (M := SegMem GPow) plan s0.ks s0.r s0.mem = .error f := by
    rw [stepAtS_ok hf]; exact hop
  change Except.map _ (walkStepM plan s0.ks s0.mem s0.r) = _
  unfold walkStepM
  split
  · exact absurd ‹_› (walkStepM_checks hlim hab)
  · rw [hst]; rfl

end Step

section Pass
variable {c : Ctx} {a : Start} {s0 : LS}

/-- A pass to `y`: the model's walk from `y` is one from the start. -/
theorem Pass.rel_next (pass : Pass c a s0) {y : WalkState GPow × SegOut}
    (hy : (segInterp c.plan).step (xOf a s0) = .ok y) :
    ProverAsm.Model.Segments.Reaches (segInterp c.plan) a.x0 y ∧ ∀ r, Walk (segInterp c.plan) c.stop y r → Walk (segInterp c.plan) c.stop a.x0 r :=
  ⟨pass.rel.1.trans (.step pass.head hy (.refl _)), fun r h ↦ pass.rel.2 r (Walk.next pass.head pass.notReached hy h)⟩

/-- A failed pass: the model's walk from the start fails. -/
theorem Pass.walk_err (pass : Pass c a s0) {e : ProverAsm.Model.Execute.ExecError}
    (hy : (segInterp c.plan).step (xOf a s0) = .error e) :
    Walk (segInterp c.plan) c.stop a.x0 (.error e) :=
  pass.rel.2 _ (Walk.fail pass.head pass.notReached hy)

/-- **The room at the head of a pass**: for its hints' looks and its instruction, and the Keccak steps' list is short, if the run needs it. -/
theorem Pass.roomAt [Kraken.Labels] {E : RunCfg} (pass : Pass c a s0) (hCI : CallIn E c a) :
    Room E s0.mem (c.plan.readsAt s0.r.pc + 6) 64 ∧ (AnyStop E ∨ s0.ks.size ≤ maxSteps) :=
  ⟨hCI.room.imp_right fun h ↦ (h _ pass.rel.1 pass.head pass.lim).1, hCI.room.imp_right fun h ↦ (h _ pass.rel.1 pass.head pass.lim).2⟩

/-- **A list of hints uses the room of its looks.** -/
theorem hints_room : ∀ (l : List (RHint × Nat)) {r r1 : Run} {s s1 : SegMem GPow} {n k : Nat},
    ProverAsm.Model.Segments.RoomIn s (n + (l.map fun x ↦ x.1.reads).sum) k → l.foldlM hintStepS r s = .ok (r1, s1) →
    ProverAsm.Model.Segments.RoomIn s1 n k
  | [], _, _, _, _, _, _, h, hr => by
    rw [List.foldlM_nil] at hr
    change Except.ok (_, _) = _ at hr
    cases hr
    exact h
  | x :: l, r, _, s, _, n, k, h, hr => by
    rw [List.foldlM_cons, MachineM.bind_apply] at hr
    cases hx : hintStepS r x s with
    | error f => rw [hx] at hr; cases hr
    | ok p =>
      rw [hx] at hr
      have h' : ProverAsm.Model.Segments.RoomIn s (n + (l.map fun x ↦ x.1.reads).sum + x.1.reads) k :=
        h.mono (by rw [List.map_cons, List.sum_cons]; omega) (Nat.le_refl _)
      exact hints_room l (h'.hint (r₁ := p.1) (t := p.2) hx) hr

/-- **The room at the `i`th hint of a list**, the hints before it run. -/
theorem hint_room {l : List (RHint × Nat)} {i : Nat} (hi : i < l.length) {r r1 : Run} {s s1 : SegMem GPow} {k : Nat}
    (h : ProverAsm.Model.Segments.RoomIn s ((l.map fun x ↦ x.1.reads).sum + 6) k) (hup : hintsUpTo l i r s = .ok (r1, s1)) :
    ProverAsm.Model.Segments.RoomIn s1 (l[i].1.reads + 6) k := by
  refine hints_room (l.take i) (h.mono ?_ (Nat.le_refl _)) hup
  have e : l.take i ++ l[i] :: l.drop (i + 1) = l := by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have e := congrArg (fun l ↦ (List.map (fun x : RHint × Nat ↦ x.1.reads) l).sum) e
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at e
  omega

end Pass

/-! ## The frame's locals across a handler -/

theorem wordAt_keep {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hk : ∀ p, InRange a n p → d'.get? p = d.get? p) : WordAt d' a n v :=
  h.of_agree fun _ hi ↦ hk _ (inRange_of_lt a hi)

section
variable {c : Ctx} {hl : Bool} {m m' : MachineData}

theorem IterLocals.keep {pc fp : Nat} (h : IterLocals c pc fp m.dmem) (hk : KeepsLocals c hl m m') :
    IterLocals c pc fp m'.dmem := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold KeepsLocals iterBytes at hk
  exact ⟨wordAt_keep h1 fun p hp ↦ hk p (.inr (.inl (.inl hp))),
    wordAt_keep h2 fun p hp ↦ hk p (.inr (.inl (.inr (.inl hp)))),
    wordAt_keep h3 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inl hp))))),
    wordAt_keep h4 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inl hp)))))),
    wordAt_keep h5 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inl hp))))))),
    wordAt_keep h6 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))),
    wordAt_keep h7 fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))⟩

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

theorem hintTag_lt (h : RHint) : hintTag h < 16 := by cases h <;> simp [hintTag]

theorem opTag_lt (op : Op) : opTag op < 6 := by cases op <;> simp [opTag]

/-- A machine state at the pc it names. -/
theorem state_eta {st : MachineState} {pc : Int64} (h : st.pc = pc) : st = ⟨st.data, pc⟩ := by
  cases st; simp only at h; subst h; rfl

section
variable [Kraken.Labels] {c : Ctx} {a : Start} {s s' : LS} {eb : List Region} {m m' : MachineData}

/-- **An error off the blocks of `TABLE` built since the entry**: a step from `s` whose error
blocks `eb` are none of `TABLE`'s new ones in the step are none of those built since the entry
(`a.tb0`): a table built before the step is live, mapped and off the step's old blocks, while a
block the step hands out was the runtime's, unmapped or an old block's. -/
theorem eb_offTable (hon : On c s m) (hstp : Step c s s' eb m m')
    (heb : ∀ b ∈ eb, b ∉ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb) :
    ∀ b ∈ eb, b ∉ s'.h.blocks ++ s'.blocks ++ tableNew a.tb0 s'.tb := by
  intro b hb hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact heb b hb (List.mem_append_left _ h1)
  cases hs : s.tb with
  | none =>
    refine heb b hb (List.mem_append_right _ ?_)
    rw [hs]
    cases ha : a.tb0 <;> cases hs' : s'.tb <;> simp_all [tableNew]
  | some h0 =>
    have hs' : s'.tb = some h0 := hstp.table (by rw [hs]; rfl) |>.trans hs
    have hbh : b ∈ h0.blocks ProverAsm.Model.Hints.babyTable := by
      rw [hs'] at h2; cases ha : a.tb0 <;> simp_all [tableNew]
    have hT := hon.on.held.table
    rw [hs] at hT
    obtain ⟨-, -, -, -, -, hG, -, hlive, -⟩ := hT
    have hpos : 0 < b.2 := SegWalk.tableBlocks_pos hG b hbh
    obtain ⟨hbl, hmap, hnw⟩ := hlive b hbh
    -- the old blocks are apart from the table's
    have hapart : ∀ r ∈ s.h.blocks ++ s.blocks, NoWrap r.1 r.2 ∧ Apart r.1 r.2 b.1 b.2 := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · have hr' : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g :=
          List.mem_append_left _ (List.mem_append_right _ hr)
        exact ⟨hon.on.held.disj.1 r hr', (hon.on.held.offTable r hr').2 h0 hs b hbh⟩
      · have hr' : r ∈ c.fixedRegs ++ s.blocks := List.mem_append_right _ hr
        exact ⟨hon.held.disj.1 r (List.mem_append_right _ hr), (hon.held.offTable r hr').2 h0 hs b hbh⟩
    have hin0 : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := ProverX64V3Clmul.Hints.inRange_off0 hpos
    rcases hstp.handed b (List.mem_append_right _ hb) with hold | hH
    · obtain ⟨-, hap⟩ := hapart b hold
      unfold Apart at hap; omega
    · rcases (hH.2.2 0 hpos).1 with hown | hnone | hG'
      · exact hon.on.rt.2.2.1.1 b hbl 0 hpos hown
      · exact KeccakGkr.not_isNone_of_isSome (hmap 0 hpos) hnone
      · obtain ⟨r, hr, hin⟩ : InRegions (s.h.blocks ++ s.blocks) (b.1 + BitVec.ofNat 64 0) := by
          rcases hG' with ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩
          · exact ⟨r, List.mem_append_left _ hr, hin⟩
          · exact ⟨r, List.mem_append_right _ hr, hin⟩
        obtain ⟨hnwr, hap⟩ := hapart r hr
        exact KeccakGkr.not_inRange_of_apart' hnwr hnw hap hin hin0

end

section
variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime}
  {S : Nat}

/-- **The model at a hint handler's entry**: the cache is sound, and the segment has room for what the hint and an op add. -/
theorem hint_model (hCI : CallIn E c a) {s0 s : LS} {l : HintList} {i : Nat} (hi : i < l.hints.length) (pass : Pass c a s0) (hl : c.plan.lists s0.r.pc = some l)
    (hup : hintsUpTo l.hints i s0.r s0.mem = .ok (s.r, s.mem)) : MemOk a s.r s.mem ∧ Room E s.mem (l.hints[i].1.reads + 6) 64 :=
  ⟨pass.mem.hints hup, (pass.roomAt hCI).1.imp_right fun hr ↦ by
    have hr' : ProverAsm.Model.Segments.RoomIn s0.mem ((l.hints.map fun x ↦ x.1.reads).sum + 6) 64 := by
      rw [← hintsAt_of hl]; exact hr
    exact hint_room hi hr' hup⟩

/-- **A hint handler**: from its entry, the next hint or the error exit. -/
theorem hint_step (hok : ∀ t : Fin 16, HintOk E K LK rt S t) (hpl : Placed SegmentsSegment.code k)
    (hc : c.Is K LK rt S) (hCI : CallIn E c a) {s0 : LS} {i : Nat} {st : MachineState} (hH : HintSt k c a s0 i st) :
    Eventually E.tr
      (fun st ↦ NextSt k c a s0 i st ∨ ErrSt k c a st ∨ E.Stp st) st := by
  obtain ⟨s, l, h, sid, hi, pass, hl, hh, hup, hks, hrows, pre, acc, hpc⟩ := hH
  rw [state_eta hpc]
  have hown : s.mem.seg.own = a.x0.2.2.1.own := (hintsUpTo_grows hup).1.trans pass.own
  have hregs := hintsUpTo_regs hup
  obtain ⟨hM, hroom⟩ := hint_model hCI hi pass hl hup
  rw [hh] at hroom
  refine (hok ⟨hintTag h, hintTag_lt h⟩ k hpl c s i l.hints.length _ _ h sid st.data hc rfl
    pre (hCI.loopIn pre.on acc.toAcc hM) hroom).monoR fun st' hpost ↦ ?_
  rcases hpost with ⟨hkeep, ⟨hpc', s', hon', hstp, hrun, hks', hrows', hold⟩ |
    ⟨hpc', s', eb, f, hon', hstp, herr, heb, hrun, hownE⟩⟩ | hstop
  · refine .inl ⟨hpc', s', l, hi, pass, hl, ?_, hks'.trans hks,
      ⟨hrows'.1.trans hrows.1, hrows'.2.1.trans hrows.2.1, hrows'.2.2.trans hrows.2.2⟩, hon',
      acc.step pre.on hown hstp hold hon' hrows'.1, ?_, pre.loop.keep hkeep⟩
    · rw [hintsUpTo_succ hi hup, hh]
      exact hrun
    · have := pre.iter.keep hkeep
      rwa [hregs.1, hregs.2.1] at this
  · refine .inr (.inl ⟨hpc', s', eb, hon', acc.toAcc.step pre.on hown hstp, herr, ?_,
      eb_offTable pre.on hstp heb, hownE.trans hown⟩)
    have hf : (c.plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .error f := by
      rw [hintsAt_of hl]
      refine hints_error hi hup ?_
      rw [hh]
      exact hrun
    exact ⟨_, pass.walk_err (step_hintErr pass.lim pass.notAbandoned hf)⟩
  · exact .inr (.inr hstop)

/-- **The hint loop**, by induction on the hints left: the dispatch or the error exit. -/
theorem hints_run (hP : Pieces E K LK rt S k) (hok : ∀ t : Fin 16, HintOk E K LK rt S t)
    (hpl : Placed SegmentsSegment.code k) (hc : c.Is K LK rt S) (hCI : CallIn E c a) {s0 : LS} :
    ∀ f i st, (c.plan.hintsAt s0.r.pc).length ≤ i + f → TopSt k c a s0 i st →
      Eventually E.tr
        (fun st ↦ DispSt k c a s0 st ∨ ErrSt k c a st ∨ E.Stp st) st := by
  intro f
  induction f with
  | zero =>
    intro i st hf hH
    obtain ⟨-, -, l, hi, -, hl, -⟩ := hH
    rw [hintsAt_of hl] at hf
    omega
  | succ f ih =>
    intro i st hf hH
    refine (hP.top c a s0 i st hc hCI hH).bindR fun st0 h0 ↦ ?_
    rcases h0 with h0 | h0
    · refine (hint_step hok hpl hc hCI h0).bindR fun st1 h1 ↦ ?_
      rcases h1 with h1 | h1 | h1
      · refine (hP.next c a s0 i st1 hc hCI h1).bindR fun st2 h2 ↦ ?_
        rcases h2 with h2 | h2 | h2
        · exact ih (i + 1) st2 (by omega) h2
        · exact .done _ (.inl h2)
        · exact .done _ (.inr (.inr h2))
      · exact .done _ (.inr (.inl h1))
      · exact .done _ (.inr (.inr h1))
    · exact .done _ (.inr (.inr h0))

/-- **The model at an op handler's entry**: after the pass's hints and the cover of the powers, the op's model state (`OpModel`), and room for what it adds. -/
theorem op_model (hCI : CallIn E c a) {s0 s : LS} {m1 : SegMem GPow} {r1 : Run} (pass : Pass c a s0) (hf : (c.plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .ok (r1, m1))
    (hr1 : m1.seg.rows = s0.mem.seg.rows) (hp1 : m1.seg.pending = s0.mem.seg.pending) (hn1 : m1.seg.nbump = s0.mem.seg.nbump) (hfrom : (s.mem, s.r) = opFrom m1 r1) (hks : s.ks = s0.ks)
    (hpc : s.r.pc + 1 < 2 ^ 32) :
    MemOk a s.r s.mem ∧ CountsFit (cellBumps * (maxSteps - (s0.r.steps + 1)) + cellBumps) s.mem ∧ OpModel s ∧ Room E s.mem 6 64 ∧ (AnyStop E ∨ s.ks.size ≤ maxSteps) ∧
      ∀ i, s.r.bytecodeCount i ≤ s0.r.steps + 1 := by
  have hm0 : s.mem = (opFrom m1 r1).1 := (Prod.mk.inj hfrom).1
  have hm : s.mem = m1.gGrow (max (r1.pc + 2) r1.fp) := hm0
  have hr : s.r = (opFrom m1 r1).2 := (Prod.mk.inj hfrom).2
  have hregs := fold_regs _ _ _ hf
  have hsteps : s.r.steps = s0.r.steps := by rw [hr]; exact hregs.2.2.1
  have hM : MemOk a s.r s.mem := by
    rw [hm, hr]
    exact ((pass.mem.hints hf).gGrow _).withRun rfl
  have hcounts : ∀ i, s.r.bytecodeCount i ≤ s0.r.steps + 1 := fun i ↦ by
    rw [hr]
    show (if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i) ≤ _
    have := pass.counts i
    rw [← hregs.2.2.2] at this
    split <;> omega
  have hrows : ∀ t, s.mem.seg.rows t ≤ s.r.steps := fun t ↦ by
    rw [hm, gGrow_rows, hr1, hsteps]; exact pass.rows t
  -- The hints and the g-power cover raise no count: the pass's room, `cellBumps` per step left.
  have hlim := pass.lim
  have hroom : CountsFit (cellBumps * (maxSteps - (s0.r.steps + 1)) + cellBumps) s.mem := by
    have h := pass.room.of_grow0
      (((hintsFold_grow _ s0.r) s0.mem r1 m1 hf).trans (grow_gGrow m1 (max (r1.pc + 2) r1.fp)))
    have hstep : cellBumps * (maxSteps - (s0.r.steps + 1)) + cellBumps =
        cellBumps * (maxSteps - s0.r.steps) := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hm, hstep]
    exact h
  have hmodel : OpModel s :=
    ⟨hsteps ▸ pass.lim, hrows, by
      rw [Drained, hm, gGrow_pending, gGrow_nbump, hp1, hn1]; exact pass.drained,
      hroom.mono (by have := three_le_cellBumps; omega), hsteps ▸ hcounts _,
      hpc,
      hroom.mono (Nat.le_add_left _ _)⟩
  have hroomE : Room E s.mem 6 64 := (pass.roomAt hCI).1.imp_right fun hr ↦ by
    have h1 : ProverAsm.Model.Segments.RoomIn m1 6 64 := hints_room _ (hr.mono (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_refl _)) hf
    rw [hm]
    refine h1.uses (n := 6) (k := 0) (r := 64) (j := 0) ?_
    unfold SegMem.gGrow
    split
    · exact .refl _
    · exact .abandon _
  have hlanes : AnyStop E ∨ s.ks.size ≤ maxSteps := hks ▸ (pass.roomAt hCI).2
  exact ⟨hM, hroom, hmodel, hroomE, hlanes, hcounts⟩

/-- **An op handler**: from its entry, the back edge or the error exit. -/
theorem op_step (hok : ∀ t : Fin 6, OpOk E K LK rt S t) (hpl : Placed SegmentsSegment.code k)
    (hc : c.Is K LK rt S) (hCI : CallIn E c a) {s0 : LS} {st : MachineState} (hO : OpSt k c a s0 st) :
    Eventually E.tr (fun st ↦ BackSt k c a s0 st ∨ ErrSt k c a st ∨ E.Stp st) st := by
  obtain ⟨s, m1, r1, op, pass, hf, hr1, hp1, hn1, hop, hfrom, hks, pre, acc, hpc⟩ := hO
  rw [state_eta hpc]
  have hm0 : s.mem = (opFrom m1 r1).1 := (Prod.mk.inj hfrom).1
  have hm : s.mem = m1.gGrow (max (r1.pc + 2) r1.fp) := hm0
  have hr : s.r = (opFrom m1 r1).2 := (Prod.mk.inj hfrom).2
  have hregs := fold_regs _ _ _ hf
  have hsteps : s.r.steps = s0.r.steps := by rw [hr]; exact hregs.2.2.1
  have hown : s.mem.seg.own = a.x0.2.2.1.own := by
    rw [hm]; exact (gGrow_grows m1 _).1.trans ((fold_grows hf).1.trans pass.own)
  obtain ⟨hM, hroom, hmodel, hroomE, hlanes, hcounts⟩ := op_model hCI pass hf hr1 hp1 hn1 hfrom hks (by have := pre.on.held.plan.fits; have := pre.pcLt; omega)
  have hrun_eq : ∀ x, runOpS c.plan s.ks s.r op s.mem = x →
      runOpS c.plan s0.ks (opFrom m1 r1).2 c.plan.prog[r1.pc]! (opFrom m1 r1).1 = x := by
    intro x hx
    rw [hop, ← hks, ← hr, ← hm0]
    exact hx
  refine (hok ⟨opTag op, opTag_lt op⟩ k hpl c s op st.data hc rfl pre hmodel (hCI.loopIn pre.on acc.toAcc hM) hroomE hlanes).monoR
    fun st' hpost ↦ ?_
  rcases hpost with ⟨-, ⟨hpc', s', hon', hstp, hrun, hrows', hrbp, hpclt, hfplt, hrow⟩ |
    ⟨hpc', s', eb, f, hon', hstp, herr, heb, hrun, hownE⟩⟩ | hstop
  · have hy := step_ok (a := a) pass.lim pass.notAbandoned hf (hrun_eq _ hrun)
    have hs' : s'.r.steps = s0.r.steps :=
      (runOpS_steps c.plan s.ks s.r op s.mem _ _ hrun).trans hsteps
    have hown' : s'.mem.seg.own = a.x0.2.2.1.own :=
      (runOpS_pres (grows_preserves s.mem) c.plan s.ks s.r op s.mem _ _ (Grows.refl _) hrun).1.trans
        hown
    -- The pass's row: its op's emit, the counts and the bytecode counts of the pass's first state.
    have hmid : RowsMid c a { s' with r := { s'.r with steps := s0.r.steps + 1 } } s'
        st'.data.dmem := by
      intro prog hi
      obtain ⟨l, hl, hh⟩ := acc.rows prog hi
      have hy' : (segInterp c.plan).step (xOf a s0) =
          .ok (xOf a { s' with r := { s'.r with steps := s0.r.steps + 1 } }) := hy
      refine ⟨l ++ [segPassRow c.plan prog (xOf a s0)], fun l' h' ↦ ?_, hh.push ?_⟩
      · rw [List.append_assoc]
        exact hl _ (.next pass.head pass.notReached hy' h')
      obtain ⟨e, he⟩ := runOpE_of_S hrun prog
      obtain ⟨hepc, -, heins⟩ := runOpE_base c.plan prog s.ks s.r op s.mem _ _ he
      have hsr : s.r.pc = s0.r.pc := by rw [hr]; exact hregs.1
      have hpe : (segPassRow c.plan prog (xOf a s0)).emit = e :=
        passEmit_eq (ks := s0.ks) pass.lim pass.notAbandoned hf (by
          rw [hop, ← hks, ← hr, ← hm0]; exact he)
      have hins : OpIns op e.ins := by
        have h1 := pre.pcLt
        have h2 := hi s.r.pc h1
        have h3 : c.plan.prog[s.r.pc] = op := Option.some.inj ((Array.getElem?_eq_getElem h1).symm.trans
          pre.isOp)
        rw [h3] at h2
        rw [heins]
        exact h2
      have hnew := hrow prog e hins he
      have hcnt : ProverAsm.Model.Segments.segCnt s.mem = ProverAsm.Model.Segments.segCnt s0.mem := by
        rw [hm]
        exact ((hintsFold_grow _ s0.r s0.mem r1 m1 hf).trans
          (grow_gGrow m1 (max (r1.pc + 2) r1.fp))).segCnt
      have hbc : s.r.bytecodeCount s.r.pc - 1 = s0.r.bytecodeCount e.pc.toNat := by
        have h1 : e.pc.toNat = s.r.pc := by
          rw [hepc]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le pre.pcLt pre.on.held.plan.fits.le)
        rw [h1, hr]
        show (if r1.pc = r1.pc then r1.bytecodeCount r1.pc + 1 else _) - 1 = _
        rw [ite_eq_left rfl, Nat.add_sub_cancel, hregs.2.2.2]
        rfl
      rw [hcnt, hbc] at hnew
      unfold passFields
      rw [hpe]
      exact hnew
    refine .inl ⟨hpc', s', pass, pass.rel_next hy, hon',
      ⟨acc.toAcc.step pre.on hown hstp, hmid, fun n hn ↦ hstp.taken.2.2.2.trans (acc.pcs n hn)⟩, hs', hrbp,
      hpclt, hfplt, fun t ↦ ?_, hrows'.2, hown', hM.op hrun, fun i ↦ ?_,
      hroom.of_grow (runOpS_grow c.plan s.ks s.r op s.mem _ _ hrun)⟩
    swap
    · rw [runOpS_counts c.plan s.ks s.r op s.mem _ _ hrun]; exact hcounts i
    have := hrows'.1 t
    have := hmodel.rows t
    omega
  · exact .inr (.inl ⟨hpc', s', eb, hon', acc.toAcc.step pre.on hown hstp, herr,
      ⟨_, pass.walk_err (step_opErr pass.lim pass.notAbandoned hf (hrun_eq _ hrun))⟩,
      eb_offTable pre.on hstp heb, hownE.trans hown⟩)
  · exact .inr (.inr hstop)

/-- **The loop**, by induction on the steps left: from the head, the return. -/
theorem head_run (hP : Pieces E K LK rt S k) (hh : ∀ t : Fin 16, HintOk E K LK rt S t)
    (ho : ∀ t : Fin 6, OpOk E K LK rt S t) (hpl : Placed SegmentsSegment.code k)
    (hc : c.Is K LK rt S) (hCI : CallIn E c a) :
    ∀ f n st, maxSteps ≤ n + f → HeadSt k c a n st →
      Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st := by
  intro f
  induction f with
  | zero =>
    intro n st hf hH
    refine (hP.head c a n st hc hCI hH).bindR fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1 | ⟨s0, hn, h1 | h1⟩
    · exact hP.exit c a st1 hc hCI h1
    · exact hP.err c a st1 hc hCI h1
    · exact .done _ (.inr h1)
    · obtain ⟨-, -, -, -, pass, -⟩ := h1
      have := pass.lim; omega
    · obtain ⟨-, -, pass, -⟩ := h1
      have := pass.lim; omega
  | succ f ih =>
    intro n st hf hH
    refine (hP.head c a n st hc hCI hH).bindR fun st1 h1 ↦ ?_
    -- a pass from the dispatch on
    have hdisp : ∀ s0 : LS, s0.r.steps = n → ∀ st2, DispSt k c a s0 st2 →
        Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st2 := by
      intro s0 hn st2 h2
      refine (hP.disp c a s0 st2 hc hCI h2).bindR fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3
      · refine (op_step ho hpl hc hCI h3).bindR fun st4 h4 ↦ ?_
        rcases h4 with h4 | h4 | h4
        · refine (hP.back c a s0 st4 hc hCI h4).bindR fun st5 h5 ↦ ?_
          rcases h5 with h5 | h5
          · exact ih (s0.r.steps + 1) st5 (by omega) h5
          · exact .done _ (.inr h5)
        · exact hP.err c a st4 hc hCI h4
        · exact .done _ (.inr h4)
      · exact .done _ (.inr h3)
    rcases h1 with h1 | h1 | h1 | ⟨s0, hn, h1 | h1⟩
    · exact hP.exit c a st1 hc hCI h1
    · exact hP.err c a st1 hc hCI h1
    · exact .done _ (.inr h1)
    · refine (hints_run hP hh hpl hc hCI (c.plan.hintsAt s0.r.pc).length 0 st1 (by omega) h1).bindR
        fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2 | h2
      · exact hdisp s0 hn st2 h2
      · exact hP.err c a st2 hc hCI h2
      · exact .done _ (.inr h2)
    · exact hdisp s0 hn st1 h1

end

/-! ## The contract -/

/-- **`walk::<Segment>` meets its contract**, its code at `k` and its stack holding the frame and
a callee's return slot, given its loop's own code (`Pieces`) and its handlers (`HandlerOk`). -/
theorem walk_spec_of_pieces [Host] {E : RunCfg} {k : Nat} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime}
    {S : Nat} (hpl : Placed SegmentsSegment.code k) (hS : walkFrame + 8 ≤ S)
    (hP : Pieces E K LK rt S k) (hok : ∀ h, HandlerOk E K LK rt S h) : SegWalkE E K rt S := by
  have hh : ∀ t : Fin 16, HintOk E K LK rt S t := fun t ↦ hok (.hint t)
  have ho : ∀ t : Fin 6, OpOk E K LK rt S t := fun t ↦ hok (.op t)
  intro σ plan x stop pg pgt ga n bl m ⟨hpre, hin, hmod, hroom⟩
  rw [hpl.label SegmentsSegment.entry_at, show SegmentsSegment.entryOffset = 0 by decide +kernel,
    Nat.add_zero]
  refine (hP.entry hS σ plan x stop pg pgt ga n bl m hpre hin hmod hroom).bindR fun st h ↦ ?_
  rcases h with h | ⟨c, tb, hc, hm, hplan, hstop, hpg, hpgt, hga, hn, hCI, hH⟩
  · exact .done _ (.inr h)
  refine (head_run hP hh ho hpl hc hCI maxSteps x.2.1.steps st (by omega) hH).monoR
    fun st' h' ↦ ?_
  rcases h' with ⟨hpc, hrsp, hpost⟩ | h'
  · obtain ⟨hK, -, hrt, hSS⟩ := hc
    subst hK hrt hSS hm hplan hstop hpg hpgt hga hn
    exact .inl ⟨hpc, hrsp, hpost⟩
  · exact .inr h'

end

#guard_axioms walk_spec_of_pieces

end ProverX64V3Clmul.Execute.SegWalk.Loop
