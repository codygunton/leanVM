module

public import ProverAsm.Model.Segments.SerialEmits
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.SerialClean
public import ProverAsm.Model.Segments.Sim.Assemble
public import ProverAsm.Model.Trace.CountRows
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Execute.EmitCount

/-!
# A segment's counts made serial

A serial pass pushes its row with its reads' counts from memory's and its pc's bytecode count
(`serialRow`). A segment's pass pushes its row with the counts the segment's `bump` returns and
the segment's own bytecode counts (`segPassRow`); `finish` adds to each count read on a cell that is
not the segment's own its overlay entry's `delta`, which the merge set, and to the bytecode count
its pc's offset, the serial count before the segment (`fixRow`, `segments.rs:448`).

`segSim_cnt`: in the lockstep relation, each cell a serial pass reads has the segment's count plus
`D` of it, for a `D` that is zero on the segment's own cells and makes each overlay entry of the
segment's end serial (`D k + o.init = t`'s count). A cell the pass reads that is not the segment's
own is in the overlay after the pass, since its serial count grew; its entry's start count stays
(`OverFrom`).

`segCountRows_sim`: so the serial walk through a segment's iterations pushes the segment's rows,
each made serial by `fixRow`, in order (`segRows_sim` with the counts).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates walkStepE passEmit walkStep_eq_M
  walkStepE_of_M walkStepE_sim stepEmit Adds PresS Preserves)
open ProverAsm.Model.Trace (CountRow readCountsN)

@[expose] public section

variable {T : Type}

/-! ## The rows -/

section Rows

variable [GPowTable T] [SharedGPowTable T]

/-- **The row a serial pass pushes**, over `Nat`: its emit, its reads' counts from memory's, its pc's
bytecode count. -/
def serialRow (plan : Plan) (prog : LeanIsaProgram) (u : WalkState T) : CountRow :=
  let e := memEmit plan prog u
  ⟨e, readCountsN e.cells u.1.cnt, u.2.1.bytecodeCount e.pc.toNat⟩

/-- **A segment's row made serial** (`finish`, `segments.rs:448`): each count read on cell `k` plus
`D k` (the fixups' deltas, zero on the segment's own cells), the bytecode count plus the offset
`off` at its pc. -/
def fixRow (D off : Nat → Nat) (pr : Execute.PassRow) : CountRow :=
  ⟨pr.emit, List.zipWith (· + ·) (readCountsN pr.emit.cells pr.mc) (pr.emit.cells.map D),
    pr.bc pr.emit.pc.toNat + off pr.emit.pc.toNat⟩

/-- **The fixup of a count read on cell `k`** of segment `g` merged into `m` (`finish`'s
`seg.overlay[&f.cell].delta`): its overlay entry's `delta` as the merge set it
(`segments.rs:398`), zero on the segment's own cells. -/
def mergeFix (m : WalkState T) (g : SegOut) (last : Bool) (k : Nat) : Nat :=
  if g.2.1.ownIn k then 0 else ((mergeOverlay m.1 g.2.1 (mergeSkip g.2.1 last) k).map (·.delta)).getD 0

end Rows

/-! ## A pass's counts -/

namespace SegMem

theorem slot_own_count {s : SegMem T} {k : Nat} (h : s.own k = true) :
    (s.slot k).1.count = (s.mem.cells k).count := by
  simp [SegMem.slot, h]

theorem slot_over_count {s : SegMem T} {k : Nat} (h : s.own k = false) {o : Over}
    (ho : s.seg.overlay k = some o) : (s.slot k).1.count = o.cell.count := by
  rw [slot_fst]; simp [SegMem.view, h, ho]

theorem slot_fresh_count {s : SegMem T} {k : Nat} (h : s.own k = false)
    (ho : s.seg.overlay k = none) : (s.slot k).1.count = (s.fresh k).count := by
  rw [slot_fst]; simp [SegMem.view, h, ho]

end SegMem

variable [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]

omit [SharedGPowTable T] in
/-- **A pass's counts in the lockstep relation**: where `D` makes each overlay entry of the
segment's end `yf` serial, each cell the serial pass from `u` to `u'` reads has the segment's count
at `y` plus `D` of it, zero on the segment's own cells. -/
theorem segSim_cnt {ctx : SegCtx T} {u u' : Mem T} {y y' yf : SegMem T} {cells : List Nat}
    (hs : SegSim ctx u y) (hs' : SegSim ctx u' y') (h1 : y.OverFrom y') (h2 : y'.OverFrom yf)
    (h3 : y.OverFrom yf) (hadd : Adds u u' cells) (D : Nat → Nat)
    (hD : ∀ k o, yf.seg.overlay k = some o → yf.own k = false → D k + o.init = ctx.t.cnt k) :
    ∀ k ∈ cells, u.cnt k = segCnt y k + if y.own k then 0 else D k := by
  intro k hk
  unfold segCnt
  cases ho : y.own k
  · have hown' : y'.own k = false := by rw [h1.own_eq]; exact ho
    have hownf : yf.own k = false := by rw [h3.own_eq]; exact ho
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hov : y.seg.overlay k with _ | o
    · rw [SegMem.slot_fresh_count ho hov]
      have hu := hs.freshCount k ho hov
      rcases hov' : y'.seg.overlay k with _ | o'
      · exfalso
        have hu' := hs'.freshCount k hown' hov'
        have ha := hadd k
        have hpos : 0 < cells.count k := List.count_pos_iff.2 hk
        unfold Mem.cnt at ha
        omega
      · obtain ⟨-, hi', -⟩ := h1.new k o' hov' hov
        obtain ⟨of, hof, hif, -⟩ := h2.keep k o' hov'
        have := hD k of hof hownf
        unfold Mem.cnt at this ⊢
        omega
    · rw [SegMem.slot_over_count ho hov]
      have hu := hs.overCount k o ho hov
      obtain ⟨of, hof, hif, -⟩ := h3.keep k o hov
      have := hD k of hof hownf
      unfold Mem.cnt at this ⊢
      omega
  · simp only [↓reduceIte, Nat.add_zero]
    rw [SegMem.slot_own_count ho]
    exact hs.ownCount k ho

omit [LawfulGPowTable T] [SharedGPowTable T] in
/-- On memory with nothing past `used`, a pass's emit is `stepEmit`'s. -/
theorem memEmit_eq_of_clean {plan : Plan} {prog : LeanIsaProgram} {u : WalkState T}
    {y : Mem T × Run × Array KeccakState} (hc : u.1.Clean) (hw : walkStep plan u.2.2 u.1 u.2.1 = .ok y) :
    memEmit plan prog u = stepEmit plan prog u.1 u.2.1 := by
  refine Execute.passEmit_mem hw fun m1 r1 hh ↦ ?_
  have hpres := PresS.foldlM (P := (Mem.Clean : Mem T → Prop))
    (f := fun r (x : Execute.RHint × Nat) ↦ Execute.runHintS r x.1 x.2)
    (fun _ _ ↦ Execute.runHintS_pres mem_clean_preserves _ _ _) (plan.hintsAt u.2.1.pc) u.2.1
  have hm1 : m1.Clean := hpres u.1 r1 m1 hc (by
    have := Execute.hintsFoldS_mem (plan.hintsAt u.2.1.pc) u.2.1 u.1
    rw [hh] at this
    exact this)
  intro c hc'
  rw [hm1 c hc']
  rfl

variable [LawfulSharedGPowTable T]

/-- **The serial walk through a segment's iterations pushes the segment's rows made serial.** As
`segRows_sim`, in the lockstep relation: with `D` making each overlay entry of the segment's end
serial, and the serial run's bytecode counts the segment's plus `bc`, the serial passes push the
segment's rows, each with `D` added to its counts on cells not the segment's own and `bc` to its
bytecode count (`fixRow`). -/
theorem segCountRows_sim {ctx : SegCtx T} {plan : Plan} {prog : LeanIsaProgram}
    (hsz : plan.prog.size ≤ maxIndex) {stop : Stop}
    {x y : WalkState T × SegOut} {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState}
    (hw : Walk (segInterp (T := T) plan) stop x (.ok (true, y)))
    (hy : ¬ SegEsc ctx (toSegMem y)) (hlim : d + y.2.1.steps ≤ maxSteps) (D : Nat → Nat)
    (hD : ∀ k o, (toSegMem y).seg.overlay k = some o → (toSegMem y).own k = false →
      D k + o.init = ctx.t.cnt k)
    {rs : List Execute.PassRow} (hrs : SegRows plan prog stop x rs) :
    ∀ {u : WalkState T}, (SegSim ctx u.1 (toSegMem x) ∧ SegHist ctx u.1 (toSegMem x)) →
      u.2.1 = x.2.1.shift d bc → u.2.2 = pre ++ x.2.2.2 →
      WalkRows (execInterp plan) (serialRow plan prog) stop u
        (rs.map (fixRow (fun k ↦ if ctx.own k then 0 else D k) bc)) := by
  have hS := segSimulatesHist ctx
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at hw
  induction hw generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | @stopped x hh hrc =>
    cases hr
    intro u _ hrun _
    cases hrs with
    | done => exact .done (.inr (.inl (by rw [reached_shift plan stop _ u hrun]; exact hrc)))
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | @next x z res hh hrc hst hwz ih =>
    subst hr
    intro u hu hrun hks
    cases hrs with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hst] at he; cases he
    | @next _ z' rs' _ _ hst' hrs' =>
      rw [hst] at hst'; cases hst'
      obtain ⟨y', hw', hz, hz1⟩ := segStep_eq hst
      have hsteps := segWalk_steps hwz
      have hlt : d + x.2.1.steps < maxSteps := by
        have := (walkStepM_steps hw').1; omega
      have hE := walkStepE_of_M (prog := prog) hw'
      rcases walkStepE_sim hS (pre := pre) (d := d) (bc := bc) hsz hu hE hlt with he | ⟨u1, hu1, hr1⟩
      · exact absurd (segWalk_esc hS.esc hwz (hz ▸ he)) hy
      have hstep : walkStep plan u.2.2 u.1 u.2.1 = .ok (u1, z.2.1.shift d bc, pre ++ z.2.2.2) := by
        rw [← walkStep_eq_M, hrun, hks, ← Execute.walkStepE_fst plan prog, hu1]; rfl
      have hemit : memEmit plan prog u = (segPassRow plan prog x).emit := by
        show passEmit plan prog u.2.2 u.1 u.2.1 = passEmit plan prog x.2.2.2 (toSegMem x) x.2.1
        unfold passEmit
        rw [hrun, hks, hu1, hE]
      -- The counts: the serial pass's reads, the segment's plus `D`.
      have hxz : (toSegMem x).OverFrom (toSegMem z) := by
        rw [hz]
        exact Execute.walkStepM_pres (SegMem.overFrom_preserves _) (.refl _) hw'
      have hzy : (toSegMem z).OverFrom (toSegMem y) := segWalk_overFrom hwz
      have hxy : (toSegMem x).OverFrom (toSegMem y) := segWalk_overFrom (.next hh hrc hst hwz)
      have hadd : Adds u.1 u1 (memEmit plan prog u).cells := by
        rw [memEmit_eq_of_clean hu.1.cleanU hstep]
        exact Execute.walkStep_cnt plan prog hstep
      have hcnt := segSim_cnt hu.1 (hz ▸ hr1.1) hxz hzy hxy hadd D hD
      have hown : (toSegMem x).own = ctx.own := hu.1.own
      have hrow : serialRow plan prog u =
          fixRow (fun k ↦ if ctx.own k then 0 else D k) bc (segPassRow plan prog x) := by
        dsimp only [serialRow, fixRow]
        rw [hemit]
        congr 1
        · refine Trace.readCountsN_add _ fun k hk ↦ ?_
          rw [← hown]
          exact hcnt k (hemit ▸ hk)
        · show u.2.1.bytecodeCount _ = x.2.1.bytecodeCount _ + bc _
          rw [hrun]
          exact Nat.add_comm _ _
      rw [List.map_cons, ← hrow]
      refine .next ?_ ?_ ?_ (ih hrs' rfl (u := (u1, z.2.1.shift d bc, pre ++ z.2.2.2))
        (hz ▸ hr1) rfl rfl)
      · show Execute.walkHead plan u.2.1 = _
        rw [hrun, walkHead_shift]; exact hh
      · rw [reached_shift plan stop _ u hrun]; exact hrc
      · show walkStep plan u.2.2 u.1 u.2.1 = _
        exact hstep

end

end ProverAsm.Model.Segments
