module

public import ProverAsm.Model.Segments.MergeStep
public import ProverAsm.Model.Segments.SerialEmits

/-!
# A dispatch's rows are the serial run's

A dispatch's rows (`SegsRows`): each segment's rows (`SegRows`), from its start, in serial order,
which `finish` appends (`segments.rs:448`), before the fixups and offsets that make their counts
the serial ones.

`dispatch_rows`: a merged dispatch from a state the statement's run tracks leaves a state related to
a serial state `t` (the merge's claim, `DispatchSoundRel`), and the serial passes from the
dispatch's start to `t` push the dispatch's rows' emits, in order: each merge's step
(`mergeInv_step_rows`) gives its segment's piece, chained by `dispatchSound_of_merges_chain`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError Arms
  maxIndex StRelG MemRel)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A dispatch's rows**: from segment `c`, which starts at `s`, each segment's rows from its
start, in serial order (`segments.rs:299`, `finish`). -/
inductive SegsRows (plan : Plan) (prog : LeanIsaProgram) (p : Prediction Arg) (bs : List Nat) :
    Nat → WalkState T → List Execute.PassRow → Prop
  | done {c : Nat} {s : WalkState T} : bs.length ≤ c + 1 → SegsRows plan prog p bs c s []
  | ran {c : Nat} {s s1 : WalkState T} {g : SegOut}
      {r : Except ExecError (Bool × (WalkState T × SegOut))} {rs rest : List Execute.PassRow} :
      c + 1 < bs.length →
      Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) r →
      segOut (segMachine plan) r = some (s1, g) →
      SegRows plan prog (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) rs →
      SegsRows plan prog p bs (c + 1) s1 rest → SegsRows plan prog p bs c s (rs ++ rest)

/-- The piece of segment `c`: the serial walk through its iterations, whose passes push the
segment's rows' emits. -/
def SegPiece (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (v : WalkState T)
    (p : Prediction Arg) (n : Nat) (c : Nat) (t t' : WalkState T) : Prop :=
  Walk (execInterp plan) (p.stop (bound n (segmentCount n threads) (c + 1))) t (.ok (true, t')) ∧
    ∀ si rs, RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si →
      SegRows plan prog (p.stop (bound n (segmentCount n threads) (c + 1)))
        (segInit si p (bounds n (segmentCount n threads)) c) rs →
      WalkRows (execInterp plan) (memEmit plan prog)
        (p.stop (bound n (segmentCount n threads) (c + 1))) t (rs.map (·.emit))

/-- The piece of segment `c` with the counts: the serial walk through its iterations from `t`,
where the merges reached `m`, pushes the segment's rows made serial: by the merge's deltas
(`mergeFix`) and by the bytecode counts before the segment, memory's and the earlier segments'
(`finish`'s offsets). -/
def SegCountPiece (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (v : WalkState T)
    (p : Prediction Arg) (n : Nat) (gs : List SegOut) (c : Nat) (m t : WalkState T) : Prop :=
  ∀ si rs g, RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) c si → gs[c]? = some g →
    SegRows plan prog (p.stop (bound n (segmentCount n threads) (c + 1)))
      (segInit si p (bounds n (segmentCount n threads)) c) rs →
    WalkRows (execInterp plan) (serialRow plan prog)
      (p.stop (bound n (segmentCount n threads) (c + 1))) t
      (rs.map (fixRow (mergeFix m g (Nat.beq (c + 1) (segmentCount n threads)))
        fun i ↦ m.2.1.bytecodeCount i + ((gs.take c).map (·.1.bytecodeCount i)).sum))

/-- A link of a merged dispatch's chain: the piece, with and without the counts. -/
abbrev DispatchLink (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (v : WalkState T)
    (p : Prediction Arg) (n : Nat) (gs : List SegOut) :=
  MergeLink (segMachine plan) p n (segmentCount n threads) gs fun c m t t' ↦
    SegPiece plan prog threads v p n c t t' ∧ SegCountPiece plan prog threads v p n gs c m t

/-- The chained pieces push the dispatch's rows' emits. -/
theorem segsRows_reach {plan : Plan} {prog : LeanIsaProgram} {threads : Nat} {v : WalkState T}
    {p : Prediction Arg} {n : Nat} {gs : List SegOut} :
    ∀ {c : Nat} {si : WalkState T} {rows : List Execute.PassRow} {m tc m'' t : WalkState T}
      {k : Nat},
      RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si →
      SegsRows plan prog p (bounds n (segmentCount n threads)) c si rows →
      PChain (DispatchLink plan prog threads v p n gs) c (m, tc) (m'', t) k →
      c + k = segmentCount n threads →
      ReachRows (execInterp plan) (memEmit plan prog) tc t (rows.map (·.emit)) := by
  intro c si rows m tc m'' t k hat hrows hch hk
  induction hrows generalizing m tc k with
  | done hle =>
    rw [bounds_length] at hle
    cases hch with
    | nil => exact .refl _
    | cons => omega
  | @ran c s s1 g r rs rest hlt hw ho hrs _ ih =>
    rw [bounds_length] at hlt
    cases hch with
    | nil => omega
    | @cons _ _ mt' _ k hP hch' =>
      obtain ⟨⟨⟨hwp, hrp⟩, -⟩, -⟩ := hP
      have hb : (bounds n (segmentCount n threads)).getD (c + 1) 0 =
          bound n (segmentCount n threads) (c + 1) := bounds_getD (by omega)
      rw [hb] at hrs
      have h1 := (hrp s rs hat hrs).reach hwp
      have hat' : RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
          (dispatchStart plan v p n) (c + 1) s1 :=
        hat.snoc (M := segMachine plan) (by simpa [segMachine] using hw) ho
      rw [List.map_append]
      exact h1.trans (ih hat' hch' (by omega))

variable [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx}
  {plan : Plan} {threads : Nat}

/-- **The merges' chain of a merged dispatch**, with each segment's piece with and without the
counts: `dispatchSound_of_merges_chain` with `mergeInv_step_rows`. -/
theorem dispatch_chain (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram)
    {v w : WalkState T} {p : Prediction Arg} {n : Nat} {σ : Exec.St}
    (hσ : StRelG names C v.1 v.2.1 σ) (hvok : v.1.SerialOk)
    (hq : DispatchReady plan threads p n v)
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
      ((execDriver plan).prepare v (reach p n)) (some w)) :
    ∃ s' gs t m'', RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
        ((execDriver plan).prepare v (reach p n)) (some (s', gs)) ∧
      gs.length = segmentCount n threads ∧ Reaches (execInterp plan) v t ∧ WalkRel t w ∧
      LawfulGPowTable.Inv w.1.g ∧
      PChain (DispatchLink plan prog threads v p n gs) 0 (s', v) (m'', t) gs.length ∧
      (Stale.Good v.1 → Stale.Good t.1 ∧ Stale.EdgesEq w.1 t.1) := by
  have hc := dispatchSound_of_merges_chain (D := execDriver (T := T) plan) (M := segMachine plan)
    (threads := threads)
    (R := fun v w t ↦ (∀ σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      WalkRel t w ∧ LawfulGPowTable.Inv w.1.g) ∧ (Stale.Good v.1 → Stale.Good t.1 ∧ Stale.EdgesEq w.1 t.1))
    (fun v ↦ (∃ σ, StRelG names C v.1 v.2.1 σ) ∧ v.1.SerialOk) (DispatchReady plan threads)
    (fun v p n gs c m t ↦ MergeInvG plan threads v p n gs c m t ∧ (Stale.Good v.1 → Stale.Good t.1 ∧ Stale.EdgesEq m.1 t.1))
    (fun v p n gs c m t t' ↦
      SegPiece plan prog threads v p n c t t' ∧ SegCountPiece plan prog threads v p n gs c m t)
    (fun _ _ _ _ _ ⟨⟨σ, hσ⟩, hc⟩ hq hr ↦
      ⟨⟨mergeInv_start hq hr fun _ hx ↦ MemRel.linked_of_self hσ.1.mem hx,
        ⟨σ.mem, hσ.1.mem⟩, fun _ _ h ↦ ⟨h, rfl⟩, hσ.2, hc.1, hc.2.1, hc.2.2, le_rfl,
        hq.pc, rfl⟩, fun hg ↦ ⟨hg, fun x y _ ↦ by
          have e := congrFun (congrArg Mem.links (runSegs_get hr).2.1.2) x
          exact iff_of_eq (congrArg (y ∈ ·) e)⟩⟩)
    (fun v p n gs c m t g m' ⟨⟨σ, hσ⟩, hc⟩ hi hg hm ↦ by
      obtain ⟨hi, he⟩ := hi
      obtain ⟨t', hw, hi', he', hr⟩ := mergeInv_step_rows hsz hσ hc hi hg hm
      have hbc : t.2.1.bytecodeCount =
          fun i ↦ m.2.1.bytecodeCount i + ((gs.take c).map (·.1.bytecodeCount i)).sum := by
        obtain ⟨_, _, _, hrel⟩ := hi.1
        rw [hrel.run]
      rw [execDriver_toInterp] at hw
      refine ⟨t', by rw [execDriver_toInterp]; exact hw, ⟨hi', fun h ↦ ⟨Stale.reaches_good hw.reaches (he h).1, he' (he h).1 (he h).2⟩⟩, ⟨hw, fun si rs h1 h2 ↦
        (hr prog si rs h1 h2).1⟩, fun si rs g' h1 hg' h2 ↦ ?_⟩
      rw [hg] at hg'
      cases hg'
      rw [← hbc]
      exact (hr prog si rs h1 h2).2)
    (fun _ _ _ _ _ _ _ hi ↦ ⟨fun σ hσ _ ↦ (mergeInv_fin hi.1.1).imp_right fun h ↦ h hσ.2, hi.2⟩)
  obtain ⟨s', gs, t, m'', hrs, hlen, hr, hR, -, hch⟩ := hc p n v w ⟨⟨σ, hσ⟩, hvok⟩ hq hd
  obtain ⟨hwr, hg⟩ := hR.1 σ hσ hvok
  exact ⟨s', gs, t, m'', hrs, hlen, by rw [← execDriver_toInterp]; exact hr, hwr, hg, hch, hR.2⟩

/-- **A merged dispatch's rows are the serial run's**: from a dispatch start `v` the statement's run
tracks, a merged dispatch leaves `w` related to a serial state `t` the serial run reaches from `v`
(`DispatchSoundRel`'s claim), and the serial passes from `v` to `t` push the dispatch's rows'
emits, in order. -/
theorem dispatch_rows (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram)
    {v w : WalkState T} {p : Prediction Arg} {n : Nat} {σ : Exec.St}
    (hσ : StRelG names C v.1 v.2.1 σ) (hvok : v.1.SerialOk)
    (hq : DispatchReady plan threads p n v)
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
      ((execDriver plan).prepare v (reach p n)) (some w))
    {rows : List Execute.PassRow}
    (hrows : SegsRows plan prog p (bounds n (segmentCount n threads)) 0
      ((execDriver plan).prepare v (reach p n)) rows) :
    ∃ t, Reaches (execInterp plan) v t ∧ WalkRel t w ∧ LawfulGPowTable.Inv w.1.g ∧
      ReachRows (execInterp plan) (memEmit plan prog) v t (rows.map (·.emit)) := by
  obtain ⟨s', gs, t, m'', -, hlen, hr, hwr, hg, hch, -⟩ := dispatch_chain hsz prog hσ hvok hq hd
  exact ⟨t, hr, hwr, hg, segsRows_reach .here hrows hch (by omega)⟩

/-! ## The rows made serial -/

omit [LawfulGPowTable T] [LawfulSharedGPowTable T] in
/-- **Segment `i`'s out is the `i`-th**: a segment's run from its start, whose out is `(s1, g)`,
gives the `i`-th of the segments' outs. -/
theorem runSegs_out {plan : Plan} {p : Prediction Arg} {bs : List Nat} {s s' si s1 : WalkState T}
    {gs : List SegOut} (h : RunSegs (segMachine (T := T) plan) p bs 0 s (some (s', gs))) {i : Nat}
    (hat : RunSegsAt (segMachine plan) p bs 0 s i si) (hi : i + 1 < bs.length)
    {r : Except ExecError (Bool × (WalkState T × SegOut))} {g : SegOut}
    (hw : Walk (segInterp plan) (p.stop (bs.getD (i + 1) 0)) (segInit si p bs i) r)
    (ho : segOut (segMachine plan) r = some (s1, g)) : gs[i]? = some g := by
  have hlen := RunSegs.length h
  obtain ⟨g', hg'⟩ : ∃ g', gs[i]? = some g' :=
    ⟨gs[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨si2, si', hw2, -, -, -, -, -, -, hat2⟩ := runSegs_getAt h i g' hg'
  obtain rfl := RunSegsAt.unique hat hat2
  simp only [Nat.zero_add] at hw2
  rw [Walk.det hw hw2] at ho
  obtain ⟨he, -⟩ := segOut_some ho
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at he
  rw [← he.2]
  exact hg'


/-- **A dispatch's rows made serial** (`finish`, `segments.rs:448`): from segment `c`, which starts
at `s`, with the merges at `m` and the earlier segments' bytecode counts `acc`, each segment's rows
from its start, each made serial (`fixRow`) by its merge's deltas (`mergeFix`) and by the bytecode
counts before it, memory's and the earlier segments' (`RowSet::append`'s offsets), in serial order.
-/
inductive SegsCountRows (plan : Plan) (prog : LeanIsaProgram) (p : Prediction Arg) (bs : List Nat)
    (segs : Nat) : Nat → WalkState T → WalkState T → (Nat → Nat) → List Trace.CountRow → Prop
  | done {c : Nat} {s m : WalkState T} {acc : Nat → Nat} : bs.length ≤ c + 1 →
      SegsCountRows plan prog p bs segs c s m acc []
  | ran {c : Nat} {s s1 m m' : WalkState T} {acc : Nat → Nat} {g : SegOut}
      {r : Except ExecError (Bool × (WalkState T × SegOut))} {rs : List Execute.PassRow}
      {rest : List Trace.CountRow} :
      c + 1 < bs.length →
      Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) r →
      segOut (segMachine plan) r = some (s1, g) →
      SegRows plan prog (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) rs →
      segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m' →
      SegsCountRows plan prog p bs segs (c + 1) s1 m' (fun i ↦ acc i + g.1.bytecodeCount i) rest →
      SegsCountRows plan prog p bs segs c s m acc
        (rs.map (fixRow (mergeFix m g (Nat.beq (c + 1) segs)) fun i ↦
          m.2.1.bytecodeCount i + acc i) ++ rest)

omit [LawfulGPowTable T] [LawfulSharedGPowTable T] in
/-- A dispatch's rows made serial are its rows, with the same emits. -/
theorem SegsCountRows.segsRows {prog : LeanIsaProgram} {p : Prediction Arg} {bs : List Nat}
    {segs c : Nat} {s m : WalkState T} {acc : Nat → Nat} {rows : List Trace.CountRow}
    (h : SegsCountRows plan prog p bs segs c s m acc rows) :
    ∃ prs, SegsRows plan prog p bs c s prs ∧ rows.map (·.emit) = prs.map (·.emit) := by
  induction h with
  | done hle => exact ⟨[], .done hle, rfl⟩
  | ran hlt hw ho hrs _ _ ih =>
    obtain ⟨prs, h1, h2⟩ := ih
    refine ⟨_, .ran hlt hw ho hrs h1, ?_⟩
    simp only [List.map_append, List.map_map, h2]
    rfl

omit [LawfulGPowTable T] [LawfulSharedGPowTable T] in
theorem sum_take_succ (gs : List SegOut) {c : Nat} {g : SegOut} (hg : gs[c]? = some g) (i : Nat) :
    ((gs.take (c + 1)).map (·.1.bytecodeCount i)).sum =
      ((gs.take c).map (·.1.bytecodeCount i)).sum + g.1.bytecodeCount i := by
  rw [List.take_add_one, hg]
  simp

omit [LawfulGPowTable T] [LawfulSharedGPowTable T] in
/-- The chained pieces push the dispatch's rows made serial. -/
theorem segsCountRows_reach {prog : LeanIsaProgram} {v : WalkState T} {p : Prediction Arg}
    {n : Nat} {s' : WalkState T} {gs : List SegOut}
    (hrs : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs))) :
    ∀ {c : Nat} {si m : WalkState T} {acc : Nat → Nat} {rows : List Trace.CountRow}
      {tc m'' t : WalkState T} {k : Nat},
      RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si →
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) c si m
        acc rows →
      acc = (fun i ↦ ((gs.take c).map (·.1.bytecodeCount i)).sum) →
      PChain (DispatchLink plan prog threads v p n gs) c (m, tc) (m'', t) k →
      c + k = segmentCount n threads →
      ReachRows (execInterp plan) (serialRow plan prog) tc t rows := by
  intro c si m acc rows tc m'' t k hat hrows hacc hch hk
  induction hrows generalizing tc k with
  | done hle =>
    rw [bounds_length] at hle
    cases hch with
    | nil => exact .refl _
    | cons => omega
  | @ran c s s1 m m' acc g r rs rest hlt hw ho hrs' hm _ ih =>
    have hlt' := hlt
    rw [bounds_length] at hlt'
    cases hch with
    | nil => omega
    | @cons _ _ mt' _ k hP hch' =>
      obtain ⟨⟨⟨hwp, -⟩, hcp⟩, g', hg', hm'⟩ := hP
      have hb : (bounds n (segmentCount n threads)).getD (c + 1) 0 =
          bound n (segmentCount n threads) (c + 1) := bounds_getD (by omega)
      have hg : gs[c]? = some g := runSegs_out hrs hat hlt hw ho
      rw [hg'] at hg
      cases hg
      rw [hb] at hrs' hm
      have hm1 : mt'.1 = m' := by
        have : segMerge m g p (bound n (segmentCount n threads) (c + 1))
            (Nat.beq (c + 1) (segmentCount n threads)) = some mt'.1 := hm'
        rw [hm] at this
        exact (Option.some.inj this).symm
      have h1 := (hcp s rs g hat hg' hrs').reach hwp
      have hat' : RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
          (dispatchStart plan v p n) (c + 1) s1 :=
        hat.snoc (M := segMachine plan) (by simpa [segMachine] using hw) ho
      subst hacc
      refine h1.trans (ih hat' ?_ (by rw [← hm1]; exact hch') (by omega))
      funext i
      exact (sum_take_succ gs hg' i).symm

/-- **A merged dispatch's rows made serial are the serial run's**: as `dispatch_rows`, the serial
passes from `v` to `t` push the dispatch's rows, each made serial by its merge's deltas and by the
bytecode counts before its segment (`SegsCountRows`, from the segments' runs' state `s'`), with
their counts (`serialRow`). From a memory with the serial memory's invariant (`Stale.Good`), the merged memory has the serial links. -/
theorem dispatch_countRows_edges (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram)
    {v w : WalkState T} {p : Prediction Arg} {n : Nat} {σ : Exec.St}
    (hσ : StRelG names C v.1 v.2.1 σ) (hvok : v.1.SerialOk)
    (hq : DispatchReady plan threads p n v)
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
      ((execDriver plan).prepare v (reach p n)) (some w))
    {s' : WalkState T} {gs : List SegOut}
    (hrs : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      ((execDriver plan).prepare v (reach p n)) (some (s', gs)))
    {rows : List Trace.CountRow}
    (hrows : SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads)
      0 ((execDriver plan).prepare v (reach p n)) s' (fun _ ↦ 0) rows) :
    ∃ t, Reaches (execInterp plan) v t ∧ WalkRel t w ∧ LawfulGPowTable.Inv w.1.g ∧
      ReachRows (execInterp plan) (serialRow plan prog) v t rows ∧ (Stale.Good v.1 → Stale.Good t.1 ∧ Stale.EdgesEq w.1 t.1) := by
  obtain ⟨s'', gs', t, m'', hrs', hlen, hr, hwr, hg, hch, hge⟩ :=
    dispatch_chain hsz prog hσ hvok hq hd
  have he := RunSegs.det hrs hrs'
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨t, hr, hwr, hg, segsCountRows_reach hrs .here hrows (by funext i; simp) hch (by omega), hge⟩

/-- `dispatch_countRows_edges` without the links. -/
theorem dispatch_countRows (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram)
    {v w : WalkState T} {p : Prediction Arg} {n : Nat} {σ : Exec.St}
    (hσ : StRelG names C v.1 v.2.1 σ) (hvok : v.1.SerialOk)
    (hq : DispatchReady plan threads p n v)
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
      ((execDriver plan).prepare v (reach p n)) (some w))
    {s' : WalkState T} {gs : List SegOut}
    (hrs : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      ((execDriver plan).prepare v (reach p n)) (some (s', gs)))
    {rows : List Trace.CountRow}
    (hrows : SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads)
      0 ((execDriver plan).prepare v (reach p n)) s' (fun _ ↦ 0) rows) :
    ∃ t, Reaches (execInterp plan) v t ∧ WalkRel t w ∧ LawfulGPowTable.Inv w.1.g ∧
      ReachRows (execInterp plan) (serialRow plan prog) v t rows :=
  let ⟨t, h1, h2, h3, h4, _⟩ := dispatch_countRows_edges hsz prog hσ hvok hq hd hrs hrows
  ⟨t, h1, h2, h3, h4⟩

end

end ProverAsm.Model.Segments
