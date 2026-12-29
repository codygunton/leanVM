module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MidDef

/-!
# Part of `Mid` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.Mid`:
`mergeRest`, `midSeg`, `Mid`, `ensured`, `segMerge_eq_rest`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters LeanVM.Semantics

open ProverAsm.Model.Execute (Mem Run WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut segMerge inRange replay putCount Segment)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.SegRun (mergedSeg)

@[expose] public section

section Model

variable {T : Type}

/-- **Segment `g` at the cut**: its deltas set (`mergedSeg`'s overlay), its links not yet taken. -/
def midSeg (m : Mem T) (g : SegOut) (last : Bool) : Segment :=
  { mergedSeg m g last with links := g.2.1.links }

/-- Memory after `m.ensure(seg.used - 1)` when the segment used more than memory
(`segments.rs:400`). -/
def ensured (m : Mem T) (g : SegOut) : Mem T :=
  if m.used < g.2.1.used then m.ensure (g.2.1.used - 1) else m

/-- **The merge past the cut** (`segments.rs:401-446`): the segment's links into memory for its
own cells, its events replayed (`replay`, `none` on a failed check), its overlay's counts made
serial (`putCount`), memory's counts, the run at the stop. -/
def mergeRest (m : Mem T) (run : Run) (ks : Array KeccakState) (seg : Segment)
    (p : Prediction Arg) (b : Nat) (last : Bool) : Option (WalkState T) :=
  let stop := p.start b
  let held := if last then (0, 0) else seg.next
  let skip := inRange held
  let own k := inRange seg.own.1 k || inRange seg.own.2 k
  let m := { m with links := fun k ↦ if own k then m.links k ++ seg.links k else m.links k }
  match seg.events.foldlM (replay skip) m with
  | none => none
  | some m =>
    let m := seg.overlayKeys.foldl (putCount skip seg.overlay) m
    let m := { m with counts := max m.counts seg.counts }
    let run := { run with
      fp := stop.fp
      nextFree := stop.nextFree
      streams := run.streams.mapIdx fun i st ↦
        match stop.cursors[i]? with
        | some n => { st with next := n }
        | none => st }
    some (m, run, ks)

/-- **The merge splits at the cut**: once its checks pass, `segMerge` is `mergeRest` of the
ensured memory, the run with the segment's steps and the segment at the cut. -/
theorem segMerge_eq_rest {s : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : MergeChecks s g p b last) :
    segMerge s g p b last = mergeRest (ensured s.1 g) { s.2.1 with steps := s.2.1.steps + g.1.steps }
      s.2.2 (midSeg s.1 g last) p b last := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, gk⟩ := g
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  unfold segMerge
  dsimp only
  rw [ite_eq_right h1]
  simp only [h2, h3, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

end Model

/-- **`Mid` (2767, `.LSegmentsRun_410`)**: output `j`'s checks passed, its deltas set, memory
ensured; the links' move next. `MergeEnv` with `end`'s block `ab`; the objects hold (`ObjsHeld`)
memory `ensured w.1 g` (with the placeholder table), `w`'s run with the segment's steps and `w`'s
Keccak steps, with the steps `es0 ++ es'`; output `j` holds
`midSeg`; the model's merge of `j` is `mergeRest` from there. -/
structure Mid [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  env : MergeEnv c 2767 s t yp p n bl own ab σ tb st
  passE : PassE c p n yp es'
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, midSeg w.1 g (lastOf j gs.length), g.2.2) st.data.dmem ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeRest (ensured w.1 g) { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem
      (ensured w.1 g, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es') bl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
