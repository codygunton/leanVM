module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAtDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MidPart

/-!
# Part of `EvAt` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt`:
`taken`, `mergeEnd`, `mergeEvs_nil`, `EvAt`, `mergeEvs`, `skipOf`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Semantics (KeccakState)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Run)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut Segment Event inRange replay putCount segMerge)

open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

section

variable {T : Type}

/-- The segment with its links taken. -/
def taken (seg : Segment) : Segment := { seg with links := fun _ ↦ [] }

/-- The cells the events and the counts skip: the next segment's first frame, unless `last`. -/
def skipOf (seg : Segment) (last : Bool) : Nat → Bool := inRange (if last then (0, 0) else seg.next)

/-- **The merge past the events** (`segments.rs:429-446`): the counts, the run at the stop. -/
def mergeEnd (m : Mem T) (run : Run) (ks : Array KeccakState) (seg : Segment) (p : Prediction Arg)
    (b : Nat) (last : Bool) : WalkState T :=
  let m := seg.overlayKeys.foldl (putCount (skipOf seg last) seg.overlay) m
  ({ m with counts := max m.counts seg.counts },
    { run with
      fp := (p.start b).fp
      nextFree := (p.start b).nextFree
      streams := run.streams.mapIdx fun i st ↦
        match (p.start b).cursors[i]? with
        | some n => { st with next := n }
        | none => st }, ks)

/-- **The merge with the events `l` to replay** on memory `m`. -/
def mergeEvs (l : List Event) (m : Mem T) (run : Run) (ks : Array KeccakState) (seg : Segment)
    (p : Prediction Arg) (b : Nat) (last : Bool) : Option (WalkState T) :=
  (l.foldlM (replay (skipOf seg last)) m).map fun m ↦ mergeEnd m run ks seg p b last

end

/-- **Past the links' move**, at directive `i`: memory `m`, the events `l` to replay. -/
structure EvAt [ObPin] [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState)
    (tb : Option GPowHdr) (l : List Event) (m : Mem GPow) (st : MachineState) : Prop where
  env : MergeEnv c i s t yp p n bl own ab σ tb st
  passE : PassE c p n yp es'
  /-- The kit's data is in none of `end`'s block. -/
  kitOff : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  /-- `end`'s `fp` and `next_free` at the frame's words `684` and `944`, `held`'s ends at `160` and
  `36`. -/
  held : HeldW c p n j yp st.data.dmem
  next : NextOut c j st.data.dmem
  /-- Room for what the events left append to a cell's links. -/
  room : ∀ k, (m.links k).length + 2 * ProverAsm.Model.Segments.linkEvents l < 2 ^ 31
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, taken (midSeg w.1 g (lastOf j gs.length)), g.2.2) st.data.dmem ∧
    l <:+ g.2.1.events.toList ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeEvs l m { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem
      (m, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es') bl

end

public section

section

variable {T : Type} {m m' : Mem T} {run : Run}
  {ks : Array KeccakState} {seg : Segment} {p : Prediction Arg} {b : Nat} {last : Bool}
  {e : Event} {l : List Event}

/-- No event left. -/
theorem mergeEvs_nil : mergeEvs [] m run ks seg p b last = some (mergeEnd m run ks seg p b last) := rfl

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
