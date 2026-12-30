module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldModel

/-!
# The merge past its links in `segments::run` (x86-64): one state for the events and the counts

Past the links' move (`3022`) the merge replays the segment's events on memory, then makes its counts serial
(`3480`). Both stages keep `EvAt`: `MergeEnv`, the objects holding memory `m`, output `j` holding the segment
at the cut with its links taken (`taken`), the events `l` still to replay, and the model's merge as
`mergeEvs l m`.

- `mergeRest_eq`: the model's merge past `Mid` is `mergeEvs` of every event, the links moved (`linked`);
- `mergeEvs_none`, `mergeEvs_some`, `mergeEvs_nil`: one event replayed, or all;
- `EvAt.failA`: an event that fails is `FailA`, some memory held.

`EvAt c 3022 … events m`, `EvAt c 3064 … l m` (the loop's head) and `EvAt c 3480 … [] m` are its uses.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Semantics (KeccakState)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Run)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut Segment Event inRange replay putCount segMerge)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot)

@[expose] public section

/-- The next output's address is at the frame's word `936` (`OutDone.next`). -/
def NextOut [Kraken.Labels] (c : Ctx) (j : Nat) (d : DataMem) : Prop :=
  ∀ ob : BitVec 64, WordAt d (c.R + 24#64) 8 ob.toNat → WordAt d (c.R + 936#64) 8 (slot ob (j + 1)).toNat

section

variable {T : Type}

/-- Memory with the segment's links moved into it for the segment's own cells (`segments.rs:403-407`). -/
def linked (m : Mem T) (seg : Segment) : Mem T :=
  { m with links := fun k ↦
      if inRange seg.own.1 k || inRange seg.own.2 k then m.links k ++ seg.links k else m.links k }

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

/-- **The merge past `Mid`**: the links moved, then every event. -/
theorem mergeRest_eq : mergeRest m run ks seg p b last =
    mergeEvs seg.events.toList (linked m seg) run ks seg p b last := by
  unfold mergeRest mergeEvs
  rw [Array.foldlM_toList]
  show (match seg.events.foldlM (replay (skipOf seg last)) (linked m seg) with
    | none => none
    | some m => some (mergeEnd m run ks seg p b last)) = _
  cases seg.events.foldlM (replay (skipOf seg last)) (linked m seg) <;> rfl

/-- An event that fails fails the merge. -/
theorem mergeEvs_none (h : replay (skipOf seg last) m e = none) :
    mergeEvs (e :: l) m run ks seg p b last = none := by
  unfold mergeEvs
  rw [List.foldlM_cons, h]
  rfl

/-- An event replayed. -/
theorem mergeEvs_some (h : replay (skipOf seg last) m e = some m') :
    mergeEvs (e :: l) m run ks seg p b last = mergeEvs l m' run ks seg p b last := by
  unfold mergeEvs
  rw [List.foldlM_cons, h]
  rfl

/-- No event left. -/
theorem mergeEvs_nil : mergeEvs [] m run ks seg p b last = some (mergeEnd m run ks seg p b last) := rfl

end

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState}
  {tb : Option GPowHdr} {e : Event} {l : List Event} {m : Mem GPow} {st : MachineState}

/-- **A failed event is `FailA`** (`4339`), whatever memory `m` the machine holds there. The failure is
asked of the model's memory `m0` before the event. -/
theorem failA_of_event [ObPin] (hE : MergeEnv c 4339 s t yp p n bl own ab σ tb st) (hpE : PassE c p n yp es')
    (hkit : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q)
    (hAE : AEnd c p (bnd n c.threads j) ab st.data.dmem) {s' w : WalkState GPow} {gs : List SegOut}
    {g gj : SegOut} {ob : BitVec 64} {obl : Nat → List Region} {m0 : Mem GPow} {run r : Run}
    (hO : MergeOuts c yp p n j own s' gs w g ob obl gj st.data.dmem)
    (hmg : segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeEvs (e :: l) m0 run w.2.2 (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j)
        (lastOf j gs.length))
    (hno : replay (skipOf (midSeg w.1 g (lastOf j gs.length)) (lastOf j gs.length)) m0 e = none)
    (hobj : ObjsHeld c σ tb st.data.dmem (m, r, w.2.2) (c.es0 ++ es') bl) :
    FailA c s t yp p n j es' bl own ab σ tb st :=
  ⟨hE, hpE, hkit, hAE, s', gs, w, g, gj, ob, obl, hO, hmg.trans (mergeEvs_none hno), (m, r), hobj⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
