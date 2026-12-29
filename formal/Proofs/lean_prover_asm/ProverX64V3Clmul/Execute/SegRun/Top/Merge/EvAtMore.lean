module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAtPart

/-!
# Part of `EvAt` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt`:
`mergeEvs_some`, `failA_of_event`, `mergeEvs_none`, `linked`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Semantics (KeccakState)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Run)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut Segment Event inRange replay segMerge)

open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

section

variable {T : Type}

/-- Memory with the segment's links moved into it for the segment's own cells (`segments.rs:403-407`). -/
def linked (m : Mem T) (seg : Segment) : Mem T :=
  { m with links := fun k ↦
      if inRange seg.own.1 k || inRange seg.own.2 k then m.links k ++ seg.links k else m.links k }

end

end

public section

section

variable {T : Type} {m m' : Mem T} {run : Run}
  {ks : Array KeccakState} {seg : Segment} {p : Prediction Arg} {b : Nat} {last : Bool}
  {e : Event} {l : List Event}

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
