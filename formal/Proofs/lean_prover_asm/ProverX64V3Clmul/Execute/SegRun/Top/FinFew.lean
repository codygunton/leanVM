module

public import ProverAsm.Model.Segments.StepBound
public import ProverX64V3Clmul.Execute.SegRun.Top.FinAppend
public import ProverX64V3Clmul.Execute.SegRun.Top.FinLanes
public import ProverX64V3Clmul.Execute.SegRun.Top.FinObjs
import ProverAsm.Heavy

/-!
# The Keccak states at `finish` are few (x86-64)

`AtFin.few`: the run's Keccak states and the outputs', at the cut `AtFin`, are at most the step limit, if the run's states before the dispatch are at most its
steps. Each output has at most one state for each of its steps, and the merge tests the steps' sum. So `steps`' growth in `finish` does not overflow a capacity.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState maxSteps Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.SegRun (outBytes)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr)
open ProverX64V3Clmul.Pool.FinishCall (lanesLen outA)
open ProverX64V3Clmul.Trace.Append (Tbl)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- The outputs' states are at most the outputs' steps. -/
theorem lanesLen_le {nl : Nat → Nat} {gs : List SegOut} (hnl : ∀ k g, gs[k]? = some g → nl k = g.2.2.size) (hs : ∀ g ∈ gs, g.2.2.size ≤ g.1.steps) :
    lanesLen nl gs.length ≤ (gs.map fun g ↦ g.1.steps).sum := by
  have e : (List.range gs.length).map nl = gs.map fun g ↦ g.2.2.size :=
    List.ext_getElem (by simp) fun k h1 h2 ↦ by
      have hk : k < gs.length := by simpa using h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      exact hnl k _ (List.getElem?_eq_getElem hk)
  rw [lanesLen_sum, e]
  exact List.sum_le_sum hs

/-- **A merged dispatch's states are at most the step limit**, those of the run before it included. -/
theorem dispatch_few {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} {v s' w : WalkState GPow} {gs : List SegOut} {nl : Nat → Nat}
    (hv : v.2.2.size ≤ v.2.1.steps) (hr : RunSegs (segMachine plan) p bs 0 v (some (s', gs))) (hm : mergeAll (segMachine plan) p bs segs 0 s' gs = some w)
    (hpos : 0 < gs.length) (hnl : ∀ k g, gs[k]? = some g → nl k = g.2.2.size) : w.2.2.size + lanesLen nl gs.length ≤ maxSteps := by
  obtain ⟨g1, -, g3⟩ := runSegs_get hr
  obtain ⟨h1, h2⟩ := mergeAll_ks hm
  have h3 := lanesLen_le hnl fun g hg ↦ by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
    obtain ⟨si, si', hw, -⟩ := g3 i g hi
    have h4 := segWalk_ks hw
    have h5 : (segInit si p bs (0 + i)).2.1.steps = 0 := rfl
    have h6 : (segInit si p bs (0 + i)).2.2.2.size = 0 := rfl
    dsimp only at h4
    omega
  have h4 := mergeAll_maxSteps gs (List.ne_nil_of_length_pos hpos) hm
  have h7 : s'.2 = v.2 := g1
  rw [h1, h7]
  rw [h7] at h2
  omega

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {nn : Nat → Nat} {hd : Nat → List Region}

/-- **`finish`'s states are few**: the run's and the outputs', from the cut's memory. -/
theorem AtFin.few (h : AtFin c s t yp p n es' bl own σ tb st) (hks : yp.2.2.size ≤ yp.2.1.steps)
    (K : FinCut c P σ l0 st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd) :
    (finG c P σ l0 st.data.dmem obl fx z).len0 +
      lanesLen (finG c P σ l0 st.data.dmem obl fx z).nl (finG c P σ l0 st.data.dmem obl fx z).L ≤ maxSteps := by
  obtain ⟨s', gs, w, R⟩ := h.ran K
  obtain ⟨_, _, _, _, _, _, _, O⟩ := R.objs.parts
  have hN : (finG c P σ l0 st.data.dmem obl fx z).len0 = w.2.2.size := O.steps.2.2.1.2
  have hL : (finG c P σ l0 st.data.dmem obl fx z).L = gs.length := R.len'.symm
  rw [hN, hL]
  refine dispatch_few hks R.run R.merged R.pos fun k g hg ↦ ?_
  obtain ⟨-, ⟨bs, hHeap⟩, -⟩ := R.fixed k g hg
  obtain ⟨_, _, _, _, _, _, _, _, -, -, hPt, -, -⟩ := hHeap
  obtain ⟨hl2, hlv2, -, -, -⟩ := hPt.lanes
  have w4 := hlv2.2.2.1
  rw [show SegRun.slot (ptrAt st.data.dmem (c.R + 24#64)) k + 560#64 + 16#64 = outA (ptrAt st.data.dmem (c.R + 24#64)) k + 576#64 by
    rw [BitVec.add_assoc]; rfl] at w4
  exact w4.2

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.dispatch_few
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.few
