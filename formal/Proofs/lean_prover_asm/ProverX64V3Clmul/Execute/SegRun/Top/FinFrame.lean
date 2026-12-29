module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.SitePlaceDef
import ProverAsm.Heavy

/-!
# `finish`'s frame from the joined segments, where the model's merge succeeds (x86-64)

- `AtFin.finPass`: `AtFin.finIn` with `PassOff` beside its facts.
- `AtSite.withSd`: the pool at a cut with another stack for `drain`, which only has to fit.
- `fin_frame`: from the end of the segments' dispatch (`AtRan`, 2131), when the model's merge gives `w`, to `finish` (3625) with all that `finish` asks, or a failed
  allocation. The second half of an output's merge (`MergeWrites`) is a premise.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine LinksBy)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame InsMatch)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {s t yp w s' : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own lv : List Region}
  {σ : RtState} {tb : Option GPowHdr} {d : DataMem} {st : MachineState} {gs : List SegOut} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {Sd : Nat}

/-- **All that `finish` asks, from `AtFin`**: `AtFin.finIn`, and that `finish`'s passes leave the `Run` alone (`PassOff`). -/
theorem AtFin.finPass (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (S : AtSite c P σ l tb (bl ++ own) st.data.dmem) {z : StackParts} (hz : z.Fit (c.S + walkFrame) P.Sd) :
    ∃ obl fx sb, let F := finG c P σ l st.data.dmem obl fx z
      F.FinPre c.rt ∧ F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm st.data.dmem := by
  obtain ⟨obl, fx, sb, rh, Nr, hk, nk, hc, hl, X, N, pcs, n, hd, K, al⟩ := h.finCut h0 S hz
  have hF := K.finPre
  obtain ⟨e, hx, hC⟩ := h.passPre h0 K.parts (F := finG c P σ l st.data.dmem obl fx z) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, rfl⟩ hF
    K.passOff
  exact ⟨obl, fx, sb, hF, K.outsHeap, K.passOff, e, hx, hC, h.srcPcs rfl rfl hF.stack hF.rows, K.form al⟩

/-- **The pool at a cut with another stack for `drain`**, which only has to fit (`hs`). -/
theorem AtSite.withSd (h : AtSite c P σ l tb lv d) (hs : Sd + drainFrame + 232 ≤ c.S + walkFrame) : AtSite c { P with Sd := Sd } σ l tb lv d :=
  ⟨h.toPoolSite.withPlace hs rfl, h.inTask, h.clear⟩

/-- **From the joined segments (2131) to `finish` (3625)**, when the model's merge gives `w`; or a failed allocation. The outputs' array is the segments' run's (`hob`:
the code reads its address at the frame's word `536`); `hz`: the stacks of `finish`'s callees fit with the pool where the segments ran.

Premises that are not discharged here: `C`, the callees and the entry's facts; `hW`, **the second half of each output's merge**; `h0`, the call's own precondition at
its entry; `hlk`: the links' lists at the pass's head are within its steps. -/
theorem fin_frame {z : StackParts} {ob : BitVec 64} (C : Callees c) (hW : ∀ [ObPin], MergeWrites c)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ z.Fit (c.S + walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧
        F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem) st := by
  obtain ⟨P0, l0, S0, -⟩ := id hsi
  have hz0 := hz P0 l0 S0
  let _ : ObPin := ⟨(· = ob), False⟩
  -- the model's merge does not fail
  have hok : ¬ Failed c p n yp := by
    rintro (hx | ⟨s2, gs2, hx, hy⟩)
    · cases hr.det hx
    · cases hr.det hx
      cases hm.symm.trans hy
  refine (ran_atFin C hW h hlk (fun ob' h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2)) hsi False.elim).mono fun fin h1 ↦ ?_
  rcases h1 with (h1 | ⟨_, _, _, _, hF⟩) | ⟨bl', own', σ', tb', -, hA, ⟨P1, l1, S1, -⟩, hpin, -⟩
  · exact .inl (h1.elim id fun h2 ↦ absurd h2.1 hok)
  · exact absurd hF.failed hok
  have S := S1.withSd (Sd := P0.Sd) S0.ctx.stack.sd
  obtain ⟨obl, fx, sb, hf⟩ := hA.finPass h0 S hz0
  obtain ⟨s2, gs2, _, ob2, _, hx, -, hpos, -, -, -, -, -, h24, -, h16, -⟩ := hA.model
  cases hr.det hx
  have hL : wordOf fin.data.dmem (c.R + 16#64) 8 = gs.length := h16.2
  obtain rfl : ob2 = ob := hpin ob2 h24
  obtain ⟨it, hs⟩ := hA.slots
  refine .inr ⟨bl', own', σ', tb', _, l1, obl, fx, sb, hA.base.at', hA, S, hz0, ?_, hL, ?_, hs.mask, hA.ins, hf⟩
  · show BitVec.ofNat 64 (wordOf fin.data.dmem (c.R + 24#64) 8) = ob2
    rw [h24.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show 0 < wordOf fin.data.dmem (c.R + 16#64) 8
    rw [hL]
    exact hpos

end

#guard_axioms AtFin.finPass

#guard_axioms fin_frame

end ProverX64V3Clmul.Execute.SegRun.Top
