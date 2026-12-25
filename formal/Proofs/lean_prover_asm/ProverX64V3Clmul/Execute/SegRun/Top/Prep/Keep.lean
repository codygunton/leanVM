module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Launch
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Fit
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep

/-!
# `segments::run`'s dispatch's preparation (x86-64): what the launch gives the merge

`launch_keep`: `LaunchKeep` at `Launch`, from `Ready` and part (b)'s facts (`LaunchFacts`), and RBX,
the outputs' bytes (`hbx` of `launch_serial` and `launch_pool`). The outputs' block is none of the
prediction's, the bounds' and the table's: those are live at `Ready`, and it was handed out since
(`LaunchFacts.outNew`). The constant pools and `Prediction::args`' data are off `TABLE`'s memory by
`segments::run`'s precondition at `Ready` (`runRo`, `segRo`).

The predicted starts and arguments fit their words by `Pass.fit`, but for the cursors. OPEN: `hcur`,
that `start(b)`'s cursors are below `2 ^ 64` (`at2 + (b - 2) dcur`, `b < 2 ^ 28`). Producer: a bound
`2 ^ 36` on a stream's cursor at iteration 2's start (the entries popped), which the model does not
state.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions runRoData)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)
open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx}

/-- **The writable regions are pairwise apart.** -/
theorem wrs_pairwise (hL : Layout c) :
    (wrs c).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  have a : ∀ (i j : Nat) (x y : Region), i ∈ wIdx → i ≠ j → (baseRegions c)[i]? = some x →
      (baseRegions c)[j]? = some y → Apart x.1 x.2 y.1 y.2 := hL.apart
  refine List.Pairwise.cons (fun b hb ↦ ?_) (List.Pairwise.cons (fun b hb ↦ ?_)
    (List.Pairwise.cons (fun b hb ↦ ?_) (List.Pairwise.cons (fun b hb ↦ ?_)
      (List.pairwise_singleton _ _)))) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl | rfl | rfl
    · exact a 0 1 (c.R - 8#64, 2456) (c.res, 104) (by decide) (by decide) rfl rfl
    · exact a 0 3 (c.R - 8#64, 2456) (c.ma, 768) (by decide) (by decide) rfl rfl
    · exact a 0 4 (c.R - 8#64, 2456) (c.ra, 288) (by decide) (by decide) rfl rfl
    · exact a 0 5 (c.R - 8#64, 2456) (c.la, 24) (by decide) (by decide) rfl rfl
  · rcases hb with rfl | rfl | rfl
    · exact a 1 3 (c.res, 104) (c.ma, 768) (by decide) (by decide) rfl rfl
    · exact a 1 4 (c.res, 104) (c.ra, 288) (by decide) (by decide) rfl rfl
    · exact a 1 5 (c.res, 104) (c.la, 24) (by decide) (by decide) rfl rfl
  · rcases hb with rfl | rfl
    · exact a 3 4 (c.ma, 768) (c.ra, 288) (by decide) (by decide) rfl rfl
    · exact a 3 5 (c.ma, 768) (c.la, 24) (by decide) (by decide) rfl rfl
  · subst hb
    exact a 4 5 (c.ra, 288) (c.la, 24) (by decide) (by decide) rfl rfl

/-- **The writable regions and the call's blocks are disjoint.** -/
theorem wrs_disjoint (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (hso : Sofar c σ lv tb d)
    (hd : ProverAsm.Statement.TranscriptTier.Disjoint lv) :
    ProverAsm.Statement.TranscriptTier.Disjoint (wrs c ++ lv) := by
  refine ⟨fun x hx ↦ (List.mem_append.mp hx).elim (fun hx ↦ ?_) (hd.1 x),
    List.pairwise_append.mpr ⟨wrs_pairwise hL, hd.2, fun x hx y hy ↦
      live_apart_wrs hso (hso.live_of_lv hy) x hx⟩⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact frame_noWrap hL
  · exact hL.objs_noWrap x hx

/-- **What the environments read but `TABLE` is off its memory**, from `segments::run`'s
precondition: the constant pools (`runRo`), `Prediction::args`' data (`segRo`). -/
theorem ro_notTable {σ : RtState} {yp : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} {tb : Option GPowHdr} {d : DataMem}
    (hp : ExecOnce.SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp es bl tb (c.virt d))
    {q : BitVec 64} (hq : (∃ x ∈ runRoData, InRange (addrOf x.1) x.2.length q) ∨ ArgsFoot q) :
    ¬ TableMem tb q := by
  have key : ∀ x ∈ segRunRoRegions, InRange x.1 x.2 q → ¬ TableMem tb q := fun x hx h ↦ by
    obtain ⟨i, hi, e⟩ := InRange.exists h
    exact e ▸ ((hp.segRo.2.1 x hx).2.2.2 i hi).2.2.2.1
  rcases hq with ⟨x, hx, h⟩ | h | ⟨x, hx, h⟩
  · exact (hp.runRo.2.2 q ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩).2.1
  · exact key _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
  · rw [argsConsts_len x hx] at h
    exact key (addrOf x.1, 16) (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨x, hx, rfl⟩))) h

/-- **`LaunchKeep` at `Launch`**, and RBX the outputs' bytes, from `Ready` and part (b)'s facts.
`hcur` is OPEN (the module doc). -/
theorem launch_keep (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own bl' own' : List Region} {σ σ' : RtState}
    {tb : Option GPowHdr} {st0 st : MachineState} (hR : Ready c s t yp p n es' bl own σ tb st0)
    {it bp ob : BitVec 64} {hm : MemHdrs} {pg : Nat → BitVec 64}
    (hr : FxOk c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') bl)
    (hLa : Launch c s t yp p n es' bl' own' σ' tb st)
    (hF : LaunchFacts c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') ob pg bl' own' σ' st.data) (hsub : ∀ b ∈ own, b ∈ own')
    (hcur : ∀ b ∈ Pass.bs n c.threads, ∀ x ∈ (p.start b).cursors, x < 2 ^ 64) :
    LaunchKeep c yp p n ob pg (c.es0 ++ es') bl' own' σ' tb st.data.dmem ∧
      reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads) := by
  have hso := hLa.base.sofar
  obtain ⟨v, hv, -⟩ := hR.pass
  obtain ⟨hargs, hst⟩ := hv.fit
  -- a block live at `Ready` is not the outputs'
  have hne : ∀ x ∈ σ.live, x ≠ outBlock c n ob := fun x hx e ↦ by
    have h : outBlock c n ob ∈ σ.live := by
      rw [← e]
      exact hx
    exact hF.outNew h
  have howl : ∀ x ∈ own, x ∈ σ.live := fun x hx ↦ (hR.ownLive x hx).1
  refine ⟨{
    keep := {
      env := hLa.env
      fit := ⟨fun b hb ↦ ⟨(hst b hb).1, (hst b hb).2, hcur b hb⟩, hargs⟩
      out := hF.out
      pred := ?_
      bounds := ?_
      segs := hLa.segs
      outVec := hF.outVec
      table := ⟨_, hF.table, hF.tableOwn, fun x hx ↦ hne x (hr.sofar.live_of_lv (hr.tableLv x hx))⟩
      roTable := fun q hq ↦ ro_notTable hR.pre hq
      disj := hLa.ownApart
      objs := ⟨?_, fun i hi ↦ hso.stack_mapped (hso.frame_stack (inRange_base_add hi)),
        fun i hi ↦ (hso.obj_safe hL (ma_obj c) (inRange_base_add hi)).1.2,
        fun i hi ↦ (hso.obj_safe hL (r := (c.ra, runBytes)) (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)) (inRange_base_add hi)).1.2⟩ }
    objs := hF.objs
    pages := ?_ }, hF.rbx⟩
  · obtain ⟨hc, hd, ha, h1, h2, h3, h4, h5⟩ := hR.pred
    obtain ⟨k1, k2⟩ := hF.go.pred hL hr.sofar h1 h2 (fun b hb ↦ howl b (h3 hb))
      (fun b hb ↦ howl b (h4 hb)) fun b hb ↦ howl b (h5 hb)
    refine ⟨hc, hd, ha, k1, k2, fun b hb ↦ hsub b (h3 hb), fun b hb ↦ hsub b (h4 hb),
      fun b hb ↦ hsub b (h5 hb), fun x hx ↦ hne x (howl x ?_)⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact (List.mem_append.mp hx).elim (fun h ↦ h3 h) fun h ↦ h4 h
    · exact h5 hx
  · obtain ⟨bp', h1, h2, h3, h4, -⟩ := hR.bounds
    refine ⟨bp', hF.go.word (o := 112) h1 fun i hi ↦ by unfold KeepO; omega,
      hF.go.word (o := 80) h2 fun i hi ↦ by unfold KeepO; omega, fun j hj ↦
        (h3 j hj).of_agree fun i hi ↦ ?_, hsub _ h4, hne _ (howl _ h4)⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hF.go.live_eq hL hr.sofar (howl _ h4)
      (inRange_base_add (show 8 * j + i < 8 * (segmentCount n c.threads + 1) by omega))
  · rw [List.append_assoc]
    exact wrs_disjoint hL hso hLa.ownApart
  · intro pt hpt i hi
    have e : pt = hm.pt.ptr := BitVec.eq_of_toNat_eq (hpt.2.symm.trans hF.pt.1.2)
    rw [e]
    exact hF.pt.2 i hi

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
