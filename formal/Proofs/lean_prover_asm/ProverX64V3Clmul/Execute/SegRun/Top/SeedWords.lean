module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoin
public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Seed
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ToLaunch
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Worker
import ProverX64V3Clmul.Execute.SegRun.Top.FinObjs
import ProverAsm.Heavy

/-!
# A dispatch of `segments::run`: the launch, the setup's end and the join in the statement's words (x86-64)

- `LaunchSeed`: the launch (2006), with what the workers read (`CapturesAt`); `JoinedEvents`: the join (2131), where the slots hold the model's segments. The words are those of the statement,
  and a control that compares the two is their user;
- **`LaunchedAt.seed`**: `LaunchedAt` gives `LaunchSeed`, for a call with its layout and the counts at the loop's head;
- **`ColdStart.setup`**: `ColdStart` at 2028 gives `ColdSetupAt`;
- **`EventsJoined.events`**: `EventsJoined` gives `JoinedEvents`, where the model's segments succeed. The passes have `EventsJoined` and `ColdStart`, not these words.

**Not said.** After a setup the call goes on in `coldCtx`, which starts at the setup's end, and not in `Ctx.rebase` of the first call: so there `JoinedEvents` compares the memory with that of the setup's end.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver reach segmentCount parLo)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- The outputs' slots from `ob` hold the segments `gs`, each in its place. -/
def JoinedSlots (ob : BitVec 64) (gs : List SegOut) (d : DataMem) : Prop :=
  ∀ i g, gs[i]? = some g → SegRun.SlotAt d (SegRun.slot ob i) (some g)

/-- **What the workers read at the launch**: the task flag's address, the count of the segments, the environment, the segments' bounds, the prediction, the starts of the parallel part, the outputs' array, and
the pages' copy. -/
def CapturesAt [Host] (c : SegRun.Top.Ctx) (yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (ob : BitVec 64) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop :=
  let d := st.data.dmem
  let L := segmentCount n c.threads
  let bs := Pass.bs n c.threads
  (∃ it, HeadSlots c it d ∧ it = σ.tls 0 + addrOf inTaskDtpoffLabel) ∧
  reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * L) ∧
  WordAt d (c.R + 72#64) 8 L ∧
  RunEnv c σ tb d ∧ ArgsEnv c σ d ∧
  (∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2) ∧
  (∃ bp : BitVec 64,
    WordAt d (c.R + 112#64) 8 bp.toNat ∧ SegRun.WorkerEnvAt d (launchEnv c ob bp) bs.length ∧
    ∀ j < bs.length, WordAt d (bp + BitVec.ofNat 64 (8 * j)) 8 (bs.getD j 0)) ∧
  (∃ hc hd ha, SegRun.PredAt d (c.R + 328#64) hc hd p ∧
    SegRun.ArgsAt d (c.R + 384#64) ha p.args) ∧
  SegRun.ParLoAt d (c.R + 768#64) (parLo p bs) ∧
  (∃ (h : Hdrs) (buf : List Region),
    h.ob = ob ∧ h.cap = L ∧ OwnHeld c yp own (fun _ ↦ False) h buf d) ∧
  ∃ (h cp : VecHdr) (pg : Nat → BitVec 64), ∃ ctrl ht,
    SegRun.MemAt d c.ma h pg ctrl ht yp.1 ∧
    VecHdrAt d (c.R + 776#64) cp yp.1.pages ∧
    (∀ b ∈ cp.block 8, b ∈ own ∧ b ≠ (ob, SegRun.outBytes * L)) ∧
    ∀ i < yp.1.pages,
      WordAt d (cp.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat ∧
      (pg i, WalkMem.pageBytes) ∈ bl

/-- **The launch of a dispatch** (2006), before any claim runs. -/
def LaunchSeed [Host] (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64) (st : MachineState) : Prop :=
  Base c 2006 σ (bl ++ own) tb st ∧
  (∃ y, Pass c s t p n y ∧ yp = (execDriver c.plan).prepare y (reach p n)) ∧
  PassE c p n yp es ∧ Prep.CountsBy s ∧
  MergeKeep c yp p n ob bl own σ tb st.data.dmem ∧
  ObjsHeld c σ tb st.data.dmem yp (c.es0 ++ es) bl ∧
  CapturesAt c yp p n ob bl own σ tb st

/-- **The join of a dispatch** (2131): the merge's cut, the pool, the segments' runs, and the outputs' slots with the model's segments `gs`. -/
def JoinedEvents [Host] (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64) (gs : List SegOut) (st : MachineState) : Prop :=
  Merge.AtRan c s t yp p n es bl own σ tb st ∧
    (∃ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem) ∧
    WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧
    (∃ pg obl, RanSegs c yp p n ob pg obl own st.data.dmem) ∧
    JoinedSlots ob gs st.data.dmem

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ σ1 : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {st w : MachineState}

/-- **The launch with the words of the statement.** -/
theorem LaunchedAt.seed (h : LaunchedAt c s t yp p n es bl own σ tb ob st) (hL : Layout c) (hcnt : Prep.CountsBy s) : LaunchSeed c s t yp p n es bl own σ tb ob st := by
  obtain ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, hLa, hP, hr, hF, hK, hbx, h112⟩ := h
  have ht : σ.tls = c.σ0.tls := hLa.base.sofar.threads.1
  have N := Prep.LNow.of_facts hL hr hF
  obtain ⟨h, buf, hH, e1, e2⟩ := hK.held
  obtain ⟨it', hs⟩ := hLa.slots
  obtain ⟨hc, hd, ha, h1, h2, -⟩ := hK.keep.pred
  obtain ⟨bp', k1, -, k3, -⟩ := hK.keep.bounds
  obtain rfl : bp' = bp := BitVec.eq_of_toNat_eq (k1.2.symm.trans h112.2)
  obtain ⟨ph, ctrl, tt, hM⟩ := hF.mem
  obtain ⟨cp, hcp, -, hw⟩ := N.copy
  have hcp : ProverAsm.Statement.TranscriptTier.VecHdrAt st.data.dmem (c.R + 776#64) cp yp.1.pages := hcp
  obtain ⟨_, hv⟩ := hH.pages
  obtain rfl := SegWalk.vecHdr_unique hv hcp
  refine ⟨hLa.base, hLa.pass, hLa.passE, hcnt, hK.keep, hK.objs, ⟨it', hs, ?_⟩, hbx, hLa.segs, hLa.env.1, hLa.env.2, hLa.ownLive, ⟨bp', h112, ?_, ?_⟩, ⟨hc, hd, ha, h1, h2⟩,
    ?_, ⟨h, buf, e1, e2, hH⟩, ph, h.hp, pg, ctrl, tt, hM, hcp, fun b hb ↦ ?_, fun i hi ↦ ⟨hw i hi, (hF.pgs i hi).1⟩⟩
  · rw [ht]
    exact hP.it_eq hs
  · rw [Prep.bs_len]
    exact hF.env
  · intro j hj
    rw [Prep.bs_len] at hj
    exact k3 j hj
  · have h' : SegRun.ParLoAt st.data.dmem (c.R + 768#64) (Prep.parLo32 (SegRun.own32 p ((Pass.bs n c.threads).getD 0 0)
      ((Pass.bs n c.threads).getD (ProverAsm.Model.Segments.segmentCount n c.threads) 0))) := hF.parLo
    rw [Prep.parLo32_fit hK.keep.fit.1] at h'
    exact h'
  · -- the copy's block: by name among the function's, and not the outputs'
    have hx : b ∈ h.vecs := by
      unfold Hdrs.vecs
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr hb))))
    refine ⟨(hH.mem b).mpr (.inl (List.mem_append_left _ hx)), fun e ↦ ?_⟩
    have hn := (List.nodup_append'.1 hH.nodup).1
    unfold Hdrs.vecs at hn
    simp only [List.append_assoc] at hn
    refine (List.nodup_append'.1 hn).2.2 (List.mem_singleton_self _) (List.mem_append_left _ (?_ : (h.ob, SegRun.outBytes * h.cap) ∈ h.hp.block 8))
    rw [e1, e2, ← e]
    exact hb


/-- **The setup's end (2028) with the words of the statement.** The new blocks are those that are live there and were not at the launch. -/
theorem ColdStart.setup {I : ProverAsm.Contract.Prove.EntryImage.Image} {P : PoolPlace} {off : Nat} {line : BitVec 64 × Nat} {lv : List Region} (h : ColdStart I c P σ σ1 off line lv tb st.data.dmem w.data.dmem) (hw : c.At 2028 w) :
    ColdSetupAt c σ σ1 (σ1.live.filter fun b ↦ decide (b ∉ σ.live)) st w := by
  refine ⟨⟨lv, tb, h.before⟩, hw, fun b hb ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
    exact ⟨h1, of_decide_eq_true h2⟩
  · rw [h.before.threads.1]
    exact h.step

/-- **The join with the words of the statement**, where the model's segments succeed. -/
theorem EventsJoined.events {s' : WalkState GPow} {gs : List SegOut} (h : EventsJoined c s t yp p n es ob st) (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) :
    ∃ bl own σ tb, JoinedEvents c s t yp p n es bl own σ tb ob gs st :=
  let ⟨bl, own, σ, tb, h1, _, _, h2, h3, h4⟩ := h
  ⟨bl, own, σ, tb, h1, h1.ran.site, h2, h3, h4 s' gs hrun⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.LaunchedAt.seed
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ColdStart.setup
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.EventsJoined.events
