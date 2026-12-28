module

public import Elf.X64.Sym.Access
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Walk
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Commit.X64.Merkle.Eval
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Runtime.X64.CallR
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.LoopEntry
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Launch.Indep
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadIn
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop

/-!
# `segments::run`'s tail (x86-64): from the outputs' last drop to it

`DropsDone` is the cut at 4690, where the loop that drops the outputs ends (`Pool.FinishCall.finish_to_drops`): the dispatch merged,
the objects hold its result with the segments' rows, and the function's blocks are the named ones (`OwnHeld`), none an output's.

- `DropPost.carry`: `Carry` from `DropPost`; `StatOff` is part of `Sofar` (`StatOff.of_sofar`);
- `DropsDone.to_tail`: BPL is set, to the tail's cut `TailAt` (4693).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Dispatch RunSegs SegsCountRows reach segmentCount execDriver segMachine)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt TableMem)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets leaf_pc)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutDropSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise)
open ProverX64V3Clmul.Trace (ofNat_toNat')
@[expose] public section
/-- 4690's shape: BPL set. -/
def setSp : List LSpec :=
  [⟨[], .at 4693, [], [(.rsp, .ptr 0 8), (.rbp, .bin .merge .W8 (.reg .rbp) (.lit 1))]⟩]
end
section
set_option Elab.async false
sym_walk wSet := run code jumpTargets [4693] 4690 frS
theorem set_meets : ∃ lv, run code jumpTargets [4693] 4690 frS = some lv ∧
    meets lv setSp = true := ⟨_, wSet, by decide⟩
end
public section
variable [Host] {c : Ctx} {s t yp w : WalkState GPow} {p : Prediction Arg} {n i : Nat}
  {es es' : List ProverAsm.Model.Trace.Emit} {bl own lv : List Region} {σ : RtState}
  {tb : Option GPowHdr} {d : DataMem} {st st' : MachineState}
/-- **`StatOff` is part of `Sofar`.** -/
theorem StatOff.of_sofar (h : Sofar c σ lv tb d) : StatOff c tb d :=
  ⟨fun q hq ↦ (h.image q hq).2, h.dispOff.1, h.dispOff.2⟩
/-- **`Carry` where the outputs are dropped** (`DropPost`). -/
theorem DropPost.carry (h : DropPost c yp n i w es bl own σ tb st) (hgo : GoOk c yp (c.es0 ++ es'))
    (hn : segmentCount n c.threads ≠ 0) :
    ∃ buf, Carry c yp (c.es0 ++ es') bl own buf [] σ tb st.data.dmem := by
  obtain ⟨hh, buf, hH, h24, h192, ecap⟩ := h.held
  have hla := h.base.sofar.apart
  have hsub : ∀ b ∈ hh.all yp.1.g buf, b ∈ own := fun b hb ↦ (hH.mem b).mpr (.inl hb)
  obtain ⟨hdb, -, hdx⟩ := LoopEntry.disjoint_append_iff.mp h.disj
  have hall : Disjoint (hh.all yp.1.g buf) :=
    ⟨fun b hb ↦ (hla.2.2 b (h.ownLive b (hsub b hb)).1).2.1, hH.nodup.imp_of_mem fun ha hb hne ↦
      apart_of_pairwise hla.2.1 (h.ownLive _ (hsub _ ha)).1 (h.ownLive _ (hsub _ hb)).1 hne⟩
  refine ⟨buf, h.env, .of_sofar h.base.sofar, hgo, hH.len, hH.flag, hh, ⟨hH.table, hH.pages, hH.cursors,
    hH.steps, hH.args, ⟨h192, ecap ▸ hn⟩, h24, hH.bounds⟩, fun b ↦ ?_, ?_⟩
  · rw [hH.mem b, or_false]
    simp only [Hdrs.all, List.mem_append, List.not_mem_nil, or_false]
  · rw [List.append_nil]
    exact LoopEntry.disjoint_append_iff.mpr ⟨hdb, hall, fun a ha b hb ↦ hdx a ha b (hsub b hb)⟩
/-- `DropPost` at another directive, memory the same. -/
theorem DropPost.move (h : DropPost c yp n i w es bl own σ tb st) {i' : Nat} (hat : c.At i' st')
    (hdf : st'.data.df = false) (hd : st'.data.dmem = st.data.dmem) :
    DropPost c yp n i' w es bl own σ tb st' := by
  obtain ⟨⟨-, -, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := h
  rw [← hd] at h1 h2 h3 h4 h5 h8
  exact ⟨⟨hat, hdf, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩
/-- The frame's environment at a cut. -/
theorem base_wf {st : MachineState} (h : Base c i σ lv tb st) (r : Nat) :
    (frEnv c st.data r).WFRo := by
  have hso := h.sofar
  refine frEnv_wf ⟨fun j hj ↦ hso.stack_mapped (hso.frame_stack
    (ProverAsm.Commit.X64.inRange_add _ hj)), ?_⟩
  obtain ⟨-, hR8, -, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2 ⊢
  rw [hR8]
  omega
/-- A pass dispatches to some segment. -/
theorem segs_ne (h : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)) :
    segmentCount n c.threads ≠ 0 := by
  obtain ⟨v, hv, -⟩ := h
  have := (ProverAsm.Model.Segments.prep_segs hv.prep).1
  omega
end
@[expose] public section
/-- **The outputs are dropped** (4690): the objects hold `w`, the dispatch's result, with the segments' steps `es''`, the emits of
their rows; the function's blocks are the named ones (`DropPost.held`). -/
structure DropsDone [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  model : ∃ w es'', DropPost c yp n 4690 w (c.es0 ++ es' ++ es'') bl own σ tb st ∧
    Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧
    ∃ s' gs rows, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s' (fun _ ↦ 0) rows ∧
      es'' = rows.map (·.emit)
end
public section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState}
/-- **From 4690 to the tail** (4693): BPL is set, for `testb %bl, %bl` at 4717; memory is the same. -/
theorem DropsDone.to_tail (hp : Placed code c.k) (h : DropsDone c s t yp p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.dmem = st.data.dmem ∧ ∃ buf, TailAt c s t yp p n es' bl own buf σ tb st') st := by
  obtain ⟨hpass, hpassE, w, es'', hP, hdisp, hrows⟩ := h
  have hwf := base_wf hP.base 0
  refine walk_meets hp set_meets hwf (r := 0) rfl rfl hP.base.at'.1 (frEnv_match hP.base.at'.2)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, -, hpc⟩ := hl
  simp only [setSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hP1 : DropPost c yp n 4693 w (c.es0 ++ es' ++ es'') bl own σ tb st1 :=
    DropPost.move hP ⟨leaf_pc his rfl hpc,
      (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _)⟩
      (hM.df.trans hP.base.df) (hM.dmem_eq_ro hwf his.2.2.1)
  obtain ⟨buf, hT⟩ := DropPost.carry hP1 hpassE.1 (segs_ne hpass)
  refine .done _ ⟨hM.dmem_eq_ro hwf his.2.2.1, buf, hP1.base, hpass, hpassE, hP1.slots, hT,
    .inr ⟨?_, w, es'', hdisp, hP1.objs, hrows⟩⟩
  rw [his.reg hM (r := .rbp) (v := .bin .merge .W8 (.reg .rbp) (.lit 1)) (by simp)]
  show ((reg st.data .rbp).replaceLow (low .W8 (BitVec.ofNat 64 1))).setWidth 8 = 1#8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ProverAsm.Commit.X64.Merkle.toNat_replaceLow8, toNat_low]
  simp only [Width.bits, BitVec.toNat_ofNat]
  omega
end
#guard_axioms DropsDone.to_tail
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
