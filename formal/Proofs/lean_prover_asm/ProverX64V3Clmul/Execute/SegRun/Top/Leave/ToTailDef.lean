module

public import ProverAsm.Commit.X64.Merkle.Eval
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropDef

/-!
# Part of `ToTail` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Leave.ToTail`:
`carry`, `move`, `segs_ne`, `of_sofar`, `base_wf`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg reach segmentCount execDriver)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise)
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
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
