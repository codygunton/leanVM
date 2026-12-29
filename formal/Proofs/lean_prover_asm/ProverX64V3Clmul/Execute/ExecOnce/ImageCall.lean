module

public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.SegHist
import ProverAsm.Heavy

/-!
# The loaded image at the call of `execute_once` (x86-64)

`ExecLoaded` holds at the entry of `prove`; the run never writes the image's read-only bytes, so it holds at each call too (`ExecLoaded.at_call`), with
the hole `[2^62, 2^63)`, which no call maps. From it, for the call that `ExecuteOncePre` describes: the image's fields of `PlanSite`
(`PlanSite.of_image`) and `LabsRo`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Statement (Input)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage

public section

theorem cov_labs [Kraken.Labels] : ∀ r ∈ (labRs : List Region), Cov r := by
  unfold labRs
  simp only [List.forall_mem_cons]
  exact ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), fun _ h ↦ absurd h List.not_mem_nil⟩

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {tb : BitVec 64} {off : Nat} {PR : ProgramRepr} {rt : Runtime}
  {S : Nat} {H : BitVec 64 → Prop} {x : Input} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}

/-- **`LabsRo` from the image.** -/
theorem ExecLoaded.labs (h : ExecLoaded Z σ0 m0 tb off) : LabsRo Z σ0 m0 := fun q hq ↦ by
  rcases hq with hq | hq
  · exact (h.place (cov_labs _ List.mem_cons_self)).2 q hq
  · exact (h.place (cov_labs _ (List.mem_cons_of_mem _ List.mem_cons_self))).2 q hq

/-- **`PlanConsts` from the image.** -/
theorem ExecLoaded.planConsts (h : ExecLoaded Z σ0 m0 tb off) : PlanJob.PlanConsts m0.dmem := by
  refine ⟨?_, h.bytesAt (o := 8) (by decide +kernel), h.bytes (by decide +kernel), h.align (by decide +kernel), h.pools (by decide +kernel)⟩
  have := h.slot (l := SegRun.Args.emptyTableLabel) (o := 0) (l' := SegRun.Args.emptyGroupLabel) (by decide +kernel)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **The image at a call of the run.** -/
theorem ExecLoaded.at_call (h : ExecLoaded Z σ0 m0 tb off) (hr : RunSeg Z σ0 m0 σ m) :
    ExecLoaded (HeapByte Z σ0 m0) σ m tb off := by
  have same : ∀ r ∈ execImage.fixed, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = m0.dmem.get? q := fun r hr' q hq ↦ hr.same q (h.off q ⟨r, hr', hq⟩)
  have hmap : ∀ r ∈ execImage.fixed, Mapped m.dmem r.1 r.2 := fun r hr' i hi ↦ by
    rw [same r hr' _ (inRange_add hi)]
    exact h.mapped r hr' i hi
  refine ⟨h.link, h.file.of_same same, hmap, h.loader.of_same same, fun q hq hx ↦ ?_, hr.holeUnmapped h.hole, h.tableAt, h.tablePos, h.code⟩
  rcases hx with hx | hx | hx | hx
  · exact h.off q hq (hr.back (.inl hx))
  · obtain ⟨r, hr', hq⟩ := hq
    have := BarFix.mapped (hmap r hr') hq
    rw [Option.isNone_iff_eq_none] at hx
    rw [hx] at this
    cases this
  · exact h.off q hq (hr.back (.inr (.inr (.inl hx))))
  · exact h.off q hq hx

variable (h : ExecLoaded Z σ0 m0 tb off) (hp : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x p bl seg m)
include h hp

/-- **A constant of the image is an area of the call.** -/
theorem ExecLoaded.area {r : Region} (hr : Cov r) : (onceCall V rt S σ H p m).fr.Area r.1 r.2 := by
  have hoff : ∀ i < r.2, ¬ HeapByte Z σ0 m0 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ (h.place hr).2 _ (inRange_add hi)
  refine area_of_bytes hr.1 (hr.noWrap h.link) fun i hi ↦ ⟨?_, fun hx ↦ ?_, fun hx ↦ hoff i hi (hp.run.2 _ (.inl hx))⟩
  · rw [hp.run.1.same _ (hoff i hi)]
    exact (h.place hr).1 i hi
  · exact hx.elim (fun hx ↦ hoff i hi (hp.run.1.back (.inl hx))) fun hx ↦ hoff i hi (hp.held _ (hx.resolve_right id))

/-- What the call writes for its caller is apart from the image. -/
theorem ExecLoaded.offWr {o : Region} (ho : o ∈ onceWr m) (h0 : 0 < o.2) {r : Region} (hr : Cov r) : Apart o.1 o.2 r.1 r.2 :=
  apart_of_bytes (hp.objs o (List.mem_append_left _ ho)).2.1 (hr.noWrap h.link) h0 hr.1 fun q h1 h2 ↦
    (h.place hr).2 q h2 (hp.run.2 q (.inr ⟨o, ho, h1⟩))

/-- **The image's fields of `PlanSite`** at the call, but for `EoImage.here` (`hI`), which also has the image's writable part and the thread-locals. -/
theorem ExecLoaded.site (hI : ImageHere proveImage (S + frameSize) σ tb off m) :
    PlanJob.EoImage (onceCall V rt S σ H p m) tb off σ ∧ EoLabRo (onceCall V rt S σ H p m) ∧ PlanJob.EoPlanRo (onceCall V rt S σ H p m) ∧
      EoVt (onceCall V rt S σ H p m) ∧ NoWrap (addrOf Disp.eoK.vt) (vtableCall + 8) := by
  have hc := h.at_call hp.run.1
  have vt : Cov (addrOf Disp.eoK.vt, vtableCall + 8) := cov_label (by decide +kernel)
  have vs : Cov (addrOf Disp.eoK.vt + BitVec.ofNat 64 vtableCall, 8) := cov_of (by decide +kernel)
  have sub : ∀ q, InRegions proveImage.fixed q → InRegions execImage.fixed q := fun q ⟨r, hr, hq⟩ ↦ ⟨r, (Image.sub_add_left proveImage execOnly).fixed hr, hq⟩
  refine ⟨⟨hI, fun q hq ↦ ⟨fun hx ↦ ?_, fun b hb hx ↦ ?_⟩⟩, ?_, ⟨hc.planConsts, fun r hr ↦ h.area hp (cov_plan r hr), fun r hr ↦ (cov_plan r hr).got h.link⟩,
    ⟨⟨hc.slot (by decide +kernel), vt.noWrap h.link⟩, h.area hp vs⟩, vt.noWrap h.link⟩
  · exact h.off q (sub q hq) (hx.elim (fun hx ↦ hp.run.1.back (.inl hx)) fun hx ↦ hp.held _ (hx.resolve_right id))
  · exact h.off q (sub q hq) (hp.run.1.back (.inr (.inr (.inl ⟨b, (mem_view.1 hb).1, hx⟩))))
  · have a1 : Cov (addrOf anon15, 32) := cov_labs _ List.mem_cons_self
    have a2 : Cov (addrOf lcpi0, 16) := cov_labs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hres : (reg m .rdi, 296) ∈ onceWr m := by simp [onceWr]
    have hvec : (reg m .r9, 24) ∈ onceWr m := by simp [onceWr]
    refine { table := h.area hp a1, lcpi := h.area hp a2, res := fun r hr ↦ h.offWr hp hres (Nat.succ_pos _) (cov_labs r hr),
             vec := fun r hr ↦ h.offWr hp hvec (Nat.succ_pos _) (cov_labs r hr), tmpl := ⟨?_, fun i hi ↦ ?_⟩, pool := hc.bytes (by decide +kernel),
             align := h.align (by decide +kernel) }
    · have := hc.slot (l := anon15) (o := 0) (l' := anon14) (by decide +kernel)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact hc.word (by decide) ((show ∀ i < 3, bytesIn execImage anon15 (8 * (i + 1)) (leBytes 8 0) = true by decide +kernel) i hi)

end

end

#guard_axioms ExecLoaded.at_call
#guard_axioms ExecLoaded.site
#guard_axioms ExecLoaded.labs

end ProverX64V3Clmul.Execute.ExecOnce
