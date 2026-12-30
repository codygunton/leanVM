module

public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Heavy

/-!
# What Prove's own call of `cpu::prove` gives the published run

`publish_start`: `prove_to_cpu_prove_k` ends at the call of `cpu::prove` with `SharedCall` and `ProgramApart`. They give `PublishStart`, the premise of `publish_run`, for a rate
that `cpu::prove` takes.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End (HeapBlock ProgramRepr)
open ProverX64V3Clmul.Shim (ProgramApart CpuProvePreGot)

public section

variable [Kraken.Labels] {tb cell : BitVec 64} {off S : Nat} {σs σ : RtState} {ms m : MachineData} {H : BitVec 64 → Prop} {rt : Runtime}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- **The ready state counts the threads' steps from any later state of the same run.** -/
theorem vocab_restart (h : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H) : (readyVocab tb cell off σ m).Sh.At σ m.dmem H := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  exact vocab_iff.2 ⟨M, t, { hv with thr := ThreadsStep.refl }, hH⟩

/-- **The published run's start at Prove's call of `cpu::prove`.** `hpath`: the linker places `hashmap_random_keys`' path string at an address other than `0`. -/
theorem publish_start [CallShape] (hpre : CpuProvePreGot callRepr rt S σ x program bl ρ m) (h : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H S σ program bl m)
    (ha : ProgramApart bl m) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpath : addrOf hrkPathError ≠ 0) :
    PublishStart rt tb off S x program bl ρ σ H m := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, hobj, hgot, -⟩ := id hpre
  have himg : ∀ r ∈ imageRegions proveImage tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ S 0 (fun _ ↦ False) 0 0 m q := fun r hr ↦
    (List.mem_append.mp hr).elim (fun hr ↦ h.image.held.held r (prove_sub_all.all hr)) fun hr ↦
      h.image.held.cells r (prove_sub_all.cells tb hr)
  have hl := h.image.imageLink hpath
  have hin : ∀ {q}, InRange (reg m .rsi) 216 q → ¬ InRange (reg m .rdi) 296 q := fun hq hx ↦
    Fragment.not_apart (hobj (reg m .rsi, 216) (by simp)).2.1 (hobj (reg m .rdi, 296) (by simp)).2.1 hq hx ha.res
  exact {
    pre := hpre
    rate := hρ
    shared := ⟨vocab_restart h.shared.1, h.shared.2⟩
    inputs := h.inputs
    image := {
      sub := setup_sub_prove
      link := {
        link := hl.link.of_sub prove_sub_all
        cellsNoWrap := fun r hr ↦ hl.cellsNoWrap r (prove_sub_all.cells tb hr)
        cellsGot := fun r hr ↦ hl.cellsGot r (prove_sub_all.cells tb hr)
        cellsOff := fun r hr c hc ↦ hl.cellsOff r (prove_sub_all.all hr) c (prove_sub_all.cells tb hc)
        cellsApart := fun a ha b hb ↦ hl.cellsApart a (prove_sub_all.locals ha) b (prove_sub_all.locals hb)
        path := hl.path }
      file := h.image.file.of_sub prove_sub_all
      loader := {
        got := fun l hx ↦ h.image.loader.got l (prove_sub_all.got hx)
        weak := fun l hx ↦ h.image.loader.weak l (prove_sub_all.weak hx)
        tls := fun l hx ↦ h.image.loader.tls l (prove_sub_all.tls hx)
        scratch := h.image.loader.scratch
        cxa := h.image.loader.cxa }
      image := fun r hr ↦ ⟨(himg r hr).1, fun q hq ↦ ⟨((himg r hr).2 q hq).1, ((himg r hr).2 q hq).2.1⟩⟩
      hole := h.hole
      stk := fun q hq ⟨r, hr, hx⟩ ↦ ((himg r hr).2 q hx).2.2 (.inr (.inr (.inr hq))) }
    objs := fun o ho q hq ⟨r, hr, hx⟩ ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact h.off q (.inl (.inr ⟨o, ho, hq⟩)) ⟨r, prove_sub_all.fixed hr, hx⟩
        · exact (h.shared.2 q (.inl (image_shared h.image.loader.scratch h.shared.1
            ⟨r, List.mem_append_left _ (prove_sub_all.writable hr), hx⟩))).2 o ho hq
      · exact (h.shared.2 q (.inl (image_shared h.image.loader.scratch h.shared.1
          ⟨r, List.mem_append_right _ (prove_sub_all.cells tb hr), hx⟩))).2 o ho hq
    stack := stackOff_of_bytes hrt fun q hq ↦ h.live q (.inl hq)
    got := hgot.2
    fixed := fun q hq ⟨r, hr, hx⟩ ↦ h.off q (.inr hq) ⟨r, prove_sub_all.fixed hr, hx⟩
    prog := fun q hq ↦ h.live q (.inr ⟨(reg m .rsi, 216), by simp, hq⟩)
    result := fun _ ↦ hin
    input := fun q hq ↦ h.live q (.inr ⟨(reg m .r8, 48), by simp, hq⟩)
    inputGot := ha.pubGot
    inputOff := fun q hq ↦ ⟨fun hx ↦ Fragment.not_apart (hobj (reg m .r8, 48) (by simp)).2.1 (hobj (reg m .rsi, 216) (by simp)).2.1 hq hx ha.pub,
      fun hx ↦ Fragment.not_apart (hobj (reg m .r8, 48) (by simp)).2.1 (hobj (reg m .rdi, 296) (by simp)).2.1 hq hx ha.pubRes⟩ }

end

#guard_axioms vocab_restart
#guard_axioms publish_start

end ProverAsm.Contract.Prove.EntryImage
