module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryShared
public import ProverX64V3Clmul.Execute.ExecOnce.TopoKnown
import ProverAsm.Heavy

/-!
# The image at a point of `execute_once`, for the real runtime (x86-64)

`imageHere_at`: at a point of the walk, where the runtime with the shared memory is at `view r H'`, the image is in memory for the real runtime at `r`
(`ImageHere`), as at the entry. Its fixed bytes are none of the shared memory's (`hfix`), so the runtime never gets them. Its statics and the dispatcher's
thread-locals are shared memory in no live block (`ExecVocab.known`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

variable [Kraken.Labels] {V V' : ExecVocab} {I : Image} {rt : Runtime} {S n n' : Nat} {σ r : RtState} {H H' : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}
  {program : ProverAsm.Model.Shim.Program} {m d : MachineData} {B : List (BitVec 64 × Nat)}

/-- **The image at a point `d` of the walk.** `hrt`: the runtime there; `hs`: the shared memory's state there; `hk`: the data memory of the entry but the
runtime's is there; `hsame`: the image's fixed bytes are as at the entry; `hstk`: the image is off the stack of the call that runs at `d`. -/
theorem imageHere_at {Q : DataMem → Prop} {hQ : ∀ {d d'}, TopoIs d d' → Q d → Q d'} (hI : ImageHere I n σ tb off m) (hfix : ∀ q, InRegions I.fixed q → ¬ H q)
    (hrt : (onceCall V rt S σ H program m).fr.RtNow (view r H' fun _ ↦ False) B d)
    (hs : (V'.known (InRegions (I.writable ++ I.cells tb)) Q hQ).Sh.At r d.dmem H')
    (hk : (onceCall V rt S σ H program m).fr.Keeps d) (hsame : ∀ q, InRegions I.fixed q → d.dmem.get? q = m.dmem.get? q)
    (hstk : ∀ q, scratchRet d n' q → ¬ InRegions (imageRegions I tb) q) : ImageHere I n' r tb off d := by
  have src : ∀ {g : BitVec 64 × Nat}, g ∈ imageRegions I tb → ∀ {q}, InRange g.1 g.2 q → ¬ SrcByte σ m q := fun hg _ hq hx ↦ by
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact ((hI.image _ hg).2 _ hq).1 hx
    · exact isNone_absurd (BarFix.mapped (hI.image _ hg).1 hq) hx
    · exact ((hI.image _ hg).2 _ hq).2 b hb hx
  have key : ∀ {g : BitVec 64 × Nat}, g ∈ imageRegions I tb → ∀ {q}, InRange g.1 g.2 q →
      (d.dmem.get? q).isSome ∧ ¬ r.own q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q := fun {g} hg q hq ↦ by
    have hsrc := src hg hq
    have kept : InRegions (I.writable ++ I.cells tb) q → (d.dmem.get? q).isSome ∧ ¬ r.own q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q := fun hq ↦ by
      obtain ⟨h1, h2⟩ := hs.2.2 q hq
      exact ⟨(V'.Sh.off hs.1 q h1).1, (V'.Sh.off hs.1 q h1).2.1, h2⟩
    have hf : InRegions I.fixed q ∨ InRegions (I.writable ++ I.cells tb) q := by
      rcases List.mem_append.1 hg with hg | hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact .inl ⟨g, hg, hq⟩
        · exact .inr ⟨g, List.mem_append_left _ hg, hq⟩
      · exact .inr ⟨g, List.mem_append_right _ hg, hq⟩
    rcases hf with hf | hf
    swap
    · exact kept hf
    have hH := hfix q hf
    -- a fixed byte is none of the walk's runtime at the entry, so none later
    have hno : ¬ (view σ H fun _ ↦ False).own q := fun ho ↦ by
      rcases ho with ho | (ho | ⟨b, hb, -, ho⟩) | ho
      · exact hsrc (.inl ho)
      · exact hH ho
      · exact hsrc (.inr (.inr ⟨b, hb, ho⟩))
      · exact ho
    have hmap := BarFix.mapped (hI.image _ hg).1 hq
    have hno' : ¬ (view r H' fun _ ↦ False).own q := fun ho ↦ (hrt.own q ho).elim hno fun hu ↦ isNone_absurd hmap hu
    refine ⟨hk.getRt hno hmap, fun ho ↦ hno' (.inl ho), fun b hb hin ↦ ?_⟩
    by_cases hm : Meets H' b
    · exact hno' (.inr (.inl (.inr ⟨b, hb, hm, hin⟩)))
    · rcases (hrt.live b).1 (mem_view.2 ⟨hb, hm⟩) with hb' | hb'
      · obtain ⟨i, hi, rfl⟩ := range_exists hin
        rcases ((hrt.handed b hb').2.2 i hi).1 with ho | ho | ho
        · exact hno ho
        · exact isNone_absurd hmap ho
        · exact ho
      · exact hsrc (.inr (.inr ⟨b, (mem_view.1 hb').1, hin⟩))
  have same : ∀ g ∈ I.fixed, ∀ q, InRange g.1 g.2 q → d.dmem.get? q = m.dmem.get? q := fun g hg q hq ↦ hsame q ⟨g, hg, hq⟩
  exact
    { sub := hI.sub
      link := hI.link
      file := hI.file.of_same same
      loader := hI.loader.of_same same
      image := fun g hg ↦ ⟨fun i hi ↦ (key hg (inRange_add hi)).1, fun q hq ↦ (key hg hq).2⟩
      hole := hI.hole.of_kept hrt.hole
      stk := hstk }

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.imageHere_at
