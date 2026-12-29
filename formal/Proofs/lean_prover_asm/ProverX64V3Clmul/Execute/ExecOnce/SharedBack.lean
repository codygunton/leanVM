module

public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverAsm.Contract.Prove.RtMove
import ProverAsm.Heavy

/-!
# Code of a walk that runs at the real runtime (x86-64)

A walk at the runtime that owns the shared memory (`sharedRt`) says nothing of this memory. A dispatch reads and writes it, so its proof runs at the real runtime.
`rtNow_back`: **the walk's runtime after such a part** (`RtMove`), where the shared state holds again with the memory `H'`; the blocks `bs` are new blocks of the
walk's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-! ## The walk's runtime -/

section
variable [Kraken.Labels] {f : Fr} {Sh : Shared} {rt : Runtime} {W : BitVec 64 → Prop} {Fd : HeapBlock → Prop} {r r' : RtState} {d d' : MachineData}
  {H H' : BitVec 64 → Prop} {L bs : List HeapBlock}

/-- **The walk's runtime after a step at the real runtime.** The step may free only blocks of the shared memory (`hF`); the shared state holds after it with the
memory `H'`, which comes from `H` and from what the step may take (`hH`); the blocks `bs` are live, off the shared memory, and new or freed by the step (`hbs`);
each other block that is live is an old one off the shared memory, or one of the shared memory (`hL`). -/
theorem rtNow_back (hf : f.rt = plainRt rt Sh) (hrt : f.RtNow (plainView r H) L d) (hk : f.Keeps d) (hla : LiveApart r d.dmem)
    (hm : RtMove W Fd r d r' d') (hF : ∀ b, Fd b → b ∈ r.live ∧ Meets H b) (hr' : RtAt rt r' d'.dmem) (hs' : Sh.At r' d'.dmem H')
    (hH : ∀ q, H' q → H q ∨ Source r d Fd q) (hL : ∀ b ∈ r'.live, (b ∈ r.live ∧ ¬ Meets H b) ∨ b ∈ bs ∨ Meets H' b)
    (hbs : ∀ b ∈ bs, b ∈ r'.live ∧ ¬ Meets H' b ∧ (b ∉ r.live ∨ Meets H b)) (hsc : ∀ q, f.Heapish q → ¬ scratchRet f.m0 (f.S + f.F) q) :
    f.RtNow (plainView r' H') (L ++ bs) d' := by
  have hFl : ∀ b, Fd b → b ∈ r.live := fun b hb ↦ (hF b hb).1
  -- what the step may take was heap at the entry
  have src : ∀ {q}, Source r d Fd q → f.Heapish q := fun {q} hq ↦ by
    rcases hq with hq | hq | ⟨b, hb, hin⟩
    · exact hrt.own q (.inl hq)
    · exact hk.heapish hq
    · exact hrt.own q (.inr (.inl (.inr ⟨b, hFl b hb, (hF b hb).2, hin⟩)))
  -- an old block off the shared memory is still one
  have old : ∀ {b}, b ∈ r.live → ¬ Meets H b → b ∈ r'.live ∧ ¬ Meets H' b := fun {b} hb hn ↦ by
    have hnf : ¬ Fd b := fun hx ↦ hn (hF b hx).2
    exact ⟨hm.live b hb hnf, fun ⟨q, hq, hin⟩ ↦ (hH q hq).elim (fun hx ↦ hn ⟨q, hx, hin⟩) (source_not_live hla hb hFl hnf hin)⟩
  have held : ∀ {b}, b ∈ r.live → Meets H b → ∀ q, InRange b.1 b.2 q → f.Heapish q := fun hb hx q hin ↦ hrt.own q (.inr (.inl (.inr ⟨_, hb, hx, hin⟩)))
  have hx' : Fixed (fun _ ↦ False) (fun _ ↦ True) r' d'.dmem := fixed_plain
  have hla' : LiveApart (plainView r' H') d'.dmem := liveApart_view hr'.2.1 hx'
  have heap : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → f.Heapish q := fun b hb q hin ↦ by
    obtain ⟨h1, -, h3⟩ := hbs b hb
    by_cases hl : b ∈ r.live
    · exact held hl (h3.resolve_left (fun h ↦ h hl)) q hin
    · exact src (hm.new b h1 hl q hin)
  have mem : ∀ {b}, b ∈ (plainView r' H').live → Mapped d'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ ∀ i < b.2, ¬ (plainView r' H').own (b.1 + BitVec.ofNat 64 i) := fun hb ↦
    ⟨(hla'.2.2 _ hb).1, (hla'.2.2 _ hb).2.1, hla'.1 _ hb⟩
  have live : ∀ b, b ∈ (plainView r' H').live ↔ b ∈ L ++ bs ∨ b ∈ f.σ.live := fun b ↦ by
    constructor
    · intro hb
      obtain ⟨hb, hn⟩ := mem_view.1 hb
      rcases hL b hb with ⟨h1, h2⟩ | h1 | h1
      · exact ((hrt.live b).1 (mem_view.2 ⟨h1, h2⟩)).imp_left (List.mem_append_left _)
      · exact .inl (List.mem_append_right _ h1)
      · exact absurd h1 hn
    · intro hb
      have key : b ∈ L ∨ b ∈ f.σ.live → b ∈ (plainView r' H').live := fun hb ↦ by
        obtain ⟨h1, h2⟩ := mem_view.1 ((hrt.live b).2 hb)
        exact mem_view.2 (old h1 h2)
      rcases hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact key (.inl hb)
        · exact mem_view.2 ⟨(hbs b hb).1, (hbs b hb).2.1⟩
      · exact key (.inr hb)
  exact
    { at' := by
        rw [hf]
        exact ⟨⟨r', H', d'.dmem, rfl, hr'.1, hr'.2.1, ⟨hs', hx'⟩, fun _ _ ↦ rfl⟩, hla', gotSlots_view hs' hr'.2.1 hx' hr'.2.2⟩
      own := fun q hq ↦ by
        rcases hq with hq | (hq | ⟨b, hb, hmt, hin⟩) | hq
        · exact src (hm.own q hq)
        · exact (hH q hq).elim (fun hx ↦ hrt.own q (.inr (.inl (.inl hx)))) src
        · by_cases hl : b ∈ r.live
          · by_cases hx : Meets H b
            · exact held hl hx q hin
            · exact absurd hmt (old hl hx).2
          · exact src (hm.new b hb hl q hin)
        · exact hq.elim
      live := live
      handed := fun b hb ↦ by
        obtain ⟨h1, h2, h3⟩ := mem ((live b).2 (.inl hb))
        refine ⟨h1, h2, fun i hi ↦ ?_⟩
        have hh : f.Heapish (b.1 + BitVec.ofNat 64 i) := by
          rcases List.mem_append.1 hb with hb | hb
          · exact hrt.heapish hb i hi
          · exact heap b hb _ (inRange_add hi)
        exact ⟨hh.imp_right .inl, h3 i hi, hsc _ hh⟩
      hole := hrt.hole.trans hm.hole
      threads := hrt.threads }

end

end

#guard_axioms rtNow_back

end ProverX64V3Clmul.Execute.ExecOnce
