module

public import ProverAsm.Contract.Prove.BuildArgsAt
public import ProverAsm.Contract.Prove.PublishEntry
import ProverAsm.Heavy

/-!
# `prove_execution` past `layout_of`'s stretch, with the shared memory

From `prove_execution`'s entry (`ExecEntry`) and the state at 69:

- `ExecEntry.state118`, `image118`, `live118`: the shared memory, the image and the live blocks after `layout_of`'s stretch (directive 118);
- `ExecEntry.facts118`: the caller's bytes there.

The stretch's postcondition is `LayoutOfFragOk` at the runtime itself. No set is held for it: the shared memory is in no byte that it may write.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt)
open ProverAsm.Model.End (HeapBlock fieldOf EntryTypes)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run scratch_ret frame_in)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-- No byte is held. -/
def noHold : HoldSet := ⟨fun _ ↦ False, [], ∅, fun _ ↦ 0, fun _ ↦ 0⟩

end

public section

section
variable [Host] {Block : Type} {rt : Runtime} {V : ExecVocab} {tb : BitVec 64} {off S S' : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ σ1 : RtState} {H : BitVec 64 → Prop} {mx d m1 : MachineData}

/-- **After `layout_of`'s stretch**: a byte of the caller's is as at the entry and not the runtime's. A new live block was the runtime's or not data memory. -/
theorem ExecEntry.carry118 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d)
    (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) :
    (∀ q, (mx.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet mx (S + hF.P + 8) q → m1.dmem.get? q = mx.dmem.get? q ∧ ¬ σ1.own q) ∧
      (∀ b ∈ σ1.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (mx.dmem.get? q).isNone) ∧ HoleUnmapped m1.dmem := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) E.pre
  have hrt := E.pre.1.1
  obtain ⟨bs, ⟨-, -, -, -, -, hsame⟩, hng, -, -, -, -, -, hfresh, hleft, -⟩ := id hok
  have hsd : ∀ q, scratch d (S + 8) q ∨ Fragment.InFrag d 2888 q → scratchRet mx (S + hF.P + 8) q :=
    fun q hq ↦ hA.stack hh rfl (Nat.le_refl _) hq
  have hfrW : ∀ q, InRegions (proveLayoutOfLoc.frame d) q → Fragment.InFrag d 2888 q := by
    rintro q ⟨r, hr, hx⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    simp only [proveLayoutOfLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact inFrag_slot (o := 0) (n := 144) (by decide) hi
    · exact inFrag_slot (o := 152) (n := 40) (by decide) hi
    · exact inFrag_slot (o := 200) (n := 2688) (by decide) hi
  have back : ∀ q, (d.dmem.get? q).isNone → (mx.dmem.get? q).isNone := fun q hq ↦ by
    by_cases hm : (mx.dmem.get? q).isSome
    · exact absurd hq (ProverAsm.Runtime.not_none_of_some (hA.kept q hm))
    · simpa using hm
  refine ⟨fun q hm ho hs ↦ ?_, fun b hb ↦ ?_, fun q hq ↦ hleft.hole q hq ?_⟩
  · have e1 := E.same69 hA hs
    have hd : (d.dmem.get? q).isSome := by rw [e1]; exact hm
    refine ⟨(hsame q ?_).trans e1, fun hx ↦ (hng q hx).elim ho (ProverAsm.Runtime.not_none_of_some hd)⟩
    rintro (hx | hx | hx | hx)
    · exact ho hx
    · exact hs (hsd q (.inl hx))
    · exact ProverAsm.Runtime.not_none_of_some hd hx
    · exact hs (hsd q (.inr (hfrW q hx)))
  · refine (hleft.live b hb).imp_right fun hb' q hq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rcases ((hfresh b hb').1.2.2 i hi).1 with h | h | h
    · exact .inl h
    · exact .inr (back _ h)
    · exact h.elim
  · have hn := E.image.hole q hq
    rw [hA.same q fun hx ↦ ?_]
    · exact hn
    · have hs : scratchRet mx (S + hF.P + 8) q := scratch_ret (frame_in hh.run hx)
      obtain ⟨j, hj, rfl⟩ := range_offset hs
      exact ProverAsm.Runtime.not_none_of_some (hrt.1.2.2 j hj) hn

/-- The runtime at 118. -/
theorem okAt_rt (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) : RtAt rt σ1 m1.dmem ∧ SameThreads σ σ1 ∧ KeepsLive σ σ1 := by
  obtain ⟨-, ⟨-, h1, h2, -⟩, -, h3, -⟩ := hok
  exact ⟨h1, h3, h2⟩

/-- **The shared memory's state at 118.** -/
theorem ExecEntry.state118 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d)
    (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) : V.Sh.At σ1 m1.dmem H := by
  obtain ⟨h1, h2, -⟩ := E.carry118 hA hok
  obtain ⟨g1, g2, g3⟩ := okAt_rt hok
  have ho := V.Sh.off E.shared.1
  refine V.Sh.step E.shared.1 g2 g1.2.1 (fun p hp ↦ (h1 p (ho p hp).1 (ho p hp).2.1 (E.shared.2 p (.inl hp)).1).1)
    (fun p hp ↦ (h1 p (ho p hp).1 (ho p hp).2.1 (E.shared.2 p (.inl hp)).1).2) (fun b hb _ ↦ g3 b hb) fun b hb ↦ (h2 b hb).imp_right fun hn ⟨q, hq, hx⟩ ↦ ?_
  exact (hn q hx).elim (ho q hq).2.1 (ProverAsm.Runtime.not_none_of_some (ho q hq).1)

/-- **The live blocks at 118**: off the call's stack and off the image. One that is not of the shared memory at the entry has no byte of it. -/
theorem ExecEntry.live118 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d)
    (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) {b : HeapBlock} (hb : b ∈ σ1.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ scratchRet mx (S + hF.P + 8) q ∧ ¬ InRegions (imageRegions proveImage tb) q ∧ ((b ∈ σ.live → ¬ Meets H b) → ¬ H q) := by
  have hrt := E.pre.1.1
  rcases (E.carry118 hA hok).2.1 b hb with h | h
  · exact ⟨E.stack b h q hq, fun ⟨r, hr, hx⟩ ↦ (E.image.byte hr hx).2.2.2.2 b h hq, fun hm hH ↦ hm h ⟨q, hH, hq⟩⟩
  · have hn : (mx.dmem.get? q).isSome → ¬ σ.own q → False := fun h1 h2 ↦ (h q hq).elim h2 (ProverAsm.Runtime.not_none_of_some h1)
    refine ⟨fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ hn (E.image.byte hr hx).1 (E.image.byte hr hx).2.1, fun _ hH ↦
      hn (V.Sh.off E.shared.1 q hH).1 (V.Sh.off E.shared.1 q hH).2.1⟩
    obtain ⟨j, hj, rfl⟩ := range_offset hx
    exact hn (hrt.1.2.2 j hj) (hrt.2.2.2.1 _ hx)

/-- **The caller's bytes at 118.** -/
theorem ExecEntry.facts118 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d)
    (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) : ∃ bs, CallerFacts rt noHold (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs :=
  callerFacts_of_ok hA hok (headRepr_run Block) E.pre E.layoutPre E.caller (fun _ _ _ _ ↦ id) (fun _ _ _ _ ↦ id) fun _ _ _ _ _ ↦ id

/-- The stack of the build's fragment is the call's. -/
theorem ExecEntry.stack118 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d) (hr : rspOf m1 = rspOf d) {q : BitVec 64}
    (hq : InRange (rspOf m1 - BitVec.ofNat 64 (S + 8)) (S + 8 + 2888) q) : scratchRet mx (S + hF.P + 8) q := by
  obtain ⟨h0, h1, -⟩ := E.pre.1.1.1
  have hP : hF.P = 2936 := rfl
  have e1 : (rspOf m1).toNat = (rspOf mx).toNat - 2936 := by
    rw [hr, hA.rsp, hP]
    exact Fragment.sub_toNat (by omega)
  exact callStack_below h0 h1 e1 (by omega) (by decide) hq

/-- **The image at 118.** -/
theorem ExecEntry.image118 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d)
    (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) : ImageHere proveImage (S + 8) σ1 tb off m1 := by
  obtain ⟨h1, -, h3⟩ := E.carry118 hA hok
  have hr : rspOf m1 = rspOf d := by obtain ⟨-, ⟨h, -⟩, -⟩ := hok; exact h
  have hc : ∀ r ∈ imageRegions proveImage tb, ∀ q, InRange r.1 r.2 q → m1.dmem.get? q = mx.dmem.get? q ∧ ¬ σ1.own q := fun r hr q hq ↦ by
    obtain ⟨b1, b2, -, b3, -⟩ := E.image.byte hr hq
    exact h1 q b1 b2 b3
  have hfs : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → m1.dmem.get? q = mx.dmem.get? q := fun r hr q hq ↦ (hc r (fixed_region hr) q hq).1
  exact {
    sub := E.image.sub
    link := E.image.link
    file := E.image.file.of_same hfs
    loader := E.image.loader.of_same hfs
    image := fun r hr ↦ ⟨fun i hi ↦ by
      rw [(hc r hr _ (inRange_offset hi)).1]
      exact (E.image.image r hr).1 i hi, fun q hq ↦ ⟨(hc r hr q hq).2, fun b hb hx ↦ (E.live118 hA hok hb hx).2.1 ⟨r, hr, hq⟩⟩⟩
    hole := h3
    stk := fun q hq ↦ E.image.stk q (E.stack118 hA hr (by
      unfold scratchRet at hq
      exact Nat.lt_of_lt_of_le hq (by omega))) }

end

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {d : DataMem}

/-- **Blocks of a run, live, each listed once**, are data memory and pairwise apart. -/
theorem blocks_packet {bs : List HeapBlock} (hr : RtAt rt σ d) (hl : ∀ b ∈ bs, b ∈ σ.live) (hn : bs.Nodup) :
    ProverAsm.Statement.TranscriptTier.BlocksLive σ d bs ∧ ProverAsm.Statement.TranscriptTier.Disjoint bs :=
  ⟨fun b hb ↦ ⟨hl b hb, (hr.2.1.2.2 b (hl b hb)).1, (hr.2.1.2.2 b (hl b hb)).2.1⟩, fun b hb ↦ (hr.2.1.2.2 b (hl b hb)).2.1, live_pairwise hr.2.1 hl hn⟩

end

end

#guard_axioms ExecEntry.state118
#guard_axioms ExecEntry.image118
#guard_axioms ExecEntry.facts118

end ProverAsm.Contract.Prove.EntryImage
