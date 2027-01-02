module

public import ProverAsm.Contract.Prove.LateBuild
public import ProverAsm.Contract.Prove.CommitMessage
import ProverAsm.Heavy

/-!
# What the build's end has of the layout, and the sizes at 2656

- `placements_of_build`: the vector of the layout's placements at 2656, off all that the build freed.
- `CommitSizes.window`: the words of the commitment's window fit in one allocation.
- `At118At.quiet`: a byte that is in no heap block, off the stack and the frame, and not held, is as it was over the
build.
- `lines_off`, `lateStat_flat`: bytes that are off the heap, or that the warm call holds.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Commit.X64.Ood.Entry (lateStat lendOff_build piBytes_len itR)
open ProverAsm.Commit.X64.Keep (OffHeap dispatchStatics threadStatics)
open ProverAsm.Contract.Transcript (ivAddr)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

@[expose] public section

theorem num_add {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]

/-- **The window's words fit in an allocation**: at most `2^28` rows of at most 64 words. -/
theorem CommitSizes.window [Kraken.Labels] {msg : List K} {m : MachineData} (h : CommitSizes msg m)
    (h4 : frameWord m 136 ≤ 4) : 8 * ProverAsm.Commit.X64.Keep.winWords m 0 < 2 ^ 63 := by
  have h1 : ProverAsm.Commit.X64.Keep.codeLogOf m ≤ 28 := by
    show frameWord m 1992 - 6 + frameWord m 136 ≤ 28
    have := h.logLe
    omega
  have h2 : ProverAsm.Commit.X64.Keep.rwOf m ≤ 64 := Nat.min_le_right _ _
  have h3 : 2 ^ (ProverAsm.Commit.X64.Keep.codeLogOf m - 0) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) h1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul h3 h2)) (by decide)

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {H : HoldSet} {S T : Nat} {σe σ σ1 σ2 : RtState}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {me mx d m1 m2 : MachineData} {o n unit : Nat}
  {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}
  {q : BitVec 64}

/-- A line of a scratch is in no byte that is off the heap. -/
theorem lines_off (hP : PoolReady σ1 T pool wp cell sc m1.dmem) (hq : ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 q) {i : Nat}
    (hi : i < T) : ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := fun hx ↦ by
  by_cases h0 : 0 < (sc.lines i).2
  · exact hq _ ((hP.1.2.2.2.1 i hi).2.1 h0) hx
  · have : (lineBlock (sc.lines i)).2 = 0 := by
      show lineBytes * (sc.lines i).2 = 0
      rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
    unfold InRange at hx
    omega

/-- **A quiet byte over the build**: data memory at 118 in no heap block, off the stack, not held and not in the
frame's regions. It is as it was, none of the runtime's and in no live block. -/
theorem At118At.quiet (h : At118At none rt H me S σ T pool wp cell tb sc mx d σ1 m1)
    (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEndAt rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) (hm : (m1.dmem.get? q).isSome)
    (ho : OffHeap σ1 q) (hs : ¬ scratch m1 S q) (hF : ¬ H.F q) (hfr : ¬ InRegions (proveBuildLoc.frame m1) q) :
    m2.dmem.get? q = m1.dmem.get? q ∧ OffHeap σ2 q := by
  obtain ⟨_, -, -, -, -, -, hD, hk, -, -, hsame, -⟩ := hE
  have hP := h.warm.ready
  have htls : ∀ i < T, ¬ TlsByte sc i q := fun i hi hx ↦ hF (h.flat _ (.inr (.inr (.inr ⟨i, hi, hx⟩))))
  have hstat : ∀ l ∈ warmStatics, ¬ InRange (addrOf l.1) l.2 q := fun l hl hx ↦
    hF (h.flat _ (.inr (.inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hx⟩)))
  have htk : ¬ InRegions a.taken q := fun ⟨b, hb, hx⟩ ↦
    ho.2 b (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)) hx
  have hC : Calm σ1 m1 T sc a.taken q := by
    refine ⟨⟨hm, ho.1⟩, fun ⟨r, hr, hx⟩ ↦ ?_, htk⟩
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact htls i hi (.inl hx)
    · obtain rfl := List.mem_singleton.mp hr
      exact lines_off hP ho.2 hi hx
  obtain ⟨⟨-, a2⟩, -, a4⟩ := hC.after hD hk
  refine ⟨hsame q ?_, a2, fun b hb hx ↦ ho.2 b (a4 b hb hx) hx⟩
  have hnone : ¬ (m1.dmem.get? q).isNone := ProverAsm.Runtime.not_none_of_some hm
  rintro ((hx | hx | hx | (hx | ⟨-, hx⟩) | (⟨i, hi, hx⟩ | hx | hx)) | hx | hx | hx)
  · exact hs hx
  · exact ho.1 hx
  · exact hnone hx
  · exact hF (h.poolIn q (.inl hx))
  · rcases hx with (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact hF (h.poolIn q (.inr ⟨i, h0, hi, hx⟩))
    · exact htls i hi (.inr (.inr ⟨h0, hx⟩))
    · exact hstat l (List.mem_append_right _ hl) hx
    · exact htls i hi (.inr (.inl hx))
  · rcases hx with hx | hx
    · exact htls i hi (.inl hx)
    · exact lines_off hP ho.2 hi hx
  · exact ho.1 hx
  · exact hnone hx
  · exact hF (h.flat _ (.inr (.inr (.inl hx))))
  · exact hfr hx
  · exact htk hx

/-- The static data that `LendOff` speaks of is held. -/
theorem lateStat_flat (ht : sc.tbs 0 = tb) (hq : InRegions (lateStat sc) q ∨ ThreadRo q) : WarmFlat tb T sc q := by
  have hstat : ∀ {l : Label × Nat} {r : BitVec 64 × Nat}, l ∈ warmStatics → r.1 = addrOf l.1 → r.2 ≤ l.2 →
      InRange r.1 r.2 q → WarmFlat tb T sc q := fun {l r} hl h1 h2 hx ↦
    .inr (.inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [h1] at hx; exact Nat.lt_of_lt_of_le hx h2⟩)
  rcases hq with ⟨r, hr, hx⟩ | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine .inr (.inr (.inl ?_))
      rw [← ht]
      exact hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl ⟨_, slot_fixed claim_mem, hx⟩
      · rcases List.mem_append.mp hr with hr | hr
        swap
        · rw [List.mem_singleton.mp hr] at hx
          exact .inl ⟨_, got_fixed errno_mem, hx⟩
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · simp only [dispatchStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact hstat (l := (topologyLabel, 24)) (by simp [warmStatics]) rfl (show topoBytes ≤ 24 by decide) hx
            · exact hstat (l := (poolLabel, 16)) (by simp [warmStatics]) rfl (show poolStaticBytes ≤ 16 by decide) hx
            · exact hstat (l := (globalPanicCountLabel, 8)) (by simp [warmStatics]) rfl (Nat.le_refl _) hx
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
            exact hstat (List.mem_append_right _ hl) rfl (Nat.le_refl _) hx
        · exact .inl ⟨_, lateRo_fixed hr, hx⟩
  · exact .inl (threadRo_fixed hq)

/-- The heap block of the layout's placements at 118: the `Vec` at `72` of the layout. -/
def layoutVec (m1 : MachineData) : BitVec 64 × Nat := vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24

/-- **What is known of the build's arguments** at 118: they are those of a run of the executor, at the layout that the
code computed and that the model computes; the blocks of the run's trace are none that the warm set hides; and the
layout's placements are in a live block that is none of the run's. -/
def ArgsKnownAt (H : HoldSet) (d : MachineData) (σ1 : RtState) (m1 : MachineData) (a : BuildArgs) : Prop :=
  (∃ (prog : LeanIsaProgram) (κ : Nat) (img : MemoryImage κ) (steps : Array Step), RunRows prog img steps a ∧
    a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)) ∧
  a.layout = proveLayoutOfLoc.layoutRs d ∧
  (∀ b ∈ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∉ H.L) ∧
  layoutVec m1 ∈ σ1.live ∧ layoutVec m1 ∉ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)

/-- **What is known of the build's arguments** at 118: they are those of a run of the executor, at the layout that the
code computed and that the model computes; the blocks of the run's trace are none that the warm set hides. -/
def ArgsKnown (H : HoldSet) (d m1 : MachineData) (a : BuildArgs) : Prop :=
  (∃ (prog : LeanIsaProgram) (κ : Nat) (img : MemoryImage κ) (steps : Array Step), RunRows prog img steps a ∧
    a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)) ∧
  a.layout = proveLayoutOfLoc.layoutRs d ∧
  ∀ b ∈ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∉ H.L

omit [Kraken.Labels] in
/-- `ArgsKnownAt` says more than `ArgsKnown`: the block of the layout's placements is live and not freed. -/
theorem ArgsKnownAt.argsKnown (h : ArgsKnownAt H d σ1 m1 a) : ArgsKnown H d m1 a := ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The layout's placements at the build's end**: the build moves the layout's 208 bytes into the `Witness` and
leaves the placements' block live. -/
theorem placements_of_build (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEndAt rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) (hl : layoutVec m1 ∈ σ1.live)
    (hn : layoutVec m1 ∉ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)) :
    ∃ p len, PlacementsAt S σ2 (traceBlocks m2.dmem (frameAt m2 536)) p len m2 := by
  obtain ⟨_, -, hr, -, -, -, hD, -, -, -, -, -, -, -, -, -, -, hsame, hlay, -⟩ := id hE
  obtain ⟨-, -, -, hrt, -, -, -, -, -, hat, -, hin, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hnw, hpl, -⟩ := id hB
  obtain ⟨-, -, -, -, -, -, -, ⟨p, ⟨cp, hv0, hv1, hv2, hle, -⟩, -⟩, -⟩ := id hat
  have h80 : off (off (proveBuildLoc.layout m1) 72) 8 = off (proveBuildLoc.layout m1) 80 := by
    unfold off
    rw [BitVec.add_assoc]
    rfl
  have h88 : off (off (proveBuildLoc.layout m1) 72) 16 = off (proveBuildLoc.layout m1) 88 := by
    unfold off
    rw [BitVec.add_assoc]
    rfl
  have hb : layoutVec m1 = (p, 24 * cp) := by
    unfold layoutVec vecBlock
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hv0).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hv1).2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hb' : vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24 = (p, 24 * cp) := hb
  rw [hb] at hl hn
  rw [hb'] at hnw hpl
  have h0 : 0 < 24 * cp := (hrt.2.2.1.2.2 _ hl).2.2.2.2.1
  have off1 := fun q (hq : InRange p (24 * cp) q) ↦ hin q (hpl q hq).1
  -- a word of the layout, moved into the `Witness`
  have mv : ∀ {o v : Nat}, o + 8 ≤ 208 → UsizeAt m1.dmem (off (proveBuildLoc.layout m1) o) v →
      UsizeAt m2.dmem (frameAt m2 (1896 + o)) v := fun {o v} ho h ↦ ⟨h.1, fun i hi ↦ by
    have hi8 : i < 8 := hi
    have h1 := hlay (o + i) (by omega)
    have e1 : off (proveBuildLoc.layout m1) (o + i) = off (proveBuildLoc.layout m1) o + BitVec.ofNat 64 i := by
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e2 : off (proveBuildLoc.witness m1) (72 + (o + i)) = frameAt m2 (1896 + o) + BitVec.ofNat 64 i := by
      show rspOf m1 + BitVec.ofNat 64 1824 + BitVec.ofNat 64 (72 + (o + i)) =
        rspOf m2 + BitVec.ofNat 64 (1896 + o) + BitVec.ofNat 64 i
      rw [hr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 1824 + (72 + (o + i)) = 1896 + o + i by omega]
    rw [e1, e2] at h1
    exact h1.trans (h.2 i hi)⟩
  rw [h80] at hv1
  rw [h88] at hv2
  refine ⟨p, _, {
    block := ⟨cp, hle, hD.2.1 _ hl (fun hx ↦ ?_) fun hx ↦ hn (List.mem_append_left _ hx), fun hx ↦ ?_, hnw, ?_⟩
    ptrW := ProverAsm.Bus.X64.wordAt_of_usizeAt (mv (o := 80) (by decide) hv1)
    lenW := ProverAsm.Bus.X64.wordAt_of_usizeAt (mv (o := 88) (by decide) hv2) }⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
    refine (off1 p (inRange_self h0)).2.2.2.2.1 ⟨lineBlock (sc.lines i), List.mem_flatMap.mpr ⟨i, hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
    rw [he]
    exact inRange_self h0
  · refine hn (List.mem_append_right _ ?_)
    rw [← hsame]
    have e536 : proveBuildLoc.trace m1 = frameAt m2 536 := by
      show rspOf m1 + _ = rspOf m2 + _
      rw [hr]
    rw [e536]
    exact hx
  · rw [hr]
    refine Fragment.apart_of_disjoint h0 (Nat.succ_pos _) hnw ?_ fun q hq ↦ (off1 q hq).2.1
    have h0 := hrt.1.1
    have h1 := hrt.1.2.1
    unfold NoWrap
    rw [Fragment.sub_toNat h0]
    omega

end

end

#guard_axioms ArgsKnownAt.argsKnown
#guard_axioms At118At.quiet
#guard_axioms CommitSizes.window

end ProverAsm.Contract.Prove.EntryImage
