module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `walk::<Segment>`'s row (x86-64): `grow_one` keeps the segment's other blocks

`growVec_seg`'s `SegCallPost` keeps only what `SegHeld` reads: the segment's blocks may change.
The drain reads the pending counts' bytes after the pending counts' length is set `0`, across
`grow_one<Fixup>`, so it needs more: `grow_one` on the `Vec` `v` writes only `v`'s `RawVecInner`
and old block (and the runtime's memory, its stack, unmapped bytes), so every other block of the
segment holds its bytes (`SegOn.growOne_keep`, `growVec_segK`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m m' : MachineData}

/-- **`grow_one` on the `Vec` `v` keeps the segment's other blocks**: from `grow_one`'s post, the
blocks of the tables before and after `v`'s hold their bytes. -/
theorem SegOn.growOne_keep (v : SegVec) {align : Nat} (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    (hrdi : reg m .rdi = sa + BitVec.ofNat 64 v.off)
    (hP : GrowOnePostFor v.size align rt S σ (v.hdr h.x) m m') :
    ∀ b ∈ v.before h ++ v.after h, AgreeAt m.dmem m'.dmem b.1 b.2 := by
  obtain ⟨σ', y, hrt, -⟩ := hP
  have H := O.held
  have hdisj := H.disj
  have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
  have hvo := v.off_le
  have hb := SegVec.blocks_split v h
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have hrest := H.rest_apart hb
  have oNW : ∀ q ∈ (v.hdr h.x).block v.size, NoWrap q.1 q.2 := fun q hq ↦ hdisj.1 q
    (by rw [hR]; exact List.mem_append_left _ (List.mem_append_right _ hq))
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  intro b hbm
  have hbB : b ∈ h.blocks := by rw [hb]; simp only [List.mem_append] at hbm ⊢; tauto
  have hrR : b ∈ segRegions sa ga pgt n pg h gh s.mem.g := mem_segRegions hbB
  refine AgreeAt.of_inRange fun p hp ↦ O.foot_same hrt (.inl ⟨b, hrR, hp⟩) fun hG ↦ hG.elim
    (fun hG ↦ ?_) (not_inRegions_of_apart (hdisj.1 b hrR) oNW
      (hrest b (by simp only [List.mem_append] at hbm ⊢; tauto)) hp)
  rw [hrdi] at hG
  exact not_inRange_of_apart' hnwS (hdisj.1 b hrR) (hapS b (by simp [hbB]))
    (inRange_of_off hnwS (o := v.off) (k := 16) (by unfold segBytes; omega) hG) hp

end

public section

/-- **`grow_one` on a `Vec` of the segment, the other blocks kept**: `growVec_seg` with, in the
returned post, the bytes of the segment's blocks before and after `v`'s as at the call. -/
theorem growVec_segK [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {sym : Label} (v : SegVec) {align : Nat}
    (hgrow : GrowOneE E sym v.size align rt S) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! sym)
      (fun m ↦ (SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧
        reg m .rdi = sa + BitVec.ofNat 64 v.off) ∧ GrowIn E σ S v.size (v.hdr h.x) m)
      (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
        (fun h' m2 ↦ GrownVec v h s.seg h' ∧
          ∀ b ∈ v.before h ++ v.after h, AgreeAt m.dmem m2.dmem b.1 b.2) m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨⟨O, hrdi⟩, hin⟩
  refine (hgrow σ (v.hdr h.x) m ⟨O.growOnePre v (.of O.align O.df) hrdi, hin⟩).monoR fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hpost⟩ | hstop
  · obtain ⟨hdf, hhk, σ', h', tb', a1, a2, a3, a4, a5, a6, a7, a8, a9, hret⟩ :=
      O.growOne_post v hrdi hpost
    exact .inl ⟨hpc, hrsp, hdf, hhk, σ', h', tb', a1, a2, a3, a4, a5, a6, a7, a8, a9, hret,
      O.growOne_keep v hrdi hpost⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.SegWalk
