module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# A region off the segment's machine across a step (x86-64)

`KECCAK`'s pieces keep `keccak_steps` (its 24 bytes and its block) across the steps they take on
the segment's machine. A region `b` off the machine (`OffSeg`: data memory, none of the runtime's
bytes, none of the step's own writes, apart from the machine's regions and `TABLE`'s) is kept by a
`SegStep` (`SegStep.offSeg_kept`); a live block off the machine and off its old blocks stays live
(`SegStep.offSeg_live`) and lies apart from every block the step hands out
(`SegStep.offSeg_apart_new`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The region `b` off the segment's machine** `s` (tables `h`, `TABLE` `tb`) at `d`: not
wrapping, not empty; each byte data memory, none of the runtime's, none of `W`; apart from the
machine's regions and `TABLE`'s. -/
structure OffSeg [Kraken.Labels] (σ : RtState) (d : DataMem) (sa : BitVec 64) (h : SegHdrs)
    (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr)
    (tb : Option GPowHdr) (W : BitVec 64 → Prop) (b : Region) : Prop where
  nw : NoWrap b.1 b.2
  pos : 0 < b.2
  byte : ∀ p, InRange b.1 b.2 p → (d.get? p).isSome ∧ ¬ σ.own p ∧ ¬ W p
  seg : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart b.1 b.2 r.1 r.2
  table : OffTable tb [b]

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}
  {b : Region}

/-- The blocks of a built `TABLE` do not wrap. -/
theorem table_blocks_nw (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb) :
    ∀ x, tb = some x → ∀ q ∈ x.blocks babyTable, NoWrap q.1 q.2 := fun x hx q hq ↦ by
  have ht := H.table
  rw [hx] at ht
  exact ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq)

/-- **A region off the machine is kept** by a step. -/
theorem SegStep.offSeg_kept
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb)
    (hb : OffSeg σ m.dmem sa h s pg pgt ga n gh tb W b) :
    ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
  obtain ⟨hmap, hno, hW⟩ := hb.byte p hp
  have hT := hb.table b List.mem_cons_self
  exact hs.byte_kept H hmap hno
    (fun r hr hpr ↦ not_inRange_of_apart' hb.nw (H.disj.1 r hr) (hb.seg r hr) hp hpr)
    (not_inRange_of_apart' hb.nw H.table.2.1 hT.1 hp)
    (fun x hx ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' hb.nw (table_blocks_nw H x hx q hq)
      (hT.2 x hx q hq) hp hpq)
    hW

/-- A block off the machine is none of its blocks. -/
theorem OffSeg.not_old (hb : OffSeg σ m.dmem sa h s pg pgt ga n gh tb W b) : b ∉ h.blocks :=
  fun hbh ↦ by
    have := apart_self_pos (hb.seg b (mem_segRegions hbh))
    have := hb.pos
    omega

/-- **A live block off the machine stays live** across a step, data memory. -/
theorem SegStep.offSeg_live
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (hb : OffSeg σ m.dmem sa h s pg pgt ga n gh tb W b) (hl : b ∈ σ.live)
    (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb) : BlocksLive σ' m'.dmem [b] := fun x hx ↦ by
  rw [List.mem_singleton] at hx
  subst hx
  refine ⟨(hs.live x).2 (.inl ⟨hl, hb.not_old⟩), fun i hi ↦ ?_, hb.nw⟩
  have hp : InRange x.1 x.2 (x.1 + BitVec.ofNat 64 i) := inRange_off0 hi
  rw [hs.offSeg_kept H hb _ hp]
  exact (hb.byte _ hp).1

/-- **A region off the machine lies apart from every block the step hands out**: the machine's new
blocks and `TABLE`'s. -/
theorem SegStep.offSeg_apart_new
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb)
    (hb : OffSeg σ m.dmem sa h s pg pgt ga n gh tb W b) :
    ∀ r ∈ h'.blocks ++ tableNew tb tb', Apart b.1 b.2 r.1 r.2 := by
  have hnwB : ∀ q ∈ h.blocks, NoWrap q.1 q.2 := fun q hq ↦ H.disj.1 q (mem_segRegions hq)
  have solid : Solid σ m.dmem h.blocks b :=
    ⟨hb.nw, hb.pos, fun p hp ↦ ⟨(hb.byte p hp).2.1, (hb.byte p hp).1⟩,
      fun q hq ↦ hb.seg q (mem_segRegions hq)⟩
  have fresh : ∀ {q : Region},
      Handed S σ σ' (InRegions h.blocks) m m' q.1 q.2 → FreshIn σ m.dmem h.blocks q :=
    fun hd p hp ↦ by
      rcases (handed_byte hd hp).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr h1)
  intro r hr
  rcases List.mem_append.1 hr with hq | hq
  · rcases hs.handed r hq with h0 | hd
    · exact hb.seg r (mem_segRegions h0)
    · exact solid.apart_fresh hnwB hd.2.1 (hs.held.pos r hq) (fresh hd)
  · cases htb0 : tb with
    | some x0 =>
      rw [htb0] at hq
      cases tb' <;> simp [tableNew] at hq
    | none =>
      cases htb' : tb' with
      | none => rw [htb0, htb'] at hq; simp [tableNew] at hq
      | some x =>
        have hd := hs.tableHanded r (by rw [htb0, htb']; rw [htb0, htb'] at hq; exact hq)
        have hTB := hs.held.table
        rw [htb'] at hTB
        rw [htb0, htb'] at hq
        exact solid.apart_fresh hnwB hd.2.1 (tableBlocks_pos hTB.2.2.2.2.2.1 r hq) (fresh hd)

end

end ProverX64V3Clmul.Execute.SegWalk
