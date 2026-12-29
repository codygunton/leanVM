module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
import ProverAsm.Heavy

/-!
# A segment's result where memory agrees (x86-64)

`SegRan.keep`: segment `c` ran (`SegRan`) in `d'` where `d'` agrees with `d` on what its facts read (`SegFoot`). `OutLen.keep` is the length alone.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable segMachine segOut)

public section

/-- **An output and its heap** where memory agrees on the output's `584` bytes, its blocks `bl`,
the kit's reads and read-only data (`WalkKit.out_frame`, `WalkKit.heap_move` in place). -/
theorem WalkKit.outHeap_agree {T : Type} (K : WalkKit T) {d d' : DataMem} {o : BitVec 64} {x : OutHdrs}
    {g : ProverAsm.Model.Segments.SegOut} {bl : List Region} (hO : OutAt d o x g)
    (hH : K.Heap d o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 bl)
    (hag : ∀ p, InRange o outBytes p ∨ InRegions bl p ∨ K.reads p ∨ InRegions K.ro p →
      d'.get? p = d.get? p) :
    OutAt d' o x g ∧ K.Heap d' o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 bl := by
  refine ⟨K.out_frame d d' o x g bl hH hO (fun p h ↦ hag p (by
      rcases h with h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]))
    fun p h ↦ hag p (.inr (.inr (.inr h))), ?_⟩
  refine K.heap_move d d' o (o + 288#64) (o + 560#64) o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2
    bl hH (fun i hi ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off0 ?_)))
    (fun i hi ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off ?_)))
    (fun i hi ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off ?_)))
    (fun p h ↦ hag p (.inr (.inl h))) fun p h ↦ hag p (.inr (.inr (.inr h)))
  · unfold outBytes; unfold runBytes at hi; omega
  · unfold outBytes; unfold segBytes at hi; omega
  · unfold outBytes; omega

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **What segment `c`'s facts read** (`SegRan`): output `c`'s bytes at `slot base c`, its blocks
`bl`, the kit's reads and read-only data, the `32` bytes of each cell the segment owns. -/
@[expose] def SegFoot (K : WalkKit T) (p : Prediction Arg) (bs : List Nat) (c : Nat) (base : BitVec 64)
    (pg : Nat → BitVec 64) (bl : List Region) (q : BitVec 64) : Prop :=
  InRange (slot base c) outBytes q ∨ InRegions bl q ∨ K.reads q ∨ InRegions K.ro q ∨
    ∃ k, p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k ∧ InRange (cellAddr pg k) 32 q

/-- **Segment `c`'s result where memory agrees on what it reads** (`SegFoot`). -/
theorem SegRan.keep {K : WalkKit T} {plan : Plan} {s : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {base : BitVec 64} {pg : Nat → BitVec 64} {bl : List Region}
    {d d' : DataMem} (h : SegRan K plan s p bs c base pg bl d)
    (hag : ∀ q, SegFoot K p bs c base pg bl q → d'.get? q = d.get? q) :
    SegRan K plan s p bs c base pg bl d' := by
  obtain ⟨r, hw, hslot, hcell, hheap, hnone, hpos, hown, hrows⟩ := h
  have hout : ∀ q, InRange (slot base c) outBytes q ∨ InRegions bl q ∨ K.reads q ∨
      InRegions K.ro q → d'.get? q = d.get? q := fun q hq ↦ hag q (by
    rcases hq with hq | hq | hq | hq
    exacts [.inl hq, .inr (.inl hq), .inr (.inr (.inl hq)), .inr (.inr (.inr (.inl hq)))])
  have hw8 : ∀ {v : Nat}, WordAt d (slot base c) 8 v → WordAt d' (slot base c) 8 v := fun hv ↦
    hv.of_agree fun i hi ↦ hout _ (.inl (ProverX64V3Clmul.Hints.inRange_off0 (by
      unfold outBytes; omega)))
  have hcellK : ∀ {k : Nat} {y : ProverAsm.Model.Execute.Cell},
      p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → CellAt d (cellAddr pg k) y →
      CellAt d' (cellAddr pg k) y := by
    intro k y hk hy
    exact SegWalk.CellAt.agree hy fun i hi ↦
      hag _ (.inr (.inr (.inr (.inr ⟨k, hk, ProverX64V3Clmul.Hints.inRange_off0 hi⟩))))
  refine ⟨r, hw, ?_, fun x g hxg k hk ↦ hcellK hk (hcell x g hxg k hk), fun g hg ↦ ?_, hnone, hpos,
    fun k hk ↦ (hown k hk).imp fun _ hy ↦ hcellK hk hy, fun g hg ↦ (hrows g hg).keep fun q hq ↦
      hout q (hq.imp_right .inl)⟩
  · cases hopt : (segOut (segMachine plan) r).map (·.2) with
    | none =>
      rw [hopt] at hslot
      exact hw8 hslot
    | some g =>
      rw [hopt] at hslot
      obtain ⟨x, hO⟩ := hslot
      exact ⟨x, (K.outHeap_agree hO (hheap g hopt).1 hout).1⟩
  · obtain ⟨hH, v, hv, hlt⟩ := hheap g hg
    have hs := hslot
    rw [hg] at hs
    obtain ⟨x, hO⟩ := hs
    exact ⟨(K.outHeap_agree hO hH hout).2, v, hw8 hv, hlt⟩

/-- **Output `c`'s length where memory agrees on the output's bytes.** -/
theorem OutLen.keep {base : BitVec 64} {c k : Nat} {d d' : DataMem} (h : OutLen base c k d)
    (hag : ∀ q, InRange (slot base c) outBytes q → d'.get? q = d.get? q) : OutLen base c k d' := by
  intro hne
  have hb : ∀ i < outBytes, d'.get? (slot base c + BitVec.ofNat 64 i) = d.get? (slot base c + BitVec.ofNat 64 i) :=
    fun i hi ↦ hag _ (ProverX64V3Clmul.Hints.inRange_off0 hi)
  refine (h fun hw ↦ hne (hw.of_agree fun i hi ↦ hb i (by unfold outBytes; omega))).of_agree fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hb _ (by unfold outBytes; omega)

/-- **Segment `c`'s result for another kit with the same heap** (`SegRan` reads its kit only through `Heap`). -/
theorem SegRan.of_heap {K K' : WalkKit T} {plan : Plan} {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {base : BitVec 64} {pg : Nat → BitVec 64}
    {bl : List Region} {d : DataMem} (h : SegRan K plan s p bs c base pg bl d) (hH : K.Heap = K'.Heap) : SegRan K' plan s p bs c base pg bl d := by
  obtain ⟨r, hw, hslot, hcell, hheap, hrest⟩ := h
  exact ⟨r, hw, hslot, hcell, fun g hg ↦ by rw [← hH]; exact hheap g hg, hrest⟩

end

#guard_axioms SegRan.keep

end ProverX64V3Clmul.Execute.SegRun
