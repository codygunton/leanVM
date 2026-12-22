module

public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model

/-!
# The inlined `Machine::put`'s writes to the segment's machine (x86-64)

`walk::<Segment>` inlines `Segment`'s `Machine::put` (`Put/Model.lean`). Each of its writes to the
machine's memory, with the machine it holds:

- `SegHeld.ensure`: `used` (`248` of the segment) set to `max used (c + 1)`: `s.ensure c`;
- the slot's 32 bytes rewritten: `SegHeld.setOwn` (an own cell in its page,
  `Callee/ReadK/Writes.lean`) and `SegHeld.setOver` (an overlay bucket), SegCache's;
- the abandoned flag: `SegHeld.abandon` (`HeldAgree.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **`ensure(c)`** (`used = max(used, c + 1)`, `movq %rcx, 248(sa)`): memory changed only in
`used`'s 8 bytes, which hold the new `used`. -/
theorem SegHeld.ensure (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hs : SameOutside d d' (InRange (sa + 248#64) 8))
    (hu : WordAt d' (sa + 248#64) 8 (max s.seg.used (c + 1))) :
    SegHeld σ d' sa h (s.ensure c) pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 248 ∨ 256 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hs p (not_both_off hnwS (o := o) (o' := 248) (k' := 8) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p _ hp ↦ hs p fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hu, WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      WordAt.of_agree sc.abandoned (hout 264 1 (by decide) (by decide)),
      WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide))⟩
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  have h0 : sa + 248#64 = (sa + 248#64) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rw [h0] at h'
  exact inRange_of_off hnw (by decide) h'

end

end ProverX64V3Clmul.Execute.SegWalk
