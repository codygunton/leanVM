module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Input
public import Bridge.ProverAsm.Statement.RawVec
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the lanes' push, `grow_one`'s precondition

From `keccak_input`'s `Ok` with the `Vec<Lanes>` full (4214, `InputDone`), the handler calls
`RawVec<Lanes>::grow_one(la)` (`wLg`, 200-byte elements aligned to `8`), then pushes the lanes
(`wLp`, from 4217 to 4237).

- `lanesCap_of_held`: the `Vec<Lanes>`'s buffer, `200 · cap` bytes, is below `2^63`: when the
  capacity is not `0` it is a live block, which the runtime keeps below `2^63` bytes
  (`LiveMapped`).
- `On.lanesGrowPre`: `grow_one`'s precondition (`GrowOnePreFor 200`) at its call from the loop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Statement.RawVec (GrowOnePreFor)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The `Vec<Lanes>`'s buffer is below `2^63` bytes**: when its capacity is not `0`, its block
`(ptr, 200 · cap)` is one of the loop's blocks, live (`Held.live`), which the runtime keeps below
`2^63` bytes (`LiveMapped`). -/
theorem lanesCap_of_held {d d' : DataMem} (H : Held c s d) (hlm : LiveMapped s.σ d') :
    lanesBytes * s.hk.cap.toNat < 2 ^ 63 := by
  by_cases h0 : s.hk.cap = 0
  · simp [h0]
  · have hb : (s.hk.ptr, lanesBytes * s.hk.cap.toNat) ∈ s.blocks :=
      LS.mem_blocks.2.2.2.2 (by simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton])
    exact (hlm _ (H.live _ hb).1).2.2.2

/-- **`grow_one<Lanes>`'s precondition from the loop**: from the loop's state `s` at `m0`, the
handler spills frame bytes (`W0`, off what `Held` reads) and calls `grow_one` (RSP `R - 8`) on the
`Vec<Lanes>` (RDI `la`): its header `hk`, its buffer below `2^63` bytes and live, the header, the
callee's stack and the buffer apart, the header none of the runtime's nor a GOT slot. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lanesGrowPre {m0 m : MachineData}
    (h : On c s L m0) (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false)
    (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p)
    (hrdi : reg m .rdi = c.la) :
    GrowOnePreFor lanesBytes c.rt c.S s.σ s.hk m := by
  have P := h.memCallPre hrsp hdf hk0 hs0 hW0
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2 hp
  obtain ⟨hS, hR⟩ := h.stackN
  have e : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  have hRS : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    KeccakGkr.toNat_sub_of_le (by omega)
  have hlaR : (c.la, 24) ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hlaT : (c.la, 24) ∈ c.fixedRegs.tail := by simp [Ctx.fixedRegs]
  have hnwL := H1.disj.1 _ hlaR
  have hblk : ∀ b ∈ s.hk.block lanesBytes, b ∈ s.blocks := fun b hb ↦ LS.mem_blocks.2.2.2.2 hb
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.mp H1.disj.2
  -- The header's 16 bytes apart from the callee's stack and from the buffer.
  have apS : Apart c.la 16 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    have := H1.stack.1 _ (List.mem_append_right _ hlaT)
    dsimp only at this
    unfold Apart at this ⊢; omega
  have apB : ∀ b ∈ s.hk.block lanesBytes, Apart c.la 16 b.1 b.2 := fun b hb ↦ by
    have := hcross (c.la, 24) (by simp [Ctx.fixedRegs]) b (hblk b hb)
    dsimp only at this
    unfold Apart at this ⊢; omega
  have apSB : ∀ b ∈ s.hk.block lanesBytes,
      Apart (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) b.1 b.2 := fun b hb ↦ by
    have := H1.stack.1 b (List.mem_append_left _ (hblk b hb))
    unfold Apart at this ⊢; omega
  have hpwB : (s.hk.block lanesBytes).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    unfold VecHdr.block; split <;> simp
  unfold GrowOnePreFor
  rw [hrdi]
  refine ⟨hdf, P.rt, ⟨H1.lanes.1, H1.lanes.2.1⟩, lanesCap_of_held H1 P.rt.2.2.1.2.2,
    fun b hb ↦ H1.live b (hblk b hb), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · dsimp only at hnwL ⊢; unfold NoWrap at hnwL ⊢; omega
    · unfold stackRegion NoWrap; rw [e, hRS]; omega
    · exact H1.disj.1 r (List.mem_append_right _ (hblk r hr))
  · simp only [stackRegion, e, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨apS, apB⟩, apSB, hpwB⟩
  · rintro p ⟨r, hr, hp⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact H1.notOwned p ⟨_, hlaR, inRange_mono (by omega) hp⟩
  · exact fun l hl i hi hin ↦ H1.got _ hlaR l hl i hi (inRange_mono (by omega) hin)

end

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.On.lanesGrowPre

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
