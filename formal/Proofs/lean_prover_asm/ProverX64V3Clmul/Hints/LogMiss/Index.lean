module

public import ProverX64V3Clmul.Hints.Find.Loop
public import ProverX64V3Clmul.Hints.LogMiss.Eval

/-!
# A `GPow`'s `index`: what `GPow::log_miss` and `TABLE`'s closure both use

- `idxOf`: `index` as the probe reads it (`FindProof.Co`);
- `GPowAt.of_index`: a `GPow` with its `index` replaced, from the new `index` at `+24` and the rest
  of its bytes and blocks unchanged.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime

@[expose] public section

/-- `index` of `t` in the blocks `h`, as the probe reads it. -/
def idxOf (h : GPowHdr) (t : GPow) : FindProof.Co :=
  ⟨t.index, Nat.log2 t.index.slots.size, h.index.slots, h.index.tags⟩

end

public section

theorem add_zero' (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A `GPow` with its `index` replaced**: the new `index` at `+24`, the other bytes of the `GPow`
and the strides' and `coarse`'s blocks unchanged. -/
theorem GPowAt.of_index {d d' : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} {hi : IndexHdr}
    {ti : Index} (hg : GPowAt d a h t) (hix : IndexAt d' (a + BitVec.ofNat 64 indexOff) hi ti)
    (hag : ∀ p, (InRange a gpowBytes p ∧ ¬ InRange (a + BitVec.ofNat 64 indexOff) indexBytes p) ∨
      InRegions ((h.strides, 8 * h.cap.toNat) :: h.coarse.blocks t.coarse.slots.size) p →
      d'.get? p = d.get? p) (hnw : NoWrap a gpowBytes) :
    GPowAt d' a { h with index := hi } { t with index := ti } := by
  obtain ⟨hv, hc, hs, -, hco, hf, hfw⟩ := hg
  unfold NoWrap at hnw
  have h648 : gpowBytes = 648 := rfl
  have h24 : indexOff = 24 := rfl
  have h56 : indexBytes = 56 := rfl
  have hA : ∀ o n, (o + n ≤ indexOff ∨ indexOff + indexBytes ≤ o) → o + n ≤ gpowBytes → 0 < n →
      ∀ p, InRange (a + BitVec.ofNat 64 o) n p → d'.get? p = d.get? p := fun o n ho hn hn0 p hp ↦ by
    refine hag p (.inl ⟨inRange_sub hn hp, fun h' ↦ ?_⟩)
    have e24 : (a + BitVec.ofNat 64 indexOff).toNat = a.toNat + 24 :=
      toNat_add_of_lt (by omega)
    have eo : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e24]; omega), e24] at h'
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eo]; omega), eo] at hp
    omega
  have e0 : a = a + BitVec.ofNat 64 0 := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨VecHdrAt.of_agree hv fun p hp ↦ hA 0 24 (.inl (by simp [indexOff])) (by decide) (by decide) p
      (by rw [← e0]; exact hp), hc, fun j hj ↦ ?_, hix,
    IndexAt.of_agree hco fun p hp ↦ ?_, hf, fun i hi ↦ ?_⟩
  · have hlc := hv.2.2.2
    have hj' : j < t.strides.size := hj
    simp only at hlc
    exact (hs j hj').of_agree fun i hi ↦ hag _ (.inr (InRegions.of_mem
      (r := (h.strides, 8 * h.cap.toNat)) List.mem_cons_self (inRange_off (by omega))))
  · rcases hp with hp | ⟨r, hr, hp⟩
    · exact hA coarseOff indexBytes (.inr (by decide)) (by decide) (by decide) p hp
    · exact hag p (.inr ⟨r, List.mem_cons_of_mem _ hr, hp⟩)
  · have hi' : i < 64 := hf ▸ hi
    have hw := hfw i hi
    rw [← FindProof.add_ofNat_add'] at hw ⊢
    exact WordAt.of_agreeIn (N := 8 * 64) hw (by omega)
      (hA firstOff (8 * 64) (.inr (by decide)) (by decide) (by decide))

end

end ProverX64V3Clmul.Hints.LogMissProof
