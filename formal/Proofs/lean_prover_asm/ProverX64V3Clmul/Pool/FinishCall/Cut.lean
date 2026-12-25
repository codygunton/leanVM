module

public import ProverAsm.Runtime.FinishSite

/-!
# `finish`'s cut in `segments::run` (x86-64)

`segments::run` (`Execute.SegmentsRun.code`) inlines `segments::finish`: after the segments'
dispatch (`map_collect` over the segment workers) and the merge, it publishes the fixups' job and
then the count pass's. The proofs of those two dispatches start from a cut at `finish`'s first block
(`.LBB485_567`), where the outputs are a `Vec` of `L` outputs of 584 bytes at `base`, its pointer
and length in `run`'s frame.

This module states what the cut assumes of the outputs, the one hypothesis the segments' dispatch
discharges later (its postcondition over the segment workers):

- `FixOuts fx base L segBytes d`: output `k` holds its segment's fixups and overlay, `fx k` the
  fixups' counts' addresses and deltas (`SegFixupsAt`, whose `rep` field is the overlay's table
  holding the overlay, `RawTable.Rep`, which hashbrown's inserts establish); the bytes those
  fixups read are `segBytes`; the counts are mapped and apart from those bytes and the outputs; the
  outputs are mapped and end below `2 ^ 64`; none of it is the last address `2 ^ 64 - 1`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads segReg)

@[expose] public section

/-- **The outputs at the cut**: `L` outputs of 584 bytes at `base`; output `k` holds a segment's
fixups and overlay whose counts and deltas are `fx k` (`SegFixupsAt`), reading only `segBytes`; the
counts mapped and none of their bytes among `segBytes` or the outputs; the outputs mapped; the
outputs ending below `2 ^ 64`; no byte of `segBytes` or the counts the last address `2 ^ 64 - 1`
(so that no word read wraps). -/
structure FixOuts (fx : Nat → List (BitVec 64 × Nat)) (base : BitVec 64) (L : Nat)
    (segBytes : BitVec 64 → Prop) (d : DataMem) : Prop where
  segs : ∀ k < L, ∃ s fp ctrl t cp nch addr,
    SegFixupsAt d (base + BitVec.ofNat 64 (584 * k)) s fp ctrl t cp nch addr (fx k) ∧
      ∀ p, SegFixupsReads (base + BitVec.ofNat 64 (584 * k)) fp ctrl s.fixups.size t.mask cp nch
        p → segBytes p
  mapped : ∀ k < L, ∀ x ∈ fx k, Mapped d x.1 4
  apart : ∀ p, (segBytes p ∨ InRange base (584 * L) p) → ∀ k < L, ¬ segReg fx k p
  outs : Mapped d base (584 * L)
  outLow : base.toNat + 584 * L < 2 ^ 64
  low : ∀ p, (segBytes p ∨ ∃ k < L, segReg fx k p) → p.toNat + 1 < 2 ^ 64

end

public section

/-- The outputs at the cut survive a change of memory that keeps the bytes the fixups read
(`segBytes`) and keeps mapped memory mapped. -/
theorem FixOuts.of_agree {fx : Nat → List (BitVec 64 × Nat)} {base : BitVec 64} {L : Nat}
    {segBytes : BitVec 64 → Prop} {d d' : DataMem} (h : FixOuts fx base L segBytes d)
    (hk : Kept d d') (hag : ∀ p, segBytes p → d'.get? p = d.get? p) : FixOuts fx base L segBytes d' where
  segs k hk' := by
    obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := h.segs k hk'
    exact ⟨s, fp, ctrl, t, cp, nch, addr, hs.of_agree fun p hp ↦ hag p (hr p hp), hr⟩
  mapped k hk' x hx i hi := hk _ (h.mapped k hk' x hx i hi)
  apart := h.apart
  outs i hi := hk _ (h.outs i hi)
  outLow := h.outLow
  low := h.low

open ProverAsm.Runtime (FixupsLayout FixupsInv FinishFixupsEnvAt JTEntryAt fixupsJT addrOf)

/-- **The fixups' invariant at the dispatch**: from the outputs at the cut (`FixOuts`), the
environment's chain in place, the jump table in place, and the chain's words and the table not the
last address and holding no count. -/
theorem fixupsInv_of [Kraken.Labels] {fx : Nat → List (BitVec 64 × Nat)} {F : FixupsLayout}
    {d : DataMem} (h : FixOuts fx F.base F.L F.segBytes d) (henv : FinishFixupsEnvAt F d)
    (hjt : ∀ i < 6, JTEntryAt d i)
    (hw : ∀ p, ((∃ a, (a = F.data ∨ a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨
      a = F.v + 16#64) ∧ InRange a 8 p) ∨ InRange (addrOf fixupsJT) 24 p) →
      p.toNat + 1 < 2 ^ 64 ∧ ∀ k < F.L, ¬ segReg fx k p) :
    FixupsInv fx F d := by
  refine ⟨henv, fun k hk ↦ ?_, h.mapped, fun p hp k hk ↦ ?_, h.outs, h.outLow, hjt, fun p hp ↦ ?_⟩
  · obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := h.segs k hk
    exact ⟨s, fp, ctrl, t, cp, nch, addr, hs, fun p hp ↦ .inr (.inr (.inl (hr p hp)))⟩
  · rcases hp with hp | hp | hp | hp
    · exact (hw p (.inl hp)).2 k hk
    · exact h.apart p (.inr hp) k hk
    · exact h.apart p (.inl hp) k hk
    · exact (hw p (.inr hp)).2 k hk
  · rcases hp with (hp | hp | hp | hp) | hp
    · exact (hw p (.inl hp)).1
    · have he : p = F.base + (p - F.base) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hp' : (p - F.base).toNat < 584 * F.L := hp
      have := h.outLow
      rw [he, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact h.low p (.inl hp)
    · exact (hw p (.inr hp)).1
    · exact h.low p (.inr hp)

end

end ProverX64V3Clmul.Pool.FinishCall
