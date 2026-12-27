module

public import ProverAsm.Runtime.FinishSite

/-!
# The outputs at `finish`'s first block in `segments::run` (x86-64)

`FixOuts fx base L segBytes d`: output `k` holds its segment's fixups and overlay, `fx k` the fixups' counts' addresses and deltas (`SegFixupsAt`);
the bytes those fixups read are `segBytes`; the counts are mapped and apart from those bytes and the outputs; the outputs are mapped and end below
`2 ^ 64`; none of it is the last address `2 ^ 64 - 1`.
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

end ProverX64V3Clmul.Pool.FinishCall
