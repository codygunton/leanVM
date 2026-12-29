module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStepPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

/-!
# Part of `HeadKeep` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadKeep`:
`heap_keep`, `outAt_keep`, `slot_succ`, `slot_add`, `slot_in`, `slot_sub`, `fixups_keep`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr inRange_off)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes runBytes segBytes OutAt OutHdrs)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverAsm.Model.Segments (SegOut Segment RawTable Over)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr}

omit [Host] in
/-- **A slot's bytes are the outputs' block's.** -/
theorem slot_in {ob : BitVec 64} {i L k : Nat} (hi : i < L) (hk : k < outBytes) :
    InRange ob (outBytes * L) (slot ob i + BitVec.ofNat 64 k) := by
  have hle : outBytes * (i + 1) ≤ outBytes * L := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_add, Nat.mul_one] at hle
  unfold slot
  exact inRange_off (by omega)

omit [Host] in
/-- A slot's range is the outputs' block's. -/
theorem slot_sub {ob : BitVec 64} {i L : Nat} (hi : i < L) {p : BitVec 64}
    (hp : InRange (slot ob i) outBytes p) : InRange ob (outBytes * L) p := by
  obtain ⟨k, hk, rfl⟩ := InRange.exists hp
  exact slot_in hi hk

omit [Host] in
/-- Output `i + m`'s address, from output `i`'s. -/
theorem slot_add (ob : BitVec 64) (i m : Nat) :
    slot ob (i + m) = slot ob i + BitVec.ofNat 64 (outBytes * m) := by
  unfold slot
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

omit [Host] in
/-- The next output's address. -/
theorem slot_succ (ob : BitVec 64) (i : Nat) : slot ob i + BitVec.ofNat 64 584 = slot ob (i + 1) :=
  (slot_add ob i 1).symm

/-- **An output's representation stays** where memory agrees on the outputs' block, its blocks
and the kit's data. -/
theorem outAt_keep {d d' : DataMem} {ob : BitVec 64} {i L : Nat} (hi : i < L) {x : OutHdrs}
    {g : SegOut} {bl : List Region}
    (hH : c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g.1 g.2.1 g.2.2 bl)
    (hO : OutAt d (slot ob i) x g)
    (hag : ∀ p, InRange ob (outBytes * L) p ∨ InRegions bl p ∨ InRegions c.KS.ro p ∨
      c.KS.reads p → d'.get? p = d.get? p) : OutAt d' (slot ob i) x g :=
  c.KS.out_frame d d' _ x g bl hH hO
    (fun p hp ↦ by
      rcases hp with hp | hp | hp
      · exact hag p (.inl (slot_sub hi hp))
      · exact hag p (.inr (.inl hp))
      · exact hag p (.inr (.inr (.inr hp))))
    fun p hp ↦ hag p (.inr (.inr (.inl hp)))

/-- **An output's heap stays** where memory agrees on the outputs' block, its blocks and the
kit's data. -/
theorem heap_keep {d d' : DataMem} {ob : BitVec 64} {i L : Nat} (hi : i < L) {g : SegOut}
    {bl : List Region}
    (hH : c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g.1 g.2.1 g.2.2 bl)
    (hag : ∀ p, InRange ob (outBytes * L) p ∨ InRegions bl p ∨ InRegions c.KS.ro p ∨
      c.KS.reads p → d'.get? p = d.get? p) :
    c.KS.Heap d' (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g.1 g.2.1 g.2.2 bl := by
  refine c.KS.heap_move d d' _ _ _ _ _ _ _ _ _ _ hH (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun p hp ↦ hag p (.inr (.inl hp))) (fun p hp ↦ hag p (.inr (.inr (.inl hp))))
  · exact hag _ (.inl (slot_in hi (by unfold runBytes outBytes at *; omega)))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (.inl (slot_in hi (by unfold segBytes outBytes at *; omega)))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (.inl (slot_in hi (by unfold outBytes; omega)))

omit [Host] in
/-- **An output's fixups stay** where memory agrees on the outputs' block and its blocks,
what they read being the slot's bytes or its blocks. -/
theorem fixups_keep {d d' : DataMem} {ob : BitVec 64} {i L : Nat} (hi : i < L)
    {s : Segment} {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64}
    {nch : Nat → Nat} {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} {bl : List Region}
    (hF : SegFixupsAt d (slot ob i) s fp ctrl t cp nch addr l)
    (hin : ∀ q, SegFixupsReads (slot ob i) fp ctrl s.fixups.size t.mask cp nch q →
      InRange (slot ob i) outBytes q ∨ InRegions bl q)
    (hag : ∀ p, InRange ob (outBytes * L) p ∨ InRegions bl p →
      d'.get? p = d.get? p) :
    SegFixupsAt d' (slot ob i) s fp ctrl t cp nch addr l :=
  SegFixupsAt.of_agree hF fun q hq ↦
    (hin q hq).elim (fun h ↦ hag q (.inl (slot_sub hi h))) fun h ↦ hag q (.inr h)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
