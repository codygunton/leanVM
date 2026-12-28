module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

/-!
# `merge`'s head in `segments::run` (x86-64): what the head's leaf and call keep

From `cHead` to `cAllocA` the leaf writes only the frame's words `limH` and `__rust_alloc` only its
own stack (below `R - 8`) and the runtime's bytes. So:

- a safe byte (`Safe`) stays safe and unchanged across both steps (`Safe.step`);
- a frame byte at `R + t` off `limH`'s words (`AvH t`: not `128`, `168` or `240`'s eight) is
  unchanged (`FrameKeep`, from the leaf's `SameOutside` by `frame_notLim` and the call's
  `RtPost` by `alloc_frame`); its words stay (`frame_word`, `frame_agree`);
- an output's facts (`OutAt`, `KS.Heap`, `SegFixupsAt`) stay where memory agrees on the outputs'
  block, the output's blocks and the kit's read-only data and reads (`outAt_keep`, `heap_keep`,
  `fixups_keep`; `slot_in`: a slot's bytes are the outputs' block's).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes runBytes segBytes OutAt OutHdrs)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverAsm.Model.Segments (SegOut Segment RawTable Over)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr}

/-- A good byte stays good across a step. -/
theorem good_step {d d' : DataMem} (hs : Step c σ d σ' d') {p : BitVec 64} (hg : Good σ d p) :
    Good σ' d' p :=
  ⟨fun ho ↦ (hs.own p ho).elim hg.1 (isSome_isNone hg.2), hs.kept p hg.1 hg.2⟩

/-- A safe byte stays safe across a step. -/
theorem Safe.step {d d' : DataMem} (hs : Step c σ d σ' d') {p : BitVec 64} (hp : Safe c σ d p) :
    Safe c σ' d' p :=
  ⟨good_step hs hp.1, hp.2⟩

/-- **The frame's bytes `limH` leaves alone**: `R + t` with `t` none of the words at `128`,
`168`, `240`. -/
@[expose] def AvH (t : Nat) : Prop :=
  (t < 128 ∨ 136 ≤ t) ∧ (t < 168 ∨ 176 ≤ t) ∧ (t < 240 ∨ 248 ≤ t)

/-- **A frame byte off `limH`'s words is not in `limH`**, region `0` at `R - 8`. -/
theorem frame_notLim {d : DataMem} (h : Sofar c σ lv tb d) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {t : Nat} (ht : t < 2448) (hav : AvH t) :
    ¬ InLim E limH (c.R + BitVec.ofNat 64 t) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨-, hR8, hR, hS, h4⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h4
  unfold AvH at hav
  have e : (c.R + BitVec.ofNat 64 t).toNat = c.R.toNat + t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hq' : q.1 = 0 ∧ (q.2.2 ≤ t + 8 ∨ t + 8 < q.2.1) := by
    simp only [limH, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> dsimp only <;> omega
  obtain ⟨hq0, hq1⟩ := hq'
  rw [hq0, h0] at hb
  cases hb
  rw [hR8, e, hR] at h1 h2
  -- `2448 ≤ rsp` (`hS`, `hn`); no `2 ^ 64` for `omega`
  clear h4 e
  omega

/-- **The frame's bytes off `limH`'s words are unchanged** from `d` to `d'`. -/
@[expose] def FrameKeep (c : Ctx) (d d' : DataMem) : Prop :=
  ∀ t, t < 2448 → AvH t → d'.get? (c.R + BitVec.ofNat 64 t) = d.get? (c.R + BitVec.ofNat 64 t)

/-- A frame word off `limH`'s words stays. -/
theorem frame_word {d d' : DataMem} (hf : FrameKeep c d d') {o n v : Nat}
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) (hon : o + n ≤ 2448)
    (hav : ∀ i < n, AvH (o + i)) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  WordAt.of_agree hw fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf _ (by omega) (hav i hi)

/-- Frame bytes off `limH`'s words agree. -/
theorem frame_agree {d d' : DataMem} (hf : FrameKeep c d d') {o n : Nat} (hon : o + n ≤ 2448)
    (hav : ∀ i < n, AvH (o + i)) : SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hf _ (by omega) (hav i hi)

/-- **The frame across `__rust_alloc`** from RSP `R - 8`: on the call's own stack, above the
callee's, so unchanged. -/
theorem alloc_frame (hL : Layout c) {m m' : MachineData} (h : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64)
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ σ' (fun _ ↦ False) m m') {p : BitVec 64}
    (hp : InRange (c.R - 8#64) 2456 p) : m'.dmem.get? p = m.dmem.get? p :=
  hpost.2.2.2.1 p fun hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact h.rtPre.2.2.2.1 p (h.frame_stack hp) hq
    · exact h.out_of_calleeScratch hL hrsp hq ⟨_, List.mem_cons_self, hp⟩
    · exact hq
    · have := h.stack_mapped (h.frame_stack hp)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this

/-- **The frame from `cHead` to `cAllocA`**: the leaf (`SameOutside` off `InLim E limH`) and the
call (`RtPost`, the frame kept: `alloc_frame`). -/
theorem frameKeep_head {d d1 d2 : DataMem} (h : Sofar c σ lv tb d) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) (hsoL : SameOutside d d1 (InLim E limH))
    (hfr : ∀ p, InRange (c.R - 8#64) 2456 p → d2.get? p = d1.get? p) : FrameKeep c d d2 :=
  fun _ ht hav ↦ (hfr _ (h.frame_hi (inRange_off0 ht))).trans (hsoL _ (frame_notLim h h0 ht hav))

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
