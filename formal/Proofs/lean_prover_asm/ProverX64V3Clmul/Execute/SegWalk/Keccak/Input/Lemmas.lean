module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Step
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frames

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: small lemmas

- `eq32_one_eval`, `eq64_eval`: the result's tag test and the push's room test;
- `frame_of_frOff`: a walk's writes in `FrOff c L` keep the runtime's state (`Frame`);
- `frame_then`: a run in `FrOff c L` then one whose writes and gifts lie in it, one run;
- `scratch_frOff`, `res_frOff`: a call's stack (RSP `R - 8`) and a result in the frame are
  `FrOff`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

section
variable [Kraken.Labels] {env : Env}

/-- A 64-bit equality test of two values below `2^64`. -/
theorem eq64_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (x = y) := by
  show CmpOp.apply .eq .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · intro h; rw [h]

/-- A 32-bit equality test of a value below `2^32` with `1`. -/
theorem eq32_one_eval {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (SBool.cmp .eq .W32 a (.lit 1)).eval env = decide (x = 1) := by
  show CmpOp.apply .eq .W32 (a.eval env) (BitVec.ofNat 64 1) = _
  rw [ha]
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

end

variable [Kraken.Labels] {c : OpCtx} {rt : Runtime} {σ : RtState} {m m1 m2 : MachineData}

/-- **Two runs that keep the runtime's state, one**: the second's writes and gifts inside `W`. -/
theorem frame_then {W W1 X G : BitVec 64 → Prop}
    (h1 : ProverX64V3Clmul.KeccakGkr.Frame rt σ σ W1 (fun _ ↦ False) m m1)
    (h2 : ProverX64V3Clmul.KeccakGkr.Frame rt σ σ X G m1 m2) (hk : Kept m.dmem m2.dmem) (hW1 : ∀ p, W1 p → W p)
    (hX : ∀ p, X p → W p) (hG : ∀ p, G p → W p) :
    ProverX64V3Clmul.KeccakGkr.Frame rt σ σ W (fun _ ↦ False) m m2 := by
  have h := (h1.trans h2).mono (W' := W) (G' := fun p ↦ False ∨ G p)
    (fun p hp ↦ hp.elim (hW1 p) (hX p)) fun _ hp ↦ hp
  exact ProverX64V3Clmul.KeccakGkr.Frame.giftW (G' := G) h hk hG fun p hp _ ↦ .inr (.inl hp)

/-- **`FrOff`'s bytes**, from a state at RSP `R` on the segment's machine: none of the runtime's,
none of its GOT slots. -/
theorem frOff_safe (H : OpPre c) {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
    {tb1 : Option GPowHdr} (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) (hrsp : rspOf m = c.R)
    {L : List (Nat × Nat)} (hL : fwOk L = true) :
    (∀ p, FrOff c L p → ¬ σ1.own p) ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ FrOff c L (gotAddr l + BitVec.ofNat 64 i) := by
  have hcls : ∀ p, FrOff c L p →
      scratchRet m (c.S + 8) p ∨ InRange (frameReg c.R).1 (frameReg c.R).2 p := fun p hp ↦ by
    rcases (fr_sound H hL hp).2.1 with h | h
    · refine .inl ?_
      unfold scratchRet at h ⊢
      rwa [hrsp, ← H.rsp]
    · exact .inr h
  refine ⟨fun p hp ho ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hcls p hp with h | h
    · exact hOn.rt.2.2.2.1 p h ho
    · exact hF.notOwned p ⟨_, List.mem_singleton_self _, h⟩ ho
  · rcases hcls _ hp with h | h
    · exact hOn.rt.2.2.2.2.2 l hl i hi h
    · exact hF.got l hl i hi h

/-- **`FrOff`'s bytes are data memory**, from a state at RSP `R` on the segment's machine: the
callees' stack (`StackOk`) and the frame (`FrameOk`). -/
theorem frOff_mapped (H : OpPre c) {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
    {tb1 : Option GPowHdr} (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) (hrsp : rspOf m = c.R)
    {L : List (Nat × Nat)} (hL : fwOk L = true) {p : BitVec 64} (hp : FrOff c L p) :
    (m.dmem.get? p).isSome := by
  rcases (fr_sound H hL hp).2.1 with h | h
  · have h' : scratchRet m (c.S + 8) p := by
      unfold scratchRet at h ⊢
      rwa [hrsp, ← H.rsp]
    exact mapped_byte hOn.rt.1.2.2 h'
  · exact mapped_byte hF.mapped h

/-- **A run's writes in `FrOff c L`** (frame bytes and the callees' stack), from a state at RSP
`R` on the segment's machine: the runtime's state kept. -/
theorem frame_of_frOff (H : OpPre c) {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
    {tb1 : Option GPowHdr} (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) (hrsp : rspOf m = c.R)
    {L : List (Nat × Nat)} (hL : fwOk L = true) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (FrOff c L)) :
    ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m m1 :=
  have h := frOff_safe H hOn hF hrsp hL
  Frame.of_safe hOn.rt.2.1 hOn.rt.2.2.1 hOn.rt.2.2.2.2.1 hk hs h.1 h.2

/-- **A run in `FrOff c L` from `m`, then more writes in it**: one run from `m`. -/
theorem frame_extend (H : OpPre c) {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
    {tb1 : Option GPowHdr} (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) (hrsp : rspOf m = c.R)
    {L : List (Nat × Nat)} (hL : fwOk L = true)
    (hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m m1)
    (hk : Kept m1.dmem m2.dmem) (hs : SameOutside m1.dmem m2.dmem (FrOff c L)) :
    ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m m2 := by
  obtain ⟨hno, hgot⟩ := frOff_safe H hOn hF hrsp hL
  obtain ⟨hk0, hinv, hla, hso, hown, hgs⟩ := hf
  exact ⟨fun p hno hp ↦ hk p (hk0 p hno hp), c.rt.inv_frame σ1 _ _ hinv fun p ho ↦
      hs p fun hx ↦ hno p hx ho, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    fun p hp ↦ (hs p fun hx ↦ hp (.inr (.inl hx))).trans (hso p hp), hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs.1 hs hgot, hgs.2⟩

omit [Kraken.Labels] in
/-- `FrOff` grows with its ranges. -/
theorem FrOff.mono {L L' : List (Nat × Nat)} (hL : ∀ q ∈ L, q ∈ L') {p : BitVec 64}
    (h : FrOff c L p) : FrOff c L' p :=
  h.imp_right fun ⟨q, hq, h1, h2⟩ ↦ ⟨q, hL q hq, h1, h2⟩

omit [Kraken.Labels] in
/-- An offset's offset. -/
theorem addr_off (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A call's stack** (RSP `R - 8`, `S` bytes) is `FrOff`'s. -/
theorem scratch_frOff (H : OpPre c) {L : List (Nat × Nat)} (hr : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratch m c.S p) : FrOff c L p := by
  obtain ⟨hS, -, e8⟩ := nums H
  have := (ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hr, e8]; omega)).1 hp
  rw [hr, e8] at this
  exact .inl this

/-- **A result in the frame** at `R + o` is `FrOff`'s, its range listed. -/
theorem res_frOff (H : OpPre c) {L : List (Nat × Nat)} {o n : Nat} (hon : o + n ≤ 2800)
    (hn : 0 < n) (hm : (o + 8, o + 8 + n) ∈ L) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 o) n p) : FrOff c L p := by
  have := (inRange_R H hon hn).1 hp
  obtain ⟨hS, -, -⟩ := nums H
  exact .inr ⟨_, hm, by dsimp only; omega, by dsimp only; omega⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
