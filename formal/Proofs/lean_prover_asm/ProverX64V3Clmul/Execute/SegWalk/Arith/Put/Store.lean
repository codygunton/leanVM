module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Keeps

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the stores' kit

- `stepped_write'`: `Stepped` over the machine's own writes to the machine's memory, in tables
  with the same blocks (a write to an overlay bucket changes the tables' values);
- `load_word`, `lane_eval`, `eq64_eval`, `word_eq_iff`: a cell's words as the code reads them;
- `inLim_range`: a byte of a cut's range `(r, lo, hi)`, in the bytes from `b + lo`;
- `slot_in`: where the slot's cell lies, in a region of the machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open LeanVM.Parameters (E K)

public section

/-! ## A cell's words -/

/-- A word of region `r` at `o`, `n` bytes, holding `v`. -/
theorem load_word [Kraken.Labels] {env : Env} {r o n v : Nat} {a : BitVec 64} (hb : env.base r = a)
    (hw : WordAt env.mem0 (a + BitVec.ofNat 64 o) n v) :
    (Sym.load r o n).eval env = BitVec.ofNat 64 v := by
  show env.load r o n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hw.2]

theorem lane_eval (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [show x.toNat = x.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem eq64_eval (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  by_cases h : x = y <;> simp [CmpOp.apply, low, Width.bits, h]

/-- **Two words are one** when their three lanes are. -/
theorem word_eq_iff {a b : E} : a = b ↔ a.c0.lane.toBitVec = b.c0.lane.toBitVec ∧
    a.c1.lane.toBitVec = b.c1.lane.toBitVec ∧ a.c2.lane.toBitVec = b.c2.lane.toBitVec := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨a0, a1, a2⟩ := a
    obtain ⟨b0, b1, b2⟩ := b
    have l0 := K.lane_injective (UInt64.toBitVec_inj.mp h0)
    have l1 := K.lane_injective (UInt64.toBitVec_inj.mp h1)
    have l2 := K.lane_injective (UInt64.toBitVec_inj.mp h2)
    subst l0 l1 l2
    rfl

/-- **The state's test** (`movzbl 28(%rax)`, `cmpb $2`): the cell is not written. -/
theorem state_eval [Kraken.Labels] {env : Env} {a : BitVec 64} {x : Cell} (hb : env.base 2 = a)
    (hx : CellAt env.mem0 a x) :
    (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)).not.eval env =
      decide (x.state ≠ .written) := by
  show (!(CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 ((Sym.load 2 28 1).eval env))
    (BitVec.ofNat 64 2))) = _
  rw [load_word hb hx.state]
  cases x.state <;> rfl

/-- The old state's register (`movzbl 28(%rax), %r12d`). -/
theorem stateReg_eval [Kraken.Labels] {env : Env} {a : BitVec 64} {x : Cell} (hb : env.base 2 = a)
    (hx : CellAt env.mem0 a x) :
    (Sym.un (.zext .W8) .W32 (.load 2 28 1)).eval env = BitVec.ofNat 64 (stateCode x.state) := by
  show UnOp.apply (.zext .W8) .W32 ((Sym.load 2 28 1).eval env) = _
  rw [load_word hb hx.state]
  cases x.state <;> rfl

/-- A byte of a cut's range `(r, lo, hi)`, its region not wrapping: in the bytes from `b + lo`. -/
theorem inLim_range [Kraken.Labels] {env : Env} {r lo hi sz : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, sz)) (hnw : NoWrap b sz) (hhi : hi ≤ sz) {p : BitVec 64}
    (h : InLim env [(r, lo, hi)] p) : InRange (b + BitVec.ofNat 64 lo) (hi - lo) p := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  dsimp only at h1 h2
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff
    (by rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega),
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
  omega

/-! ## The machine across a store -/

variable [Host] {k : Nat} {X : PCtx}

omit [Host] in
theorem s1_seg_own : (s1 X).seg.own = X.s.seg.own :=
  (ProverAsm.Model.Segments.SegMem.keeps_slot (s0 X) X.t).1

omit [Host] in
/-- The slot's machine keeps the own ranges. -/
theorem s1_own : (s1 X).own = X.s.own := by
  funext c
  unfold SegMem.own
  rw [s1_seg_own]

omit [Host] in
theorem s1_slot : (s0 X).slot X.t = (cx X, s1 X) := rfl

omit [Host] in
theorem setSlot_g (s : SegMem GPow) (c : Nat) (x : Cell) : (s.setSlot c x).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

omit [Host] in
/-- The not-own flag across ghosts that keep RBP's. -/
theorem Flag.of_eq {g g' : Nat → BitVec 64} (h : Flag X g) (he : g' 34 = g 34) : Flag X g' := by
  unfold Flag at *; rw [he]; exact h

omit [Host] in
theorem s2_seg_own : (s2 X).seg.own = X.s.seg.own :=
  ((ProverAsm.Model.Segments.SegMem.keeps_setSlot (s1 X) X.t (newCell X)).1).trans s1_seg_own

/-- **`Stepped` over the machine's own writes `Y`** to what a call on the segment writes or the
piece's own bytes, none the runtime's or a GOT slot, to a machine `s''` held in tables `h3` with
the same blocks. -/
theorem stepped_write' (H : PPre X) {fr : List (Nat × Nat)} {s' s'' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.c.R) (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop}
    (hw : SameOutside d1.dmem d2.dmem Y)
    (hh : ∀ σ2 h2 tb2, SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n
      X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d1 → Q h2 →
      (∀ p, Y p → SegW X.c.sa h2 s'.seg X.c.pg X.c.n p ∨ WP X fr p) ∧ (∀ p, Y p → ¬ σ2.own p) ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i)) ∧
      ∃ h3 : SegHdrs, h3.blocks = h2.blocks ∧ (∀ c ∈ emptyCtrls h3, c ∈ emptyCtrls h2) ∧
        SegHeld σ2 d2.dmem X.c.sa h3 s'' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 ∧ Q' h3)
    (hg : s''.mem.g = s'.mem.g) (ho : s'.seg.own = X.s.seg.own) : Stepped X fr s'' Q' d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  obtain ⟨hY, hown, hgot, h3, hbl, hem, hh3, hq'⟩ := hh σ2 h2 tb2 hs hq
  have hs2 : SegStep X.c.rt (X.c.S + 8) σ2 X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2
      (WP X fr) σ2 h3 s'' tb2 d1 d2 :=
    SegStep.of_writes_hdrs hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2 hs.held.live hk hw hY
      hown hgot hbl hem hh3 hg
  refine ⟨σ2, h3, tb2, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 ho
    fun p h1 h2 ↦ absurd ?_ h2).mono fun p hp ↦ hp.elim id id, hq'⟩
  unfold scratchRet at h1 ⊢
  rwa [hr, ← H.mid.rsp]

/-- **Where the slot's cell lies**: its 32 bytes in a region of the machine. -/
theorem slot_in {σ2 : RtState} {d : DataMem} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr}
    (hH : SegHeld σ2 d X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2) {a : BitVec 64}
    (hp : SlotPlace X h2 a) :
    ∃ r ∈ segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh s'.mem.g,
      ∀ p, InRange a 32 p → InRange r.1 r.2 p := by
  rcases hp with ⟨-, rfl, hlt⟩ | ⟨-, i, hi, hf, -, rfl⟩
  · have hj : X.t / pageCells < X.c.n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hlt
    have hmem := page_mem (pg := X.c.pg) (sa := X.c.sa) (ga := X.c.ga) (pgt := X.c.pgt) (h := h2)
      (gh := X.c.gh) hj s'.mem.g
    refine ⟨_, hmem, fun p hp ↦ inRange_of_off (hH.disj.1 _ hmem) (o := cellBytes * (X.t % pageCells))
      (k := 32) ?_ hp⟩
    show 32 * (X.t % 65536) + 32 ≤ 32 * 65536
    have := Nat.mod_lt X.t (show 0 < 65536 by decide)
    omega
  · obtain ⟨b, hb, o, ho32, hbo⟩ := overCell_in hH hi hf
    refine ⟨b, mem_segRegions hb, fun p hp ↦ ?_⟩
    rw [hbo] at hp
    exact inRange_sub (hH.disj.1 _ (mem_segRegions hb)) ho32 hp

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
