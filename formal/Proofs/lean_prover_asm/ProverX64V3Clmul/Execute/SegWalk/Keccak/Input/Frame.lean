module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: what its steps write

The input's walks and calls before `keccak_steps`' push write only frame bytes, a callee's stack
and the runtime's memory. `FrOff c L` is such a set of bytes as numbers: the callees' stack below
`R - 8` and the frame's ranges `L` (region `0`'s offsets, from `R - 8`). `fwOk L` checks that
each range lies in the handler's writes `fw` and off the rows' area; `fr_sound` gives what follows
(the handler's `c.W`, not the rows' area, inside `fw` on the frame), `fr_lanes` that it misses
`keccak_steps`, `fr_avoid` that it misses a frame word.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- **Bytes the input's steps write**, as numbers: the callees' `S` bytes below `R - 8`, and the
frame's ranges `[R - 8 + lo, R - 8 + hi)` of `L`. -/
def FrOff (c : OpCtx) (L : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  (c.R.toNat - 8 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat - 8) ∨
    ∃ q ∈ L, c.R.toNat - 8 + q.1 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + q.2

/-- Each range of `L` is the return slot or inside one of `fwOffs`, off the rows' area (from
`R + 1152` to `R + 1312` and from `R + 1424` to `R + 1456`, `rowsArea`). -/
def fwOk (L : List (Nat × Nat)) : Bool :=
  L.all fun q ↦ (decide (q.2 ≤ 8) ||
      fwOffs.any fun f ↦ decide (f.1 + 8 ≤ q.1) && decide (q.2 ≤ f.1 + 8 + f.2)) &&
    (decide (q.2 ≤ 1160) || decide (1320 ≤ q.1) && decide (q.2 ≤ 1432) ||
      decide (1464 ≤ q.1))

/-- The word of `n` bytes at `R + o` misses every range of `L`. -/
def avoids (L : List (Nat × Nat)) (o n : Nat) : Bool :=
  L.all fun q ↦ decide (q.2 ≤ o + 8) || decide (o + 8 + n ≤ q.1)

end

public section

variable [Kraken.Labels] {c : OpCtx}

/-- **The frame's numbers**: the callees' stack below it, the frame not wrapping. -/
theorem nums (H : OpPre c) :
    c.S + 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 ∧ (c.R - 8#64).toNat = c.R.toNat - 8 := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  exact ⟨hT, by omega, e8⟩

/-- A range at `R + o` inside the frame, as numbers. -/
theorem inRange_R (H : OpPre c) {o n : Nat} (hon : o + n ≤ 2800) (hn : 0 < n) {p : BitVec 64} :
    InRange (c.R + BitVec.ofNat 64 o) n p ↔ c.R.toNat + o ≤ p.toNat ∧ p.toNat < c.R.toNat + o + n := by
  obtain ⟨-, htop, -⟩ := nums H
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num (toNat_add_of_lt (by omega)) (by omega)]

/-- The frame, as numbers. -/
theorem inFrame_iff (H : OpPre c) {p : BitVec 64} :
    InRange (frameReg c.R).1 (frameReg c.R).2 p ↔
      c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat + 2800 := by
  obtain ⟨hS, htop, e8⟩ := nums H
  show InRange (c.R - 8#64) 2808 p ↔ _
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
  omega

/-- The callees' stack and return slot below the frame, as numbers. -/
theorem inStack_iff (H : OpPre c) {p : BitVec 64} :
    InRange (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) p ↔
      c.R.toNat - 8 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 := by
  obtain ⟨hS, htop, e8⟩ := nums H
  have e : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [toNat_sub_of_le (by omega), e8]
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num e (by omega)]
  omega

/-- **What `FrOff` writes**: frame bytes or the callees' stack; the handler's writes `c.W`; off
the rows' area; inside `fw` on the frame. -/
theorem fr_sound (H : OpPre c) {L : List (Nat × Nat)} (hL : fwOk L = true) {p : BitVec 64}
    (hp : FrOff c L p) :
    (c.R.toNat - 8 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat + 2800) ∧ c.W p ∧ ¬ rowsArea c.R p ∧
      (InRange (frameReg c.R).1 (frameReg c.R).2 p → fw c p) := by
  obtain ⟨hS, htop, -⟩ := nums H
  have hW : c.R.toNat - 8 - c.S ≤ p.toNat → p.toNat < c.R.toNat + 2800 → c.W p := fun h1 h2 ↦ by
    by_cases hlo : p.toNat < c.R.toNat - 8
    · refine .inl ?_
      show scratchRet c.m0 (c.S + 8) p
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [H.rsp]; omega) (by rw [H.rsp]; omega),
        H.rsp]
      omega
    · exact .inr ((inFrame_iff H).2 ⟨by omega, h2⟩)
  have hrows : p.toNat < c.R.toNat + 1152 ∨
      (c.R.toNat + 1312 ≤ p.toNat ∧ p.toNat < c.R.toNat + 1424) ∨ c.R.toNat + 1456 ≤ p.toNat →
      ¬ rowsArea c.R p := fun h hr ↦ by
    rcases hr with hr | hr
    · have := (inRange_R H (o := 1152) (n := 160) (by decide) (by decide)).1 hr
      omega
    · have := (inRange_R H (o := 1424) (n := 32) (by decide) (by decide)).1 hr
      omega
  have hret : c.R.toNat - 8 ≤ p.toNat → p.toNat < c.R.toNat → fw c p := fun h1 h2 ↦ by
    refine .inl ?_
    obtain ⟨-, -, e8⟩ := nums H
    rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
    omega
  rcases hp with ⟨h1, h2⟩ | ⟨q, hq, h1, h2⟩
  · exact ⟨⟨h1, by omega⟩, hW h1 (by omega), hrows (.inl (by omega)), fun hf ↦ by
      have := (inFrame_iff H).1 hf
      omega⟩
  · have hq' := List.all_eq_true.mp hL q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hq'
    obtain ⟨hin, hout⟩ := hq'
    have hfw : ∀ f ∈ fwOffs, 0 < f.2 ∧ f.1 + f.2 ≤ 2800 := by decide
    have hro : p.toNat < c.R.toNat + 1152 ∨
        (c.R.toNat + 1312 ≤ p.toNat ∧ p.toNat < c.R.toNat + 1424) ∨
        c.R.toNat + 1456 ≤ p.toNat := by
      clear hin; omega
    rcases hin with h | ⟨f, hf, h3, h4⟩
    · have hlo : c.R.toNat - 8 - c.S ≤ p.toNat := by omega
      have hhi : p.toNat < c.R.toNat + 2800 := by omega
      exact ⟨⟨hlo, hhi⟩, hW hlo hhi, hrows hro, fun _ ↦ hret (by omega) (by omega)⟩
    · obtain ⟨hf0, hfb⟩ := hfw f hf
      have hlo : c.R.toNat - 8 - c.S ≤ p.toNat := by omega
      have hhi : p.toNat < c.R.toNat + 2800 := by omega
      exact ⟨⟨hlo, hhi⟩, hW hlo hhi, hrows hro,
        fun _ ↦ .inr ⟨f, hf, (inRange_R H hfb hf0).2 ⟨by omega, by omega⟩⟩⟩

/-- **A frame word that `L` avoids** is none of `FrOff`'s bytes. -/
theorem fr_avoid (H : OpPre c) {L : List (Nat × Nat)} {o n : Nat} (hon : o + n ≤ 2800)
    (hn : 0 < n) (hA : avoids L o n = true) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 o) n p) : ¬ FrOff c L p := by
  have hp' := (inRange_R H hon hn).1 hp
  obtain ⟨hS, -, -⟩ := nums H
  rintro (⟨h1, h2⟩ | ⟨q, hq, h1, h2⟩)
  · omega
  · have := List.all_eq_true.mp hA q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

/-- **A frame byte outside `fw`** is none of `FrOff`'s bytes. -/
theorem fr_fw (H : OpPre c) {L : List (Nat × Nat)} (hL : fwOk L = true) {p : BitVec 64}
    (hf : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hn : ¬ fw c p) : ¬ FrOff c L p :=
  fun h ↦ hn ((fr_sound H hL h).2.2.2 hf)

/-- **A region apart from the frame and the callees' stack** holds none of `FrOff`'s bytes. -/
theorem fr_apart (H : OpPre c) {L : List (Nat × Nat)} (hL : fwOk L = true) {b : Region}
    (hnw : NoWrap b.1 b.2) (hF : Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2)
    (hT : Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ FrOff c L p := by
  intro h
  obtain ⟨⟨h1, h2⟩, -⟩ := fr_sound H hL h
  obtain ⟨hS, -, e8⟩ := nums H
  have hpb := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
  unfold Apart at hF hT
  have eF : (frameReg c.R).1.toNat = c.R.toNat - 8 := e8
  have eT : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [toNat_sub_of_le (by omega), e8]
  have e2 : (frameReg c.R).2 = 2808 := rfl
  rw [eF, e2] at hF
  rw [eT] at hT
  omega

/-- **`keccak_steps`' bytes** are none of `FrOff`'s: apart from the frame and the callees'
stack. -/
theorem fr_lanes (H : OpPre c) {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
    (P : LanesPre c la hk ks) {L : List (Nat × Nat)} (hL : fwOk L = true) {p : BitVec 64}
    (hp : InRange la 24 p ∨ InRegions (hk.block lanesBytes) p) : ¬ FrOff c L p := by
  rcases hp with hp | ⟨b, hb, hp⟩
  · exact fr_apart H hL P.noWrap (P.frame _ List.mem_cons_self) (P.stack _ List.mem_cons_self) hp
  · exact fr_apart H hL (P.live b hb).2.2 (P.frame b (List.mem_cons_of_mem _ hb))
      (P.stack b (List.mem_cons_of_mem _ hb)) hp

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
