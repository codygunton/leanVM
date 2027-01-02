module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunStep
public import ProverX64V3Clmul.KeccakGkr.Rows.Layer
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Heap

/-!
# The run and the frame of `prove_layer` (x86-64)

`LCall.dc c` is the dispatch kit's context for a call `c`: the frame of `74480` bytes from `LCall.l c`, which is `16` below the body's RSP, so that region offset `o + 16` is the code's `o(%rsp)` (`lf_eq`).

- `LRun.lst`: a state of the run with RSP at the frame's offset `r` is a state of the kit (`LSt`). The bytes that it keeps are all data memory but the stack's and the runtime's (`Keep`), and the blocks that the
  run holds are not special among them;
- `LRun.walk`: across a walk that writes the frame only.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.Rows (lf)

@[expose] public section

/-- The frame's base, `16` below the body's RSP. -/
def LCall.l (c : LCall) : BitVec 64 := lf c.m0 0 - 16#64

/-- **The dispatch kit's context** of the call: the runtime, the dispatch's parameters, the frame, the callees' stack below it. -/
def LCall.dc [Kraken.Labels] (c : LCall) : DispCtx :=
  ⟨c.rt, ⟨c.X.T, c.X.p, c.X.wp, c.X.it, c.X.cell, c.X.w0, c.X.tbs, c.X.off⟩, c.l, c.lo, c.l.toNat - c.lo.toNat + 8⟩

/-- **The call's stack has `n` bytes for a callee**, below the frame, the pushed registers and the alignment. -/
def Fits (c : LCall) (n : Nat) : Prop := n + 74552 ≤ c.N

/-- **The bytes that a stretch keeps**: data memory, but the stack's and the runtime's. -/
def Keep [Kraken.Labels] (c : LCall) (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop := (d.get? q).isSome ∧ ¬σ.own q ∧ ¬skipK.Stk c.dc q

end

public section

/-- Rounding down to a multiple of `32`. -/
theorem and_neg32 (x : BitVec 64) : (x &&& BitVec.ofInt 64 (-32)).toNat = x.toNat - x.toNat % 32 := by
  have hx := x.isLt
  have e1 : x.toNat - x.toNat % 32 = (x.toNat >>> 5) <<< 5 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (BitVec.ofInt 64 (-32)).toNat = (2 ^ 59 - 1) <<< 5 := by decide
  rw [BitVec.toNat_and, e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h5 : 5 ≤ i
  · by_cases h64 : i < 64
    · simp [h5, show i - 5 < 59 by omega, show 5 + (i - 5) = i by omega]
    · have : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h5, this, show ¬ i - 5 < 59 by omega, show 5 + (i - 5) = i by omega]
  · simp [h5]

/-- A frame offset of the code is the kit's offset and `16`. -/
theorem lf_eq (c : LCall) (o : Nat) : lf c.m0 o = c.l + BitVec.ofNat 64 (o + 16) := by
  unfold LCall.l lf
  rw [BitVec.ofNat_add]
  bv_omega

variable [Kraken.Labels] {c : LCall}

/-- **The frame's place**: its base a multiple of `16`, its `74480` bytes `56` or `72` below the entry's RSP. -/
theorem LEntry.l_ok (he : LEntry c) : c.l.toNat % 16 = 0 ∧ (c.l.toNat + 16) % 32 = 0 ∧ c.l.toNat + 74536 ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat ≤ c.l.toNat + 74552 := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  have h16 := he.rsp16
  have hb : (rspOf c.m0 - 48#64).toNat = (rspOf c.m0).toNat - 48 := h4
  have ha := and_neg32 (rspOf c.m0 - 48#64)
  have hl : c.l.toNat = ((rspOf c.m0 - 48#64) &&& BitVec.ofInt 64 (-32)).toNat - 74480 := by
    unfold LCall.l lf
    have h : 74480 ≤ ((rspOf c.m0 - 48#64) &&& BitVec.ofInt 64 (-32)).toNat := by omega
    generalize (rspOf c.m0 - 48#64) &&& BitVec.ofInt 64 (-32) = x at h ⊢
    bv_omega
  omega

/-- **The frame is the kit's**, with at least `32768` bytes for the callees. -/
theorem LEntry.frameOk (he : LEntry c) : FrameOk skipK c.dc ∧ 32768 ≤ c.dc.S := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨l1, -, l3, l4⟩ := he.l_ok
  have hS : c.dc.S = c.l.toNat - c.lo.toNat + 8 := rfl
  have hb : c.dc.base.toNat = c.l.toNat := rfl
  have hlo : c.dc.lo.toNat = c.lo.toNat := rfl
  have hK : skipK.fsz = 74480 := rfl
  exact ⟨⟨by omega, by omega, by omega, by rw [hK]; decide, by omega⟩, by omega⟩

/-- A callee's stack fits below the frame. -/
theorem LEntry.fits (he : LEntry c) {Si : Nat} (h : Fits c Si) : Si + 8 ≤ c.dc.S := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, -, l3, l4⟩ := he.l_ok
  have hS : c.dc.S = c.l.toNat - c.lo.toNat + 8 := rfl
  unfold Fits at h
  omega

/-- The kit's stack is the call's, below the pushed registers. -/
theorem LEntry.stk_iff (he : LEntry c) {q : BitVec 64} : skipK.Stk c.dc q ↔ c.lo.toNat ≤ q.toNat ∧ q.toNat < c.l.toNat + 74480 := by
  rw [he.frameOk.1.stk_iff]
  exact Iff.rfl

theorem LEntry.stk_scratch (he : LEntry c) {q : BitVec 64} (hq : skipK.Stk c.dc q) : scratch c.m0 c.N q := by
  rw [he.stk_iff] at hq
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, -, l3, -⟩ := he.l_ok
  exact (ProverX64V3Clmul.KeccakGkr.scratch_iff h1).mpr (by omega)

theorem LEntry.stk_ret (he : LEntry c) {q : BitVec 64} (hq : skipK.Stk c.dc q) : scratchRet c.m0 c.N q := scratch_ret (he.stk_scratch hq)

variable {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

/-- **A state of the run is the kit's state**, RSP at the frame's offset `r`. -/
theorem LRun.lst (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {r : Nat} (hr : rspOf d = c.l + BitVec.ofNat 64 r) (hdf : d.df = false) :
    LSt c.dc r (Keep c σc d.dmem) [(0, 16)] d σc d where
  fr := he.frameOk.1
  off _ hq := hq.2.2
  rsp := hr
  df := hdf
  rbp := rfl
  stk q hq := by
    have hs := he.stk_ret hq
    refine ⟨h.stackMapped he hs, fun ho ↦ h.fix_off he (.inl hs) (.inl ho), fun l hl i hi hin ↦ ?_⟩
    have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
    exact he.rt.2.2.2.2.2 l hl i hi (by rw [e]; exact hs)
  rt := h.frame.rtAt
  keep q hq := ⟨rfl, hq.1, hq.2.1⟩
  low := List.mem_singleton_self _
  frame _ _ _ := rfl
  hole := .refl d

/-- A state that starts from its own memory, with more ranges. -/
theorem LSt.more {dc : DispCtx} {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 m : MachineData} {σ : RtState}
    (h : LSt dc r X [(0, 16)] m0 σ m) (hlow : (0, 16) ∈ dr) : LSt dc r X dr m0 σ m :=
  ⟨h.fr, h.off, h.rsp, h.df, h.rbp, h.stk, h.rt, h.keep, hlow, fun j hj ho ↦ h.frame j hj fun ab hab ↦ ho ab (by rw [List.mem_singleton.mp hab]; exact hlow), h.hole⟩

/-- **Across writes on the frame**: the run goes on. -/
theorem LRun.writeStk (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (skipK.Stk c.dc)) :
    LRun c lines bl sp' pf' pv σc d' := h.write he hk hs fun _ hq ↦ .inl (he.stk_scratch hq)

/-- **Across a walk that writes the frame only.** -/
theorem LRun.walk (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {env : Env} {S : SState} (hm : Match env S d') (hwf : env.WFRo) (h0 : env.mem0 = d.dmem)
    (hb : env.regions[0]? = some (c.l, 74480)) (hwi : writesIn [0] S = true) : LRun c lines bl sp' pf' pv σc d' :=
  h.writeStk he (h0 ▸ hm.kept_ro hwf) fun q hq ↦ by
    rw [get?_of_unwritten hm hwf hwi fun r hr b sz hb' hin ↦ ?_, h0]
    rw [List.mem_singleton] at hr; subst hr; rw [hb] at hb'; cases hb'
    exact hq (he.frameOk.1.frame_stk hin)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.lst
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.walk
