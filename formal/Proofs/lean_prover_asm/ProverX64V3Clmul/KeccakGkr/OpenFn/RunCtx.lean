module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunStep
public import ProverX64V3Clmul.KeccakGkr.OpenFn.CutState
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Heap

/-!
# The run and the frame of `open` (x86-64)

`OCall.dc c` is the dispatch kit's context for a call `c`: the frame of `840` bytes from `OCall.l c`, which is `16` below the body's RSP, so that region offset `o + 16` is the code's `o(%rsp)` (`of_eq`).

- `ORun.lst`: a state of the run with RSP at the frame's offset `r` is a state of the kit (`LSt`). The bytes that it keeps are all data memory but the stack's and the runtime's (`Keep`), and the blocks that the
  run holds are not special among them;
- `ORun.walk`: across a walk that writes the frame only.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The frame's base, `16` below the body's RSP. -/
def OCall.l (c : OCall) : BitVec 64 := c.of 0 - 16#64

/-- **The dispatch kit's context** of the call: the runtime, the dispatch's parameters, the frame, the callees' stack below it. -/
def OCall.dc [Kraken.Labels] (c : OCall) : DispCtx :=
  ⟨c.rt, ⟨c.X.T, c.X.p, c.X.wp, c.X.it, c.X.cell, c.X.w0, c.X.tbs, c.X.off⟩, c.l, c.lo, c.l.toNat - c.lo.toNat + 8⟩

/-- **The call's stack has `n` bytes for a callee**, below the frame and the pushed registers. -/
def Fits (c : OCall) (n : Nat) : Prop := n + 888 ≤ c.N

/-- **The bytes that a stretch keeps**: data memory, but the stack's and the runtime's. -/
def Keep [Kraken.Labels] (c : OCall) (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop := (d.get? q).isSome ∧ ¬σ.own q ∧ ¬openK.Stk c.dc q

end

public section

/-- A frame offset of the code is the kit's offset and `16`. -/
theorem of_eq (c : OCall) (o : Nat) : c.of o = c.l + BitVec.ofNat 64 (o + 16) := by
  unfold OCall.l OCall.of
  rw [BitVec.ofNat_add]
  bv_omega

variable [Kraken.Labels] {c : OCall}

/-- **The frame's place**: its base a multiple of `16`, `888` bytes below the entry's RSP. -/
theorem OEntry.l_ok (he : OEntry c) : c.l.toNat % 16 = 0 ∧ c.l.toNat + 888 = (rspOf c.m0).toNat := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  have h16 := he.rsp16
  have hl : c.l.toNat = (rspOf c.m0).toNat - 888 := by
    unfold OCall.l OCall.of
    generalize rspOf c.m0 = x at *
    bv_omega
  omega

/-- **The frame is the kit's**, with at least `4096` bytes for the callees. -/
theorem OEntry.frameOk (he : OEntry c) : FrameOk openK c.dc ∧ 4096 ≤ c.dc.S := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨l1, l3⟩ := he.l_ok
  have hS : c.dc.S = c.l.toNat - c.lo.toNat + 8 := rfl
  have hb : c.dc.base.toNat = c.l.toNat := rfl
  have hlo : c.dc.lo.toNat = c.lo.toNat := rfl
  have hK : openK.fsz = 840 := rfl
  exact ⟨⟨by omega, by omega, by omega, by rw [hK]; decide, by omega⟩, by omega⟩

/-- A callee's stack fits below the frame. -/
theorem OEntry.fits (he : OEntry c) {Si : Nat} (h : Fits c Si) : Si + 8 ≤ c.dc.S := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, l3⟩ := he.l_ok
  have hS : c.dc.S = c.l.toNat - c.lo.toNat + 8 := rfl
  unfold Fits at h
  omega

/-- The kit's stack is the call's, below the pushed registers. -/
theorem OEntry.stk_iff (he : OEntry c) {q : BitVec 64} : openK.Stk c.dc q ↔ c.lo.toNat ≤ q.toNat ∧ q.toNat < c.l.toNat + 840 := by
  rw [he.frameOk.1.stk_iff]
  exact Iff.rfl

theorem OEntry.stk_scratch (he : OEntry c) {q : BitVec 64} (hq : openK.Stk c.dc q) : scratch c.m0 c.N q := by
  rw [he.stk_iff] at hq
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, l3⟩ := he.l_ok
  exact (ProverX64V3Clmul.KeccakGkr.scratch_iff h1).mpr (by omega)

theorem OEntry.stk_ret (he : OEntry c) {q : BitVec 64} (hq : openK.Stk c.dc q) : scratchRet c.m0 c.N q := scratch_ret (he.stk_scratch hq)

variable {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

/-- **A state of the run is the kit's state**, RSP at the frame's offset `r`. -/
theorem ORun.lst (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {r : Nat} (hr : rspOf d = c.l + BitVec.ofNat 64 r) (hdf : d.df = false) :
    LSt c.dc r (Keep c σc d.dmem) [(0, 16)] d σc d where
  fr := he.frameOk.1
  off _ hq := hq.2.2
  rsp := hr
  df := hdf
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
  ⟨h.fr, h.off, h.rsp, h.df, h.stk, h.rt, h.keep, hlow, fun j hj ho ↦ h.frame j hj fun ab hab ↦ ho ab (by rw [List.mem_singleton.mp hab]; exact hlow), h.hole⟩

/-- **Across writes on the frame**: the run goes on. -/
theorem ORun.writeStk (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (openK.Stk c.dc)) :
    ORun c lines bl sp' pf' pv σc d' := h.write he hk hs fun _ hq ↦ .inl (he.stk_scratch hq)

/-- **Across a walk that writes the frame only.** -/
theorem ORun.walk (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {env : Env} {S : SState} (hm : Match env S d') (hwf : env.WFRo) (h0 : env.mem0 = d.dmem)
    (hb : env.regions[0]? = some (c.l, 840)) (hwi : writesIn [0] S = true) : ORun c lines bl sp' pf' pv σc d' :=
  h.writeStk he (h0 ▸ hm.kept_ro hwf) fun q hq ↦ by
    rw [get?_of_unwritten hm hwf hwi fun r hr b sz hb' hin ↦ ?_, h0]
    rw [List.mem_singleton] at hr; subst hr; rw [hb] at hb'; cases hb'
    exact hq (he.frameOk.1.frame_stk hin)

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.lst
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.walk
