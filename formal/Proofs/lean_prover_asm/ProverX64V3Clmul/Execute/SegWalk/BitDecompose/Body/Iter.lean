module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsL

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: one iteration

`iter_run`: from the head, `put(bb + j, word_bit(w, j))` done at `exit` (or a stop entry);
`exit_next`: from `exit`, `j + 1`, to the head while `j + 1 < nbits`, else to the hint loop's next
hint (250), the frame kept outside the iteration's writes (`IterOut`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (same_of_nil)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

/-- The frame bytes an iteration may change: a callee's return slot, the value's copy at
`192(%rsp)`, the value at `528`. -/
def IterW (R : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (R - 8#64) 8 p ∨ InRange (R + 192#64) 24 p ∨ InRange (R + 528#64) 24 p

/-- **After an iteration**, at `st`: RSP `R`, the direction flag clear, `put` done (a step from
the head), R15 kept, the frame kept outside `IterW`; at the head with `j + 1` in R13 while
`j + 1 < nbits`, else at the hint loop's next hint. -/
def IterOut [Host] (k : Nat) (X : PCtx) (nbits j : Nat) (st : MachineState) : Prop :=
  rspOf st.data = X.d.R ∧ st.data.df = false ∧
    Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st.data ∧
    reg st.data .r15 = reg X.d.m0 .r15 ∧
    (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
    ((j + 1 < nbits ∧ st.pc = Host.addrOf (k + 2953) ∧ reg st.data .r13 = BitVec.ofNat 64 (j + 1)) ∨
      (j + 1 = nbits ∧ st.pc = Host.addrOf (k + 250)))

end

public section

variable [Host] {k : Nat} {X : PCtx} {nbits bb : Nat} {w : E} {j : Nat}

/-- **One iteration's `put`**: from the head, `put` done at `exit`, or a stop entry. -/
theorem iter_run (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadSpec X.d.rt X.d.S) (H : HFrame X.d) (L : LoopAt X nbits bb w j) :
    Eventually (step1 Host.exe) (fun st ↦ AtP k X exit (PX X fr) st ∨ AtStop st)
      ⟨X.d.m0, Host.addrOf (k + 2953)⟩ := by
  have B := L.bpre H
  have fromCell : ∀ st, AtP k X cell (PC X fr) st →
      Eventually (step1 Host.exe) (fun st ↦ AtP k X exit (PX X fr) st ∨ AtStop st) st :=
    fun _ ⟨_, hC⟩ ↦ (cell_next hp B hC).bind fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hp hG B hT).bind fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ linked_next hp hSp B hL) fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  refine (head_lane hp B L (head_at H L)).bind fun _ ⟨_, hLn⟩ ↦
    (lane_ens hp B L hLn).bind fun _ ⟨_, hN⟩ ↦ (ens_next hp hO B hN).bind fun st h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hp B hP).bind fromCell
  · exact fromCell st h
  · exact .done _ (.inr h)

/-- The frame's bounds: `R` at least 8, the frame's 2800 bytes from it not wrapping. -/
theorem frame_num (H : HFrame X.d) : 8 ≤ X.d.R.toNat ∧ X.d.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnw : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

/-- **From `exit`**: `j + 1`, to the head or the hint loop's next hint (`IterOut`). -/
theorem exit_next (hp : Placed code k) (H : BPre X) (L : LoopAt X nbits bb w j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH exit (PX X fr) g st) :
    Eventually (step1 Host.exe) (IterOut k X nbits j) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 192 := by have := L.jlt; have := L.nb; omega
  have hreg := regions_eq (k := k) (B := exit) (rest := []) rfl hg (d := st.data)
  have hb0 : (exit.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hN := frame_num H.toHFrame
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- The frame at `exit`, outside the iteration's writes, as at the head.
  have hkeep : ∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p := by
    intro p hp hn
    have hpF : X.d.R.toNat - 8 ≤ p.toNat ∧ p.toNat < X.d.R.toNat - 8 + 2808 := by
      have := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
      rw [show (frameReg X.d.R).1 = X.d.R - 8#64 from rfl, e8] at this
      exact this
    have hR : ∀ (o n : Nat), o + n ≤ 2800 → 0 < n → X.d.R.toNat + o ≤ p.toNat →
        p.toNat < X.d.R.toNat + o + n → InRange (X.d.R + BitVec.ofNat 64 o) n p := fun o n h1 h2 h3 h4 ↦ by
      have e : (X.d.R + BitVec.ofNat 64 o).toNat = X.d.R.toNat + o :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
      exact ⟨h3, h4⟩
    refine hA.frame p fun h ↦ ?_
    rcases h with ⟨q, hq, b, sz, hb, hq1, hq2⟩ | h | h | h
    · rw [hreg] at hb
      simp only [exit, mkCut, dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
        dsimp only at hq1 hq2 <;> (try rw [e8] at hq1 hq2)
      · exact hn (.inl ((ProverX64V3Clmul.Runtime.inRange_iff
          (by rw [e8]; omega)).2 ⟨by rw [e8]; omega, by rw [e8]; omega⟩))
      · exact hn (.inr (.inl (hR 192 24 (by decide) (by decide) (by omega) (by omega))))
      · exact hn (.inr (.inr (hR 528 24 (by decide) (by decide) (by omega) (by omega))))
      · have hap : Apart (X.d.R - 8#64) 2808 X.d.sa 272 := H.frame.seg _ List.mem_cons_self
        unfold Apart at hap
        rw [e8] at hap
        omega
    · exact h
    · obtain ⟨i, hi, hpi⟩ := addr_of_range (b := X.d.R - 8#64) (n := 2808) (a := p)
        (by rw [e8]; omega) (by rw [e8]; omega)
      rw [hpi] at h
      exact FrameAddress.out_frame H.toHFrame i hi h
    · have hm : (X.d.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
  obtain ⟨hnil, hrsp, hr13, hr15⟩ := ok_X
  have eC : (SBool.cmp .eq .W64 (.var 51) (.bin .add .W64 (.var 50) (.lit 1))).eval
      (exit.envAt k g st.data) = decide (nbits = j + 1) := by
    show CmpOp.apply .eq .W64 (g 51) (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1)) = _
    rw [hl.nbits, hl.j]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add, Arith.Put.eq64 (by have := L.nb; omega) (by omega)]
  have leaf : ∀ st' : MachineState, Match (exit.envAt k g st.data) wX.S0 st'.data →
      rspOf st'.data = X.d.R ∧ st'.data.df = false ∧
        Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data ∧
        reg st'.data .r15 = reg X.d.m0 .r15 ∧
        (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
          st'.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
        reg st'.data .r13 = BitVec.ofNat 64 (j + 1) := by
    intro st' hm
    have hsame := same_of_nil hA.wf hm hnil
    refine ⟨?_, hm.df.trans hdf, stepped_keep H.toHFrame hst
      (cut_rsp (B := exit) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf) hsame
      (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 fun _ h ↦ h, ?_,
      fun p hp hn ↦ (hsame p).trans (hkeep p hp hn), ?_⟩
    · show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp]
      show (exit.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
      rw [hb0]
      exact BitVec.sub_add_cancel _ _
    · show st'.data.regs.get64 .r15 = _
      rw [hm.regs .r15 _ hr15]
      exact hA.fixed.regs .r15
    · show st'.data.regs.get64 .r13 = _
      rw [hm.regs .r13 _ hr13]
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [hl.j]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add]
  refine hA.walk hp wX ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩
  · have h : (SBool.cmp .eq .W64 (.var 51) (.bin .add .W64 (.var 50) (.lit 1))).eval
        (exit.envAt k g st.data) = true := hcd.1
    rw [eC] at h
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := leaf st' hm
    exact .done _ ⟨a1, a2, a3, a4, a5, .inr ⟨(of_decide_eq_true h).symm, hpc⟩⟩
  · have h : (SBool.cmp .eq .W64 (.var 51) (.bin .add .W64 (.var 50) (.lit 1))).eval
        (exit.envAt k g st.data) = false := hcd.1
    rw [eC] at h
    have hne : nbits ≠ j + 1 := of_decide_eq_false h
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := leaf st' hm
    exact .done _ ⟨a1, a2, a3, a4, a5, .inl ⟨by have := L.jlt; omega, hpc, a6⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
