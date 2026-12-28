module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body.Steps

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), the loop: one iteration

- `head_ens`: from the head, the bit `(n >> j) & 1`, the cell `t = bb + j`, the value at
  `192(%rsp)`, `ensure(t)` (`PutKit.ens_leaf`, to `ens`);
- `iter_run`: from the head, `put(bb + j, (n >> j) & 1)` done at `exit` (or a stop entry);
- `exit_next`: from `exit`, `j + 1`, to the head while `j + 1 < nbits`, else to the hint loop's
  next hint (250), the frame kept outside the iteration's writes (`IterOut`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (same_of_nil)
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body (cell_eval usedT_eval)
open ProverAsm.Model.Execute (maxCells wordOf)

@[expose] public section

/-- The frame bytes an iteration may change: a callee's return slot, the value at `192(%rsp)`. -/
def IterW (R : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (R - 8#64) 8 p ∨ InRange (R + 192#64) 24 p

/-- **After an iteration**, at `st`: RSP `R`, the direction flag clear, `put` done (a step from
the head), R15 kept, the frame kept outside `IterW`; at the head with `j + 1` in RBP while
`j + 1 < nbits`, else at the hint loop's next hint. -/
def IterOut [Host] (k : Nat) (X : PCtx) (nbits j : Nat) (st : MachineState) : Prop :=
  rspOf st.data = X.d.R ∧ st.data.df = false ∧
    Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st.data ∧
    reg st.data .r15 = reg X.d.m0 .r15 ∧
    (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
    ((j + 1 < nbits ∧ st.pc = Host.addrOf (k + 3579) ∧ reg st.data .rbp = BitVec.ofNat 64 (j + 1)) ∨
      (j + 1 = nbits ∧ st.pc = Host.addrOf (k + 250)))

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {nbits bb n j : Nat}

theorem LoopAt.bpre (H : HFrame X.d) (L : LoopAt X nbits bb n j) : BPre X where
  toHFrame := H
  ex := L.exOk
  tlt := by
    have := L.bbLt; have := L.jlt; rw [L.t]
    unfold maxCells at *; omega
  frIn := frIn_of H (by decide)
  osOk := by decide
  v1 := by rw [L.v]; exact (bitOf_lanes n j).2.1
  v2 := by rw [L.v]; exact (bitOf_lanes n j).2.2

/-- **The bit and the cell; `ensure(t)`**: from the head to `ens`, the word
`wordOf ((n >> j) & 1)` at `192(%rsp)`, `used` stored. -/
theorem head_ens (hp : On ρ k X.d) (H : BPre X) (L : LoopAt X nbits bb n j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH head (PH X) g st) :
    Eventually ρ.tr (AtP k X ens (PN X fr)) st := by
  obtain ⟨hg, -, -⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 81 := by have := L.jlt; have := L.nb; omega
  have hc : X.t < 2 ^ 28 := H.tlt
  have htj : X.t = bb + j := L.t
  refine hp.walk hA (run_cut hp hA.p) wH ⟨trivial, trivial⟩ ⟨fun st' hl' ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl'
  -- The new ghosts: the bit's word's lanes, the cell, `used`.
  have e : ∀ i, gOf (σE wH.S0) (head.envAt k g st.data) i =
      (sv [(30, bitT), (31, .lit 0), (32, .lit 0), (33, cellT), (47, usedT)] i).eval
        (head.envAt k g st.data) := fun i ↦ by rw [gOf, ok_E_vals]
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have h30 : gOf (σE wH.S0) (head.envAt k g st.data) 30 = X.v.c0.lane.toBitVec := by
    rw [e]
    simp only [sv, List.lookup, show (30 == 30) = true from rfl, Option.getD_some, bitT]
    rw [bitE_eval hl.j hl.n0 hl.n1 L.nlt (by omega), L.v]
    apply BitVec.eq_of_toNat_eq
    rw [show (wordOf (n >>> j &&& 1 : Nat)).c0.lane.toBitVec.toNat =
      (wordOf (n >>> j &&& 1 : Nat)).c0.lane.toNat from rfl, (bitOf_lanes n j).1,
      FrameAddress.toNat_ofNat_lt (by
        have : n >>> j &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
        omega)]
  have h31 : gOf (σE wH.S0) (head.envAt k g st.data) 31 = X.v.c1.lane.toBitVec := by
    rw [e]; apply BitVec.eq_of_toNat_eq; rw [show X.v.c1.lane.toBitVec.toNat = X.v.c1.lane.toNat
      from rfl, H.v1]; rfl
  have h32 : gOf (σE wH.S0) (head.envAt k g st.data) 32 = X.v.c2.lane.toBitVec := by
    rw [e]; apply BitVec.eq_of_toNat_eq; rw [show X.v.c2.lane.toBitVec.toNat = X.v.c2.lane.toNat
      from rfl, H.v2]; rfl
  have h33 : gOf (σE wH.S0) (head.envAt k g st.data) 33 = BitVec.ofNat 64 X.t := by
    rw [e, htj]; exact cell_eval hl.bb hl.j
  have h47 : gOf (σE wH.S0) (head.envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    rw [e, htj]; exact usedT_eval hl.bb hl.j hg.used (by omega) hu
  have hg' : Gh X (gOf (σE wH.S0) (head.envAt k g st.data)) := by
    refine hg.of_eq (fun i hi ↦ ?_) H.ex
    by_cases h3 : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33
    · rcases h3 with rfl | rfl | rfl | rfl
      · exact h30.trans hg.v0.symm
      · exact h31.trans hg.v1.symm
      · exact h32.trans hg.v2.symm
      · exact h33.trans hg.t.symm
    · have h47' : i ≠ 47 := by
        rcases (show i ∈ keptGh ∨ 50 ≤ i from hi) with hi | hi
        · intro h; subst h; simp [keptGh] at hi
        · omega
      rw [e]
      simp only [sv, List.lookup, beq_eq_false_iff_ne.2 (show i ≠ 30 by omega),
        beq_eq_false_iff_ne.2 (show i ≠ 31 by omega), beq_eq_false_iff_ne.2 (show i ≠ 32 by omega),
        beq_eq_false_iff_ne.2 (show i ≠ 33 by omega), beq_eq_false_iff_ne.2 h47', Option.getD_none]
      rfl
  exact .done _ (ens_leaf H.toLPre (A := head) (B := ens) (limF := [(0, 200, 224)]) rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl
    (by simp [ens, mkCut, usedW]) hA id ok_HE.1 ok_HE.2 (by decide) hg' h47 hm hpc)

/-- **One iteration's `put`**: from the head, `put` done at `exit`, or a stop entry. -/
theorem iter_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE ρ X.d.rt X.d.S) (H : HFrame X.d) (L : LoopAt X nbits bb n j) :
    Eventually ρ.tr (fun st ↦ AtP k X exit (PX X fr) st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + 3579)⟩ :=
  have B := L.bpre H
  (head_ens hp B L (head_at H L)).bindR fun _ hN ↦ put_run hp hO hG hSp B hN

/-- The frame's bounds: `R` at least 8, the frame's 2800 bytes from it not wrapping. -/
theorem frame_num (H : HFrame X.d) : 8 ≤ X.d.R.toNat ∧ X.d.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnw : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

/-- **From `exit`**: `j + 1`, to the head or the hint loop's next hint (`IterOut`). -/
theorem exit_next (hp : On ρ k X.d) (H : BPre X) (L : LoopAt X nbits bb n j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH exit (PX X fr) g st) :
    Eventually ρ.tr (IterOut k X nbits j) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 81 := by have := L.jlt; have := L.nb; omega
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
      rcases hq with rfl | rfl | rfl <;>
        simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
        dsimp only at hq1 hq2 <;> (try rw [e8] at hq1 hq2)
      · exact hn (.inl ((ProverX64V3Clmul.Runtime.inRange_iff
          (by rw [e8]; omega)).2 ⟨by rw [e8]; omega, by rw [e8]; omega⟩))
      · exact hn (.inr (hR 192 24 (by decide) (by decide) (by omega) (by omega)))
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
  obtain ⟨hnil, hrsp, hrbp, hr15⟩ := ok_X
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
        reg st'.data .rbp = BitVec.ofNat 64 (j + 1) := by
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
    · show st'.data.regs.get64 .rbp = _
      rw [hm.regs .rbp _ hrbp]
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [hl.j]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add]
  refine hp.walk hA (run_cut hp hA.p) wX ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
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

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body
