module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the steps

- `entry_env`: what the entry's environment holds (the ghosts, the registers, memory);
- `abandon_next`: the entry walk's leaf to the next hint, `k < MAX_CELLS` and the table not
  covering `k`: the segment gives up (`movb $1, 264(%r10)`), the model's `gNote k`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

/-- The entry's environment. -/
abbrev E0 (k : Nat) (c : HCtx) (o : Nat) : Env := entry.envAt k (gE c o) c.m0

theorem E0_regions (H : HandlerPre c) :
    (E0 k c o).regions = [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, 8), (c.ga, 648),
      (addrOf spillLabel, 16)] := by
  have hg := gE_gh (o := o) H
  rw [regions_rs (k := k) (B := entry) rfl, hg.base, hg.sa, hg.q, hg.ga, hg.lk]

theorem E0_vars (H : HandlerPre c) :
    (E0 k c o).vars 30 = BitVec.ofNat 64 c.fp ∧ (E0 k c o).vars 33 = BitVec.ofNat 64 o ∧
      (E0 k c o).vars 34 = BitVec.ofNat 64 c.s.mem.g.strides.size := by
  have hg := gE_gh (o := o) H
  exact ⟨hg.fp, hg.o, hg.ns⟩

/-- The numbers the code tests: `fp`, the offset, the strides' count. -/
theorem nums (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) :
    c.fp < 2 ^ 32 ∧ o < 2 ^ 32 ∧ c.s.mem.g.strides.size < 2 ^ 64 := by
  refine ⟨H.locals.fpLt, ?_, ?_⟩
  · have := wordAt_lt hh; simpa using this
  · have := wordAt_lt H.on.held.gpow.1.2.2.1; simpa using this

/-- **The entry to the next hint**: `k < MAX_CELLS`, the table not covering `k`; the segment
gives up, `gNote k` in the model. -/
theorem abandon_next (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) {st' : MachineState}
    (hm : Match (E0 k c o) wEntry.S0 st'.data)
    (hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c o) = false)
    (hc2 : (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval (E0 k c o) = true) :
    c.fp + o < maxCells ∧ HandlerNext c (fw c) (c.s.gNote (c.fp + o)) st'.data := by
  obtain ⟨h30, h33, h34⟩ := E0_vars (k := k) H
  obtain ⟨hfp, ho, hns⟩ := nums H hh
  rw [kLt_eval h30 h33 hfp ho] at hc2
  have hk : c.fp + o < 268435456 := of_decide_eq_true hc2
  rw [cover_eval h30 h33 hfp ho hk h34 hns] at hc1
  have hnc : ¬ (c.fp + o) / 64 < c.s.mem.g.strides.size := of_decide_eq_false hc1
  have hcov : c.s.mem.g.covers (c.fp + o) = false := by
    cases h : c.s.mem.g.covers (c.fp + o)
    · rfl
    · exact absurd ((covers_iff _ _).1 h) hnc
  refine ⟨by unfold maxCells; omega, ?_⟩
  rw [gNote_uncovered hcov]
  obtain ⟨hrsp, hsv, hW, hf⟩ := ok_entryNext_leaf
  have hreg := E0_regions (k := k) (o := o) H
  have hwf : (E0 k c o).WFRo := entry_wf H (gE_gh H)
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  -- The walk wrote only the flag.
  have hlim : SameOutside c.m0.dmem st'.data.dmem (InRange (c.sa + 264#64) 1) := by
    refine (hm.sameOutside_within hwf hW).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [limAbandon, List.mem_singleton] at hq
    subst hq
    rw [hreg] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have e : (c.sa + 264#64).toNat = c.sa.toNat + 264 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 264) (by unfold NoWrap at hnwS; omega)
    have hnw1 : NoWrap (c.sa + 264#64) 1 := by
      unfold NoWrap at hnwS ⊢; rw [e]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw1, e]
    dsimp only at h1 h2
    omega
  have hseg : ∀ a, InRange (c.sa + 264#64) 1 a → InRange c.sa segBytes a := fun a ha ↦
    inRange_of_off (o := 264) (k := 1) hnwS (by decide) ha
  have hk' := hm.kept_ro hwf
  have hflag : st'.data.dmem.get? (c.sa + 264#64) = some 1 := by
    have hb := hm.bytesAt_write (r := 1) (o := 264) (n := 1) (v := .lit 1)
      (b := c.sa) (sz := 272) (by rw [hreg]; rfl) (by decide)
      (fun i hi ↦ by interval_cases i; exact hf)
    have := hb 0 (by simp)
    rw [show BitVec.ofNat 64 264 = 264#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] at this
    rw [this]
    simp only [List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero, Sym.eval]
    rfl
  have hsr : ∀ r, calleeSaved r = true → reg st'.data r = reg c.m0 r := fun r hr ↦ by
    have hm' : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      cases r <;> simp_all [calleeSaved]
    exact (hm.regs r _ (hsv r hm')).trans ((gE_fixed (o := o) H).regs r)
  refine ⟨⟨?_, hsr, ?_, fun p hp _ ↦ hlim p fun hq ↦ ?_⟩, c.σ, c.h, c.tb, ?_⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (E0 k c o).base 0 + BitVec.ofInt 64 8 = c.R
    rw [show (E0 k c o).base 0 = c.R - 8#64 by simp [Env.base, hreg]]
    exact BitVec.sub_add_cancel _ _
  · exact hm.df.trans H.on.df
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwS hnwF
      (H.frame.seg _ List.mem_cons_self).symm (hseg p hq) hp
  · refine SegStep.of_writes (X := InRange c.sa segBytes) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live hk' (hlim.mono fun a ha ↦ hseg a ha)
      (fun p hp ↦ .inl (.inl hp))
      (fun p hp ↦ H.on.held.notOwned p ⟨_, List.mem_cons_self, hp⟩)
      (fun l hl i hi hp ↦ H.on.held.got _ List.mem_cons_self l hl i hi hp)
      (H.on.held.abandon hk' hlim hflag) rfl

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
