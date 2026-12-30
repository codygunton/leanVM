module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the contract from the put

`spec_of_put`: `Spec` from the entry's three leaves (`abandon_pw`, `cov_at` then `cov_pw`,
`err1_at`), then `pw_next`, given the put from its entry `putE` (`PutOk`: `Segment`'s
`Machine::put(p, g^c)`, inlined at 1453, to the next hint).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (Out NoH fw kSum kHi kLt_eval)
open LeanVM.Parameters (ofK)

@[expose] public section

/-- **The put**, from its entry `putE` (1453): `put(p, g^c)` after `growPow`, at the next hint,
or a stop entry. -/
def PutOk [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr cell : Nat) : Prop :=
  ∀ g st, At2 k c.m0 8 (Out c) NoH putE (PWP c ptr cell) g st →
    Eventually ρ.tr (fun st' ↦
      (st'.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept
          ((growPow c.s (c.fp + cell)).2.put (c.fp + ptr) (ofK (growPow c.s (c.fp + cell)).1))
          st'.data) ∨ ρ.Stp st') st

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr cell : Nat}

/-- **`CellAddress`'s contract from the put's.** -/
theorem spec_of_put (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q ptr cell) (hput : PutOk ρ k c ptr cell) : Spec ρ k c ptr cell := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  obtain ⟨hfp, hcl, -⟩ := nums H hh
  have hLt := kLt_eval (env := E0 k c ptr cell) hg.fp hg.cell hfp hcl
  -- From the power on.
  have from_pw : ∀ g st, At2 k c.m0 8 (Out c) NoH pw (PW c ptr cell) g st →
      Eventually ρ.tr (fun st ↦
        (st.pc = Host.addrOf (k + 250) ∧ c.fp + cell < maxCells ∧ c.fp + ptr < maxCells ∧
          HandlerNext c (fw c) kept
            ((growPow c.s (c.fp + cell)).2.put (c.fp + ptr) (ofK (growPow c.s (c.fp + cell)).1))
            st.data) ∨
        (st.pc = Host.addrOf (k + 9716) ∧ maxCells ≤ c.fp + cell ∧
          ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rcx .rax FrameAddress.outOfMemoryTag) st.data) ∨
        (st.pc = Host.addrOf (k + 9593) ∧ c.fp + cell < maxCells ∧ maxCells ≤ c.fp + ptr ∧
          ErrOut c (fw c) kept (growPow c.s (c.fp + cell)).2
            (CellAddress.ErrIn c .rax .rbx FrameAddress.outOfMemoryTag) st.data) ∨
        ρ.Stp st) st := fun g st hW ↦ by
    have hcl' : c.fp + cell < maxCells := hW.p.2.2.1
    refine (pw_next hp hE H hh hW).bindR fun st' h ↦ ?_
    rcases h with ⟨g', hP⟩ | ⟨hpc, hge, hO⟩ | h
    · have hpl : c.fp + ptr < maxCells := hP.p.2
      exact (hput g' st' hP).monoR fun _ h ↦ h.elim (fun h ↦ .inl ⟨h.1, hcl', hpl, h.2⟩)
        (fun h ↦ .inr (.inr (.inr h)))
    · exact .done _ (.inr (.inr (.inl ⟨hpc, hcl', hge, hO⟩)))
    · exact .done _ (.inr (.inr (.inr h)))
  refine hp.walk hA (cut_rs hp (B := entry) rfl rfl hA.p.1 _) wEntry ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- the table does not cover `c`: the segment gives up
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (!(SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c ptr cell)) = true := hc.1
    have hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c ptr cell) = false := by
      simpa using h0
    exact from_pw _ _ (abandon_pw H hh hm hpc hc1 hc.2.1)
  · -- the product
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (!(SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c ptr cell)) = false := hc.1
    have hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c ptr cell) = true := by
      simpa using h0
    obtain ⟨hj, hk, hC⟩ := cov_at H hh hm hpc hc1 hc.2.1
    exact (cov_pw hp H hh hk hj hC).bindR fun st2 ⟨g2, h2⟩ ↦ from_pw _ _ h2
  · -- `c ≥ MAX_CELLS`: `ExecError::new`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval (E0 k c ptr cell) = false := hc.1
    rw [hLt] at h0
    have hge : maxCells ≤ c.fp + cell := by
      have := of_decide_eq_false h0
      unfold maxCells
      omega
    exact (err1_at hp hE H hh hm hpc).monoR fun _ h ↦ h.elim
      (fun h ↦ .inr (.inl ⟨h.1, hge, h.2⟩)) (fun h ↦ .inr (.inr (.inr h)))

end

#guard_axioms spec_of_put

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
