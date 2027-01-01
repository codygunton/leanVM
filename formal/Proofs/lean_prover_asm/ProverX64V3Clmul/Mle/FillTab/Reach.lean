module

public import ProverX64V3Clmul.Mle.FillTab.Inline
public import Elf.X64.LibStep

/-!
# `fill_eq_table` reaches its dispatch site

`reach_site`: with 17 scalars, two threads and room for the two tables, a run from the entry comes to the pool's path (directive 159, `AtDisp`). 17 is the least number: with 16 there is one task, and the function makes it
itself. The run uses the contracts of `malloc` with room and of `__tls_get_addr`, and none of `drain`'s.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open ProverX64V3Clmul.Pool.FillEq ProverX64V3Clmul.Pool
open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.MultilinearFillEqTable

public section

variable [Host] {k kf : Nat} {rt0 rt1 rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **From the entry to the site**, in some run: with 17 scalars and two threads, where `malloc` has room for both tables. -/
theorem reach_site (hp : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k) (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    (W1 : ∀ σ d, rt0.Inv σ d → rt1.Inv σ d) (W2 : ∀ σ d, rt1.Inv σ d → rt.Inv σ d) (hm1 : MallocR rt0 rt1 False Sc 24576) (hm2 : MallocR rt1 rt False Sc (24 * 2 ^ (r.length - 10)))
    (htls : TlsGetAddrSpec rt Sc X.tb) (hplt : PltJmp "__tls_get_addr") (hpre : FillTabPre rt0 S Sc σ X lines r m0) (hn : r.length = 17) (hT : X.T = 2) :
    ∃ (st : MachineState) (σc : RtState) (linesc : Nat → BitVec 64 × Nat) (lo hi : BitVec 64) (R : Nat) (dz : DataMem), AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz st := by
  have hpre1 := hpre.weak W1
  have hpre2 := hpre1.weak W2
  have hfew : FewThreads X.T := by unfold FewThreads; omega
  refine LibStep.run_live (headR hp hpF hpre (fun h ↦ absurd h (by omega)) fun _ st h ↦ low_specR W1 (fun h ↦ h.elim) hp hpF hm1 hpre h fun st σc lo h ↦
    high_specR W2 (fun h ↦ h.elim) hp hm2 hpre1 (fun S' σ' lines' r' hl m hm ↦ headR hp hpF hm (fun _ _ h ↦ .inl h) fun h ↦ absurd h (by omega)) h fun st σc linesc hi h ↦
      rows_specR (fun h ↦ (h hfew).elim) hp htls hplt hpre2 h fun st σc linesc R ⟨T, hT', hR⟩ h ↦
        task_specR hp hpre2 h (fun st' h ↦ ?_) fun st' _ _ h ↦ .done _ ⟨σc, linesc, lo, hi, R, _, h⟩)
  subst hT'
  rw [hT, hn] at hR
  have hR : R = 64 := hR.trans (by decide)
  subst hR
  have : (layout m0 lo hi 64 r).tasks = 2 := by
    simp only [FillLayout.tasks, FillLayout.width, layout, hn]
    decide
  omega

end

#guard_axioms reach_site

end ProverX64V3Clmul.Mle.FillTab
