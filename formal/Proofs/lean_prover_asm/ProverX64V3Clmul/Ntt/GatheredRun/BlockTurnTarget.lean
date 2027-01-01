import ProverX64V3Clmul.Ntt.GatheredRun.BlockTurn
import ProverAsm.Runtime.RunData
import ProverAsm.Heavy

/-!
# C4.05's target against `loop_run`

`Deployment.C4.Target.C405` is a claim's loops at the runtime `D.rt`. `ProverX64V3Clmul.Ntt.GatheredRun.loop_run` is the
same at `D.rt.loose`, and `c405` gives the library's fixed bytes back. No text was fixed in advance for this row.
-/

namespace Deployment.C4.Target
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun

/-- C4.05 — the loops of a claim of `GatheredPass::run`'s closure. The text was not fixed in advance: it repeats the
landed statement.
Scope: "The checked gathered loop under its entry and layer contracts. It does not prove the actual transform driver or
sink."
Covered: the statement is a claim's loops, from directive 941 to 1516, under the claim's entry facts and the layer calls'
contracts (`LoopCalls`).

1 January 2027: the words are unchanged. `loop_run` now runs at `D.rt.loose`, the runtime with no fixed byte of the library, as a claim
knows its own bytes only; `run_data` gives the fixed bytes back, which are in place at `st` and which the claim does not write. -/
def C405 [Host] : Prop :=
  ∀ {k N : Nat}, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k → LoopCalls k N →
    ∀ {D : Disp} {y : GJob} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat} {len : Nat}
      {st : MachineState}, Site D y → GrowOk D y → LaneOk y → D.job.tasks = y.gp.step / 8 →
      D.rt.budget + N ≤ D.S → (∀ st, AtStop st → D.stop st) → ClaimOf D.T D.job.tasks c →
      Still D y c m0 st.data.dmem → y.need ≤ 8 * len → AtOctet k y m0 (cellOf D c) line len 0 st →
      γ.tok c.worker = lineTok line → GhostOk D.rt D.T γ st.data.dmem → Solid D γ st.data.dmem →
      (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
      Eventually (RunStepIn Host.exe D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
        (fun s => D.stop s ∨ AtDone k D y c m0 γ line st.data.dmem s) st

/-- **The loops of a claim**, in the row's target. -/
theorem c405 [Host] : Deployment.C4.Target.C405 := by
  intro k N hk hC D y c m0 γ line len st h hG hL htk hN hstop hco S hen O ht hg hpl hh
  refine run_data (loop_run hk hC h hG hL htk hN hstop hco S hen O ht hg hpl hh) (.of_inv hg.1.1 fun q hq ↦ ?_)
  have hw : jWr D True y.W c m0 γ q → ¬ γ.rt.own q := fun hq ↦ (foot_facts h.ok (h.footOk hG hh) hco S.stk hg hpl hq).2.2.1
  rcases hq with (hq | hq | hq) | hq
  · -- what every claim reads
    obtain ⟨-, h1, h2, -⟩ := h.bytes q (.inl hq)
    exact (hpl q h1 h2).2.1
  · -- the worker's id
    have hl : D.Local q := .inr (.inl (.inr ⟨hq.1, c.worker, hco.2.2, hq.2⟩))
    exact (hpl q (h.ok.loc q hl).2 fun hr ↦ h.ok.loc_src hl (src_iff.2 hr)).2.1
  · exact hw hq
  · exact hw hq

#guard_axioms C405
#guard_axioms c405

end Deployment.C4.Target
