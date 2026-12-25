module

public import ProverX64V3Clmul.Pool.PlanJob.Back
public import ProverX64V3Clmul.Execute.ExecOnce.Steps7
public import ProverX64V3Clmul.Execute.ExecOnce.Glue2
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from `Plan::new`'s dispatch into the parts' loop (to 492)

`eo_lp79` joins `eo_post` (to 381), `post_p451` (`hint_streams`' buffer, to 451) and `p451_lp79` (the first part):
from the dispatch's head `tlsC`, the run stops, or reaches the parts' drop with no part (893), or the loop's head on
the first part (492). The ghosts below 53 stay `postG g`, `g` those at `tlsC`; the memory fact stays `EoAft`.

`hcnt` (fewer than `2^32` hints) comes from `Compiled.Good.count`, as for `hmFold_fits`.
-/

namespace ProverX64V3Clmul.Pool.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

public section

/-- The slots' block is one of the function's. -/
theorem slots_eoBlk {hs : List (Nat × List RHint)} {g : Nat → BitVec 64} {bl : List Region} {ph : Nat → PartHdr}
    (h0 : eoTasks hs ≠ 0) : (g 48, 56 * eoTasks hs) ∈ eoBlk hs g bl ph := by
  have h : (g 48, 56 * eoTasks hs) ∈ chBlk (eoTasks hs) g := by
    unfold chBlk
    rw [ite_eq_right h0]
    exact List.mem_singleton_self _
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat} {tb : BitVec 64} {X : DispPool} {g : Nat → BitVec 64} {st : MachineState} {hp : Nat → BitVec 64}

/-- **`Plan::new`'s dispatch from `tlsC`, into the parts' loop**: a stop; no part, at the drop (893); or the loop's
head on the first part (492). -/
theorem eo_lp79 (hpl : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hl : EoLabRo c)
    (hit : TlsIt X tb) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) {tb0 cell0 : BitVec 64} {off0 : Nat} (hC : Contracts c.rt Sw tb0 cell0 off0)
    (hcl : PlanClaimSpec c.rt Si) (hdr : PlanDrainSpec c.rt Sd X.T X.tbs X.off X.cell)
    (hH : EoHints c nc hs ctrl N hp) (hro : EoPlanRo c) (hsite : EoPoolSiteRt k c X nc hs ctrl N tb hp)
    (hmal : MallocSpec c.rt c.S) (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    ∃ lines bl, TabBlk nc g bl ∧
      Eventually (step1 Host.exe) (fun st' ↦ (AtStop st' ∨ AtAllocFailure st') ∨ ∃ ph,
        HeldM c (eoBlk hs g bl ph) (EoAft c nc hs ctrl N hp g ph) ∧
          ((∃ g', AtD k c (eoDispMem X lines st.data.dmem) c893
              (PNone c (postG g) (eoBlk hs g bl ph) (EoAft c nc hs ctrl N hp g ph)
                (hmFold nc hs hs.length).2.2 (eoTasks hs)) g' st') ∨
            ∃ g', AtD k c (eoDispMem X lines st.data.dmem) lp79
              (PLp0 c (postG g) (eoBlk hs g bl ph) (EoAft c nc hs ctrl N hp g ph)
                (hmFold nc hs hs.length).2.2 (eoTasks hs)) g' st')) st := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have h43 : postG g 43 = BitVec.ofNat 64 (hmFold nc hs hs.length).2.2 :=
    (postG_of g (by decide) (by decide)).trans hP.g43
  have h48 : postG g 48 = g 48 := postG_of g (by decide) (by decide)
  have h49 : postG g 49 = BitVec.ofNat 64 (eoTasks hs) := (postG_of g (by decide) (by decide)).trans hP.g49
  have hT64 : eoTasks hs < 2 ^ 64 := by
    have := he2.hLt
    show (hs.length + 1023) / 1024 < 2 ^ 64
    omega
  obtain ⟨lines, bl, hT, hrun⟩ := eo_post hpl he he2 hl hit hSd hSi hSw hC hcl hdr hH hro hsite hA
  refine ⟨lines, bl, hT, hrun.bind fun _ h ↦ h.elim (fun h1 ↦ .done _ (.inl (.inl h1))) fun ⟨ph, hM, h1⟩ ↦ ?_⟩
  refine (post_p451 hpl he hl.toEoLabs hmal h43 (hmFold_fits hcnt) hM h1).bind fun _ h2 ↦
    h2.elim (fun ⟨_, h3⟩ ↦ ?_) fun h3 ↦ .done _ (.inl (.inr h3))
  refine (p451_lp79 hpl he hl.toEoLabs h49 hT64 (fun h0 ↦ ?_) hM (fun d hd h0 ↦ ?_) h3).mono fun _ h4 ↦
    .inr ⟨ph, hM, h4⟩
  · rw [h48]
    exact slots_eoBlk h0
  · rw [h48]
    exact hd.cap h0

#guard_axioms eo_lp79

end

end ProverX64V3Clmul.Pool.PlanJob
