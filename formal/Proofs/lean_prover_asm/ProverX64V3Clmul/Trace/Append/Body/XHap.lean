module

public import ProverX64V3Clmul.Trace.Append.Body.XReads

/-!
# Two claims of the `XOR` job on disjoint ranges do not race (x86-64)

`ClaimRunIn.dispatch`'s `hap`, for the `XOR` job (`xLayout C hv dp cp`), with `W = appendW` (the claims' tasks' rows) and the
trampoline's reads `R = L.Reads .drow` (`XReads`): a byte one claim writes is neither written nor read by a claim on a range apart
from it. Two tasks' rows are apart (`TaskRegions.disjoint` of the tasks over the consecutive ranges, from `XHead.rowsApart`), and
the reads are in no claim's rows (`XHead.readsApartW`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {md : MachineData}

/-- **`hap` for the `XOR` job**: claims on ranges apart do not race. -/
theorem XHead.hap (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) (T : Nat) :
    ∀ c c', ClaimOf T (xLayout C hv dp cp).n c → ClaimOf T (xLayout C hv dp cp).n c' → RangesApart c c' →
      ∀ q, appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n c q →
        ¬ appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n c' q ∧
          ¬ (xLayout C hv dp cp).Reads .drow q := by
  intro c c' _ _ hra q hw
  have ht := (rows_taskRegions (r.rowsApart h) (C.bytes .xor)).ranges (r.ctx h).hc.disjoint (xLayout C hv dp cp).n
  obtain ⟨t, h1, h2, htn, hr⟩ := hw
  refine ⟨fun ⟨t', h1', h2', htn', hr'⟩ ↦ ht.disjoint t t' htn htn' (fun e ↦ ?_) q hr hr', fun hR ↦ ?_⟩
  · subst e
    unfold RangesApart at hra
    omega
  · exact r.readsApartW h hR c ⟨t, h1, h2, htn, hr⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.hap
