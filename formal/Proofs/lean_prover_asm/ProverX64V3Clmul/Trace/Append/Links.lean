module

public import ProverX64V3Clmul.Trace.Append.Link

/-!
# `RowSet::append`: from a table's join to the next table's dispatch (x86-64)

- `link_next`: from a table's join's end (`BJoin`), `between_spec` reaches the next table's dispatch,
  where its hypotheses hold with the canonical ghosts (`DEntry`, `AGhost.dg`) and the link carries
  on (`Link`).
- `link_tail`: at the `KECCAK` table's join's end, the epilogue's hypotheses.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- **From a table's join's end to the next table's dispatch**: `between_spec`, then the next
table's hypotheses with the canonical ghosts, the link before it. -/
theorem link_next (hcode : Placed code K0) (hfree : FreeSpec rt S) (hpre : AppendPre rt S Sw Sd A m0)
    {tb : Tbl} (hk : tb ≠ .kec) {st : MachineState} (h : BJoin tb K0 rt S A m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ, Link rt S tb.next.idx A m0 σ st'.data.dmem ∧
      DEntry tb.next K0 rt S Sw Sd (A.dg tb.next st'.data) st') st := by
  sorry

/-- **At the `KECCAK` join's end, the epilogue's hypotheses**: `BHyp`, the entry's saved words in
the frame at bytes the step keeps, the frame through the return address not wrapping, RSP at the
entry the return address's slot. -/
theorem link_tail (hpre : AppendPre rt S Sw Sd A m0) {st : MachineState} (h : BJoin .kec K0 rt S A m0 st) :
    ∃ σ X, X.H = 160 ∧ BHyp rt S σ X st.data ∧ PSaved X.F m0 st.data.dmem ∧
      (∀ q, upper X.F q → BKeep σ X S st.data q ∧ ¬ X.W q) ∧ X.F.toNat + 224 ≤ 2 ^ 64 ∧
      rspOf m0 = slot X.F 216 := by
  sorry

end

end

end ProverX64V3Clmul.Trace.Append
