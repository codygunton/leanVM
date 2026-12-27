module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainFactsDef
public import ProverX64V3Clmul.Trace.Append.Body.XDrainF2
public import ProverX64V3Clmul.Trace.Append.Body.XDrainF3
public import ProverX64V3Clmul.Trace.Append.Body.XDrainF4
public import ProverX64V3Clmul.Trace.Append.Body.XDrainF5
public import ProverX64V3Clmul.Trace.Append.Body.XDrainF6
public import ProverX64V3Clmul.Trace.Append.Body.XDrainA5

/-!
# The pool's contract's premises at `drain`'s entry hold of our state (x86-64)

`AtXDrainEntry.facts`, from one lemma per premise.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The contract's premises at `drain`'s entry hold of our state.** -/
theorem AtXDrainEntry.facts {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : XDrainFacts Sd C ((C.Q .xor).idx (C.Q .xor).P 0) st.data := by
  have htopo := AtXDrainEntry.topo h hs
  have hcell := AtXDrainEntry.cell h hs
  have hvt := AtXDrainEntry.vtSlot h hs
  obtain ⟨hst, hal⟩ := AtXDrainEntry.stack h hs
  have hctr := AtXDrainEntry.poolWord h hs (o := poolCounter) (by decide) fun _ _ x ↦ x.counter
  have hdat := AtXDrainEntry.poolWord h hs (o := poolJob) (by decide) fun _ _ x ↦ x.data
  have hvtb := AtXDrainEntry.poolWord h hs (o := poolJob + 8) (by decide) fun _ _ x ↦ x.vtable
  have htk := AtXDrainEntry.poolWord h hs (o := poolJob + 16) (by decide) fun _ _ x ↦ x.tasks
  have hen := AtXDrainEntry.poolWord h hs (o := poolEntry) (by decide) fun _ _ x ↦ x.entry
  have hex := AtXDrainEntry.poolWord h hs (o := poolExited) (by decide) fun _ _ x ↦ x.exited
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mL, mW, md0, -, -, -, hT, r, x, w, hk, hsm, hrsp, hrdi, -, -, hdf, -⟩ := hs
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  exact ⟨hst, hal, htopo, (PoolAt.bytes (h.pool hT).pool).2, hctr, hdat, hvtb, htk, hen, hex, hcell, hvt, h.vtNw .xor, hrdi, hdf,
    slot96_ne hF.hi, hT⟩

end

end

#guard_axioms AtXDrainEntry.facts

end ProverX64V3Clmul.Trace.Append.Body
