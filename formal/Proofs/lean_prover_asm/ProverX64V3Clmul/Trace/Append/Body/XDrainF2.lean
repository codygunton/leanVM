module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainF1

/-!
# `TOPOLOGY` at `drain`'s entry (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`TOPOLOGY` at `drain`'s entry** is the entry's: statics, which the resize keeps, off the pool's memory, not `IN_TASK`. -/
theorem AtXDrainEntry.topo {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : TopologyAt C.T st.data.dmem := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, hT, -⟩ := hs
    exact hT
  have PP := h.pool hT
  have he := (append_call_pre h.toAppendCallPre).pub .xor
  have hag : ∀ i < topoBytes, st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    have hq : InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    AtXDrainEntry.kept h hs (he.pubK _ (.inl (.inl hq)))
      (fun hit ↦ h.pub.itStatics ((eq_of_inRange_one hit) ▸ .inl hq)) (fun hpm ↦ (PP.statics _ hpm).1 (.inl hq))
  exact TopologyAt.of_agree h.pub.topo hag

end

end

#guard_axioms AtXDrainEntry.topo

end ProverX64V3Clmul.Trace.Append.Body
