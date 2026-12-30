module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainA6

/-!
# A parker word that the wake loop may write is the pool's memory at the entry, off the `Pool` (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A parker word of the wake loop's start (`d`, its array the entry's) is the pool's memory at the entry, off the `Pool`.** -/
theorem XDrainEntry.parkPool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {d : DataMem}
    (hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → d.get? q = m.dmem.get? q) {q : BitVec 64}
    (hq : Parkers C.wp C.T d q) :
    PoolMem C.p C.wp C.T m.dmem q ∧ ¬ InRange C.p ProverAsm.Runtime.poolBytes q := by
  have PP := h.pool hT
  obtain ⟨i, hi, ho, hin⟩ := hq
  have ho0 : WordAt m.dmem (onceAddr C.wp i) 4 0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho
  have e : parkerOf d C.wp i = parkerOf m.dmem C.wp i := parkerOf_congr hi hArr
  rw [e] at hin
  refine ⟨⟨hT, .inr (.inr ⟨i, hi, ho0, hin⟩)⟩, ?_⟩
  exact not_range4 (P := fun q ↦ InRange C.p ProverAsm.Runtime.poolBytes q)
    (fun j hj ↦ ((PP.parker i hi ho0).2 j hj).1) hin

end

end

#guard_axioms XDrainEntry.parkPool

end ProverX64V3Clmul.Trace.Append.Body
