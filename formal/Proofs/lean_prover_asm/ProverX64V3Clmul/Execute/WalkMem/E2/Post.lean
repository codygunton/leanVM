module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans

/-!
# `walk::<Mem>`'s hint handlers (x86-64): a fault's exit as `HintPost`

`hintPost_of_fault`: a handler that reached the loop at `s2` by a step from its entry (the loop at
`s`), then took a fault to the error exit (`FaultPost`), ends in `HintPost`'s error
branch when the model's `runHint` fails.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint runHint Fault)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s s2 : LS} {L : Nat} {m m2 : MachineData} {h : RHint}
  {sid : Nat}

/-- **A fault after a step, as `HintPost`**: from the entry `m` (the loop at `s`) to `m2` (the
loop at `s2`, the Keccak steps and the rows handed kept, the locals too), then the
exit of a fault of `f`'s tag. -/
theorem hintPost_of_fault (hon : On c s L m) (hon2 : On c s2 L m2) (hstep : Step c s s2 [] m m2)
    (hkl : KeepsLocals c true m m2) (hks : s2.ks = s.ks) (hes : s2.es = s.es) {f : Fault}
    (hrun : runHint s.mem s.r h sid = .error f) {st : MachineState} {ft : Nat}
    (hP : FaultPost c k s2 L ft m2 st) (htf : ft = SegWalk.faultTag f := by rfl) : HintPost c k s L h sid m st := by
  subst htf
  rcases hP with ⟨hpc, kl, s', eb, hon', hst', herr, hfr, hks', hes'⟩ | hstop
  · exact .inl ⟨hkl.trans kl, .inr ⟨hpc, s', eb, f, hon', Step.trans hon hon2 hstep hst', herr,
      hfr, hrun, hks'.trans hks, hes'.trans hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

end

end ProverX64V3Clmul.Execute.WalkMem.E2
