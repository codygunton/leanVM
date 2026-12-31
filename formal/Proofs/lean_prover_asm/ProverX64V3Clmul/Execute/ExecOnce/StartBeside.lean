module

public import ProverX64V3Clmul.Execute.ExecOnce.BuildBeside
public import ProverX64V3Clmul.Shim.StartK.Placed
public import ProverX64V3Clmul.Shim.StartK.RandomCaller
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStart
import all ProverX64V3Clmul.Execute.ExecOnce.BuildBeside
import ProverAsm.Heavy

/-!
# The functions of the build are beside `start` and its callees (x86-64)

- **`start_beside`**: neither `start`, nor a callee of it (`StartPlaced`), nor a function of the random keys (`RandomPlaced`) has a label in common with a function of the build;
- `beside_of_sole`, `beside_of_labels`: two checks of one function from which this follows for it. The second one is for a text with several entries, as a part of a C library is.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64

@[expose] public section

/-- `start`, then its callees in the order of `StartPlaced`, then the functions of `RandomPlaced` in its order. -/
def startBodies : List (List Directive) :=
  [ProverX64V3Clmul.Prove.LeanvmProverPinStart.code,
    ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code, ProverX64V3Clmul.Prove.IsaOp.code, ProverX64V3Clmul.Prove.IsaRHint.code,
    ProverX64V3Clmul.Prove.VecVec.code, ProverX64V3Clmul.Prove.VecWithU32.code, ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code, ProverX64V3Clmul.Isa.ConvertsFromUtf8.code,
    ProverX64V3Clmul.Isa.IsaRHintClosure0.code, ProverX64V3Clmul.Isa.IsaRHintInsert.code, ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code, ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code,
    ProverX64V3Clmul.Prove.DecodeClosure7Map.code, ProverX64V3Clmul.Isa.IsaRHintPushMut.code, ProverX64V3Clmul.Field.Gf264x3F192PushMut.code, ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code,
    ProverX64V3Clmul.Isa.IsaRHintRHint.code, ProverX64V3Clmul.Isa.IsaRHintOption.code, ProverX64V3Clmul.Isa.IsaRHintVec.code, ProverX64V3Clmul.Field.Gf264x3F192Vec.code,
    ProverX64V3Clmul.Field.Gf264x3F192Vec4.code, ProverX64V3Clmul.Isa.IsaRHintHashMap.code, ProverX64V3Clmul.Isa.ProgramNew.code, ProverX64V3Clmul.Isa.ProgramGPow.code,
    ProverX64V3Clmul.Verifier.FieldClmul.code, ProverX64V3Clmul.Isa.RawVecGrowOne2.code, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code, ProverX64V3Clmul.Isa.FieldKVec2.code,
    ProverX64V3Clmul.Isa.FieldKClosure02.code, ProverX64V3Clmul.Isa.FieldKClosure03.code, ProverX64V3Clmul.Isa.FieldKClosure04.code, ProverX64V3Clmul.Isa.RustcRustAlloc.code,
    ProverX64V3Clmul.Isa.FieldKClosure0.code, ProverX64V3Clmul.Isa.FieldKClosure05.code, ProverX64V3Clmul.Isa.FieldKFromIter.code, ProverX64V3Clmul.Runtime.ReserveIsa.code,
    ProverX64V3Clmul.Runtime.FinishGrowIsa.code, ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code, ProverX64V3Clmul.Isa.HashKeccakHash.code, ProverX64V3Clmul.Verifier.HashKeccakF.code,
    ProverX64V3Clmul.Isa.RandomRandomState.code, ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code, ProverX64V3Clmul.Isa.ErrorError.code, ProverX64V3Clmul.Runtime.DeviceInit.code,
    ProverX64V3Clmul.Runtime.FileOpenC.code, ProverX64V3Clmul.Runtime.IsInterrupted.code, ProverX64V3Clmul.Isa.OnceCall.code]

/-- **The text begins with a label with no dot in front, and has none of the build's entry labels.** -/
def offLabels (F : List Directive) : Bool := match F with
  | .label l :: _ => !innerLabel l && F.all fun
    | .label l => !buildLabels.contains l
    | _ => true
  | _ => false

end

public section

/-- A function that is `sole` and does not begin with an entry label of the build has no label in common with a function of it. -/
theorem beside_of_sole {F G : List Directive} (hs : sole F = true) (ho : offBuild F = true) (hG : G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies) : apart F G = true := by
  obtain ⟨l0, e0, -⟩ := sole_spec hs
  obtain ⟨l1, m1, e1⟩ := build_entry hG
  refine apart_of_sole hs (sole_build G hG) e0 e1 fun e ↦ ?_
  unfold offBuild at ho
  split at ho
  · rename_i l r
    obtain rfl : l = l0 := Kraken.Directive.label.inj (Option.some.inj e0)
    rw [e, List.contains_iff_mem.2 m1] at ho
    cases ho
  · cases ho

/-- The same for a text with several entry labels. -/
theorem beside_of_labels {F G : List Directive} (h : offLabels F = true) (hG : G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies) : apart F G = true := by
  obtain ⟨l1, m1, e1⟩ := build_entry hG
  obtain ⟨b, b1, b2, b3⟩ := sole_spec (sole_build G hG)
  obtain rfl : l1 = b := Kraken.Directive.label.inj (Option.some.inj (e1.symm.trans b1))
  unfold offLabels at h
  split at h
  · rename_i l0 r
    rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    have off : ∀ l, Kraken.Directive.label l ∈ Kraken.Directive.label l0 :: r → l ∉ buildLabels := fun l hl hm ↦ by
      have h2 := h.2 _ hl
      dsimp only at h2
      rw [List.contains_iff_mem.2 hm] at h2
      cases h2
    unfold apart
    rw [e1, List.getElem?_cons_zero]
    dsimp only
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.any_eq_false, List.any_eq_false]
    refine ⟨fun d hd he ↦ ?_, fun d hd he ↦ ?_⟩
    · rw [Kraken.Directive.isLabel_iff.1 he] at hd
      exact off _ hd m1
    · rw [Kraken.Directive.isLabel_iff.1 he] at hd
      rcases b3 _ hd with e | e
      · exact off l0 List.mem_cons_self (e ▸ m1)
      · rw [h.1] at e
        cases e
  · cases h

end

private theorem sole_start : ∀ F ∈ startBodies, sole F = true := by
  simp only [startBodies, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> decide +kernel

private theorem off_start : startBodies.all offBuild = true := by decide +kernel

public section

/-- **None of `startBodies` has a label in common with a function of the build.** -/
theorem start_beside {F G : List Directive} (hF : F ∈ startBodies) (hG : G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies) : apart F G = true :=
  beside_of_sole (sole_start F hF) (List.all_eq_true.1 off_start F hF) hG

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.start_beside
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.beside_of_labels
