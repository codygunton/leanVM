module

public import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public import ProverAsm.Runtime.X64.MaskedCall
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
public import ProverAsm.Layout.X64.Build.S4.Fills
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramProgramProgram
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintHashMap
import ProverAsm.Heavy

/-!
# The functions of the build are beside those that an input runs on which the executor fails (x86-64)

- `InFns fs`: the addresses of the instructions of placed functions;
- `fillBodies`: the five fills of the tables. `wayBodies`: Prove, `cpu::prove`, the drops, and the bodies that a call of `execute_with` takes;
- `sole F`: `F` begins with a label with no dot in front, and each other label of `F` has one, as the labels inside a function do. The kernel checks it for one function at a time;
- **`build_beside`**: so none of `wayBodies` has a label in common with a function of the build; `exec_beside`: nor `prove_execution` with a fill.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64
open ProverX64V3Clmul.Execute.SegRun.Top (segRunCode)

@[expose] public section

/-- The address of an instruction of one of the functions `fs`, each with its place. -/
def InFns [Host] (fs : List (Nat × List Directive)) (a : Int64) : Prop := ∃ F ∈ fs, ∃ j < F.2.length, 0 < Host.layout.size (F.1 + j) ∧ a = Host.addrOf (F.1 + j)

/-- The bodies that a call of `execute_with` takes by themselves. -/
def execBodies : List (List Directive) :=
  [ExecuteExecuteWith.code, ExecuteExecuteOnce.code, SegmentsRun.code, ExecuteMemMem.code, ProverX64V3Clmul.Runtime.EnvVarInner.code, ProverX64V3Clmul.Runtime.Getenv0.code]

/-- The bodies that a call of `execute_with` takes. -/
def callBodies : List (List Directive) := execBodies ++ (onceCode ++ segRunCode ++ extraCode)


/-- The name begins with a dot. -/
def innerLabel (l : Label) : Bool := l.toByteArray.data.toList.head? == some 46

/-- **The text begins with its entry label, and has no other label that a caller can name.** -/
def sole (F : List Directive) : Bool := match F with
  | .label l :: r => !innerLabel l && r.all fun
    | .label l => innerLabel l
    | _ => true
  | _ => false

/-- The five fills of the tables. -/
def fillBodies : List (List Directive) := [ProverX64V3Clmul.Witness.TableFill.code, ProverX64V3Clmul.Witness.TableFill2.code, ProverX64V3Clmul.Witness.TableFill3.code, ProverX64V3Clmul.Witness.TableFill4.code, ProverX64V3Clmul.Witness.TableFill5.code]

/-- Prove, and the two functions of the drop of its program. -/
def backBodies : List (List Directive) := [ProverX64V3Clmul.Prove.LeanvmProverProve.code, ProverX64V3Clmul.Isa.ProgramProgramProgram.code, ProverX64V3Clmul.Isa.IsaRHintHashMap.code]

/-- The other functions on the way of an input on which the executor fails. -/
def wayBodies : List (List Directive) := ProverX64V3Clmul.Prove.CpuProve.code :: ProverX64V3Clmul.Shim.Drop.Trace.code1.code :: (callBodies ++ backBodies)

/-- The entry labels of the build's functions. -/
def buildLabels : List Label := [ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, ProverX64V3Clmul.Witness.TableFill.entryLabel, ProverX64V3Clmul.Witness.TableFill2.entryLabel, ProverX64V3Clmul.Witness.TableFill3.entryLabel, ProverX64V3Clmul.Witness.TableFill4.entryLabel, ProverX64V3Clmul.Witness.TableFill5.entryLabel]

/-- The text does not begin with the entry label of a function of the build. -/
def offBuild (F : List Directive) : Bool := match F with
  | .label l :: _ => !buildLabels.contains l
  | _ => false

end

/-- Checks a statement on each function of a list: one check of the kernel for each function. -/
local macro "sole_each" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp only [$ds,*, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; and_intros <;> decide +kernel))

private theorem sole_spec {F : List Directive} (h : sole F = true) : ∃ l0, F[0]? = some (.label l0) ∧ innerLabel l0 = false ∧ ∀ l, .label l ∈ F → l = l0 ∨ innerLabel l = true := by
  unfold sole at h
  split at h
  · rename_i l0 r
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨l0, rfl, h.1, fun l hl ↦ ?_⟩
    rcases List.mem_cons.1 hl with e | hl
    · exact .inl (Kraken.Directive.label.inj e)
    · exact .inr (List.all_eq_true.1 h.2 _ hl)
  · cases h

/-- Two such texts with two entry labels have no label of the other's entry. -/
private theorem apart_of_sole {F G : List Directive} {l0 l1 : Label} (hF : sole F = true) (hG : sole G = true) (h0 : F[0]? = some (.label l0)) (h1 : G[0]? = some (.label l1)) (hne : l0 ≠ l1) : apart F G = true := by
  obtain ⟨a, a1, a2, a3⟩ := sole_spec hF
  obtain ⟨b, b1, b2, b3⟩ := sole_spec hG
  obtain rfl : l0 = a := Kraken.Directive.label.inj (Option.some.inj (h0.symm.trans a1))
  obtain rfl : l1 = b := Kraken.Directive.label.inj (Option.some.inj (h1.symm.trans b1))
  unfold apart
  rw [h0, h1]
  dsimp only
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.any_eq_false, List.any_eq_false]
  refine ⟨fun d hd he ↦ ?_, fun d hd he ↦ ?_⟩
  · rw [Kraken.Directive.isLabel_iff.1 he] at hd
    exact (a3 _ hd).elim (fun e ↦ hne e.symm) fun e ↦ by rw [b2] at e; cases e
  · rw [Kraken.Directive.isLabel_iff.1 he] at hd
    exact (b3 _ hd).elim hne fun e ↦ by rw [a2] at e; cases e

private theorem sole_build : ∀ G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies, sole G = true := by sole_each [fillBodies]

private theorem build_entry {G : List Directive} (h : G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies) : ∃ l ∈ buildLabels, G[0]? = some (.label l) := by
  simp only [fillBodies, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, by simp [buildLabels], rfl⟩
  · exact ⟨ProverX64V3Clmul.Witness.TableFill.entryLabel, by simp [buildLabels], rfl⟩
  · exact ⟨ProverX64V3Clmul.Witness.TableFill2.entryLabel, by simp [buildLabels], rfl⟩
  · exact ⟨ProverX64V3Clmul.Witness.TableFill3.entryLabel, by simp [buildLabels], rfl⟩
  · exact ⟨ProverX64V3Clmul.Witness.TableFill4.entryLabel, by simp [buildLabels], rfl⟩
  · exact ⟨ProverX64V3Clmul.Witness.TableFill5.entryLabel, by simp [buildLabels], rfl⟩

private theorem sole_walk : ∀ F ∈ WalkMem.walkMemCode, sole F = true := by sole_each [WalkMem.walkMemCode, WalkMem.walkHintsCode, WalkMem.walkFmtCode]

private theorem sole_merge : ∀ F ∈ SegRun.Top.Merge.mergeFnCodes, sole F = true := by sole_each [SegRun.Top.Merge.mergeFnCodes]

private theorem sole_seg : ∀ F ∈ SegRun.Top.segRunCode, sole F = true :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨sole_walk, sole_merge⟩, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> decide +kernel⟩

private theorem sole_once : ∀ F ∈ onceCode, sole F = true := by sole_each [onceCode]

private theorem sole_extra : ∀ F ∈ extraCode, sole F = true := by sole_each [extraCode]

private theorem sole_exec : ∀ F ∈ execBodies, sole F = true := by sole_each [execBodies]

private theorem sole_back : ∀ F ∈ backBodies, sole F = true := by sole_each [backBodies]

private theorem sole_way : ∀ F ∈ wayBodies, sole F = true :=
  List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨sole_exec, List.forall_mem_append.2
    ⟨List.forall_mem_append.2 ⟨sole_once, sole_seg⟩, sole_extra⟩⟩, sole_back⟩⟩⟩

private theorem off_way : wayBodies.all offBuild = true := by decide +kernel

/-- The text does not begin with the entry label of `prove_execution`. -/
private def offExec (G : List Directive) : Bool := match G with
  | .label l :: _ => l != ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel
  | _ => false

private theorem off_fills : fillBodies.all offExec = true := by decide +kernel

public section

/-- **None of `wayBodies` has a label in common with a function of the build.** -/
theorem build_beside {F G : List Directive} (hF : F ∈ wayBodies) (hG : G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies) : apart F G = true := by
  obtain ⟨l0, e0, -⟩ := sole_spec (sole_way F hF)
  obtain ⟨l1, m1, e1⟩ := build_entry hG
  refine apart_of_sole (sole_way F hF) (sole_build G hG) e0 e1 fun e ↦ ?_
  have h := List.all_eq_true.1 off_way F hF
  unfold offBuild at h
  split at h
  · rename_i l r
    obtain rfl : l = l0 := Kraken.Directive.label.inj (Option.some.inj e0)
    rw [e, List.contains_iff_mem.2 m1] at h
    cases h
  · cases h

/-- `prove_execution` and a fill have no label in common. -/
theorem exec_beside {G : List Directive} (hG : G ∈ fillBodies) : apart ProverX64V3Clmul.Prove.CpuProveExecution.code G = true := by
  have hs := sole_build G (List.mem_cons_of_mem _ hG)
  obtain ⟨l1, e1, -⟩ := sole_spec hs
  refine apart_of_sole (l0 := ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel) (sole_build _ List.mem_cons_self) hs rfl e1 fun e ↦ ?_
  have h := List.all_eq_true.1 off_fills G hG
  unfold offExec at h
  split at h
  · rename_i l r
    obtain rfl : l = l1 := Kraken.Directive.label.inj (Option.some.inj e1)
    rw [e, bne_self_eq_false] at h
    cases h
  · cases h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.build_beside
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.exec_beside
