module

public import ProverAsm.Runtime.X64.MaskedCall
public import ProverX64V3Clmul.Runtime.BodyOff
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.MaskedCall
public meta import ProverX64V3Clmul.Runtime.BodyOff
public meta import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf

/-!
# The library's steps outside our functions, and the callees' code with these functions masked (x86-64)

**HELD: `LibraryOff` is not approved. It is a new clause on the library.**

**`LibraryOff fs ls`**: while it serves a call, the library starts no step at an instruction of the functions `fs`, nor at an entry of `ls`. In plain words for a real process: the C library, `drain`, `Once::call` and the two setups, as their trusted contracts name them, never run an instruction inside
`cpu::prove`, `cpu::prove_execution` or their caller, and never pass a stop entry on the way to a return. It is the contracts of `RuntimeContracts` and the lookup of `DBG_PROF` at this host with that code replaced by data, where no step is possible (`mask_stuck`). `spec_mask_iff` says it at the real host. The contracts at the
real host do not give it (`memcpySpec_passes_stop`): they say where a call ends, not which addresses it passes.

`drain` and `Once::call` run closures of ours: their contracts say it for a closure that has it. The steps are the calling thread's: nothing is said of the pc of a worker.

- `Shuts fs`: the functions `fs` are placed, and each body that the calls of `execute_with` and `layout_of` take (`callBodies`) is beside them;
- **`placed_shut`**: so each of these bodies is placed also at the host with `fs` and the stop entries masked: none of them has a stop entry (a check of the kernel);
- `shuts_own`, `shuts_prove`: `cpu::prove` with `cpu::prove_execution`, and with Prove, are such functions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (stopLabels)
open ProverX64V3Clmul.Execute.SegRun.Top (segRunCode)

@[expose] public section

/-- The address of an instruction of one of the functions `fs`, each with its place. -/
def InFns [Host] (fs : List (Nat × List Directive)) (a : Int64) : Prop := ∃ F ∈ fs, ∃ j < F.2.length, 0 < Host.layout.size (F.1 + j) ∧ a = Host.addrOf (F.1 + j)

/-- **The addresses that the callees must not step from**: those of the functions `fs`, and the entries `ls`. -/
def Closed [Host] (fs : List (Nat × List Directive)) (ls : List Label) (a : Int64) : Prop := InFns fs a ∨ ∃ l ∈ ls, a = Kraken.label! l

/-- **The library steps neither in the functions `fs` nor from an entry of `ls`** (see the module's docstring). Not approved: a new clause on the library. -/
structure LibraryOff [H : Host] (fs : List (Nat × List Directive)) (ls : List Label) (rt : Runtime) (S Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  contracts : @RuntimeContracts (H.mask (AtBad (Closed fs ls))) rt S Sw tb (tb + addrOf workerIdDtpoffLabel) off
  profile : @GetenvDbgProfSpec (H.mask (AtBad (Closed fs ls))) (rt.withBudget S) S

/-- The bodies that a call of `execute_with` takes by themselves. -/
def execBodies : List (List Directive) :=
  [ExecuteExecuteWith.code, ExecuteExecuteOnce.code, SegmentsRun.code, ExecuteMemMem.code, ProverX64V3Clmul.Runtime.EnvVarInner.code, ProverX64V3Clmul.Runtime.Getenv0.code, ExecuteFoldInsert.code, ExecuteFoldClosure03.code, SegmentClosure17.code,
    SegmentsSegment2.code, Std.RawVecGrowOne4.code]

/-- The bodies that a call of `layout_of` takes. -/
def layoutBodies : List (List Directive) := [
  ProverX64V3Clmul.Witness.LayoutLayoutOf.code, ProverX64V3Clmul.Bus.LeafBlockGrowOne.code, ProverX64V3Clmul.Runtime.ReserveCore.code, ProverX64V3Clmul.Runtime.FinishGrowCore.code,
  ProverX64V3Clmul.Runtime.ReserveVerifier.code, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code, ProverX64V3Clmul.Witness.LayoutOfClosure2.code, ProverX64V3Clmul.Witness.LayoutOffsetCoords.code,
  ProverX64V3Clmul.Bus.LeafCoordMap.code, ProverX64V3Clmul.Bus.LeafBlockMap.code, ProverX64V3Clmul.Witness.TableCountColumns5.code, ProverX64V3Clmul.Witness.TableCountColumns.code,
  ProverX64V3Clmul.Witness.TableCountColumns2.code, ProverX64V3Clmul.Witness.TableCountColumns3.code, ProverX64V3Clmul.Witness.TableCountColumns4.code, ProverX64V3Clmul.Bus.LeafCoordVec22.code,
  ProverX64V3Clmul.Verifier.LayoutTableTable2.code, ProverX64V3Clmul.Verifier.LayoutFormVec4.code, ProverX64V3Clmul.Verifier.MapBTreeMap.code, ProverX64V3Clmul.Verifier.PairDriftsortMain.code,
  ProverX64V3Clmul.Verifier.SortByClosure03.code, ProverX64V3Clmul.Verifier.LayoutTableTable3.code, ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code, ProverX64V3Clmul.Verifier.LayoutFormForm2.code,
  ProverX64V3Clmul.Bus.LeafCoordFromIter.code, ProverX64V3Clmul.Bus.LeafCoordVec3.code, ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code, ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code,
  ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code, ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code, ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code, ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code,
  ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code, ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code, ProverX64V3Clmul.Verifier.LayoutTables.code, ProverX64V3Clmul.Verifier.HashKeccakF.code,
  ProverX64V3Clmul.Verifier.LayoutFlushesArith.code, ProverX64V3Clmul.Verifier.LayoutCol.code, ProverX64V3Clmul.Verifier.FlushesStateDerived.code, ProverX64V3Clmul.Verifier.TablesClosure1.code,
  ProverX64V3Clmul.Verifier.FormAddScaled.code, ProverX64V3Clmul.Verifier.AddAdd.code, ProverX64V3Clmul.Verifier.FieldEDyingNext.code, ProverX64V3Clmul.Verifier.MulMul.code,
  ProverX64V3Clmul.Verifier.FieldClmul.code, ProverX64V3Clmul.Verifier.ESquare.code, ProverX64V3Clmul.Verifier.LayoutProd.code, ProverX64V3Clmul.Verifier.FlushesPair.code,
  ProverX64V3Clmul.Verifier.FieldEGlobal.code, ProverX64V3Clmul.Verifier.LayoutFormConcat.code, ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code, ProverX64V3Clmul.Verifier.LayoutColsClosure04.code,
  ProverX64V3Clmul.Verifier.LayoutColsClosure03.code, ProverX64V3Clmul.Verifier.LayoutColsClosure02.code, ProverX64V3Clmul.Verifier.LayoutColsClosure0.code, ProverX64V3Clmul.Verifier.FlushesKeccakClosure8.code,
  ProverX64V3Clmul.Verifier.FlushesKeccakClosure6.code, ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code, ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code, ProverX64V3Clmul.Verifier.LayoutValueColumn.code,
  ProverX64V3Clmul.Verifier.FlushesMemory.code, ProverX64V3Clmul.Verifier.FlushesMemoryIfAny.code, ProverX64V3Clmul.Verifier.FlushesBytecode.code, ProverX64V3Clmul.Verifier.FlushesMemoryCols.code,
  ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code, ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code, ProverX64V3Clmul.Verifier.CountedClosure0.code, ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code,
  ProverX64V3Clmul.Runtime.FormatInner.code, ProverX64V3Clmul.Runtime.FmtWrite.code, ProverX64V3Clmul.Runtime.StringWriteStr.code, ProverX64V3Clmul.Runtime.ReserveAlloc.code,
  ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code, ProverX64V3Clmul.Runtime.FmtPad.code, ProverX64V3Clmul.Runtime.FmtPadIntegral.code, ProverX64V3Clmul.Runtime.FmtWritePrefix.code,
  ProverX64V3Clmul.Runtime.FmtStrVerifier.code, ProverX64V3Clmul.Runtime.FmtStrCore.code, ProverX64V3Clmul.Runtime.FmtString.code, ProverX64V3Clmul.Runtime.FmtUsize.code,
  ProverX64V3Clmul.Runtime.FmtU32.code]

/-- The bodies that the calls of `execute_with` and `layout_of` take. -/
def callBodies : List (List Directive) := execBodies ++ (onceCode ++ segRunCode ++ extraCode) ++ layoutBodies

/-- The name begins with a dot, as a label inside a function does. -/
def dotted (l : Label) : Bool := l.toByteArray.data.toList.head? == some 46

/-- The labels that no body of the two calls has: the stop entries, and the entries of `cpu::prove`, `cpu::prove_execution` and Prove. -/
def foreign : List Label := [ProverX64V3Clmul.Prove.CpuProve.entryLabel, ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel] ++ stopLabels

/-- None of the text's labels is one of `ls`. The labels with a dot are not compared: no label of `ls` has one (`noDots`). -/
def lacks (ls : List Label) (F : List Directive) : Bool := F.all fun
  | .label l => dotted l || !ls.contains l
  | _ => true

/-- No label of the list begins with a dot. -/
def noDots (ls : List Label) : Bool := ls.all fun l ↦ !dotted l

/-- The label that the text begins with. -/
def entryOf (F : List Directive) : Option Label := match F with
  | .label l :: _ => some l
  | _ => none

/-- The entry labels of the bodies. -/
def entries (Fs : List (List Directive)) : List Label := Fs.filterMap entryOf

/-- **The functions `fs` are placed, and beside each body of the two calls.** -/
structure Shuts [Host] (fs : List (Nat × List Directive)) : Prop where
  placed : ∀ G ∈ fs, Placed G.2 G.1
  beside : ∀ G ∈ fs, callBodies.all (apart · G.2) = true

end

private theorem bodies_lack : callBodies.all (lacks foreign) = true := by decide +kernel

private theorem foreign_noDots : noDots foreign = true := by decide +kernel

private theorem bodies_entry : (callBodies.all (fun F ↦ (entryOf F).isSome) && noDots (entries callBodies)) = true := by decide +kernel

private theorem own_lack : [ProverX64V3Clmul.Prove.CpuProve.code, ProverX64V3Clmul.Prove.CpuProveExecution.code, ProverX64V3Clmul.Prove.LeanvmProverProve.code].all (lacks (entries callBodies)) = true := by decide +kernel

private theorem lacks_spec {ls : List Label} {F : List Directive} (hd : noDots ls = true) (h : lacks ls F = true) : ∀ l, .label l ∈ F → l ∉ ls := fun l hl hs ↦ by
  have h2 := List.all_eq_true.1 h _ hl
  have h3 := List.all_eq_true.1 hd l hs
  dsimp only at h2
  rw [Bool.not_eq_true'] at h3
  rw [h3, Bool.false_or, Bool.not_eq_true', List.contains_iff_mem.2 hs] at h2
  cases h2

private theorem body_entry {F : List Directive} (h : F ∈ callBodies) : ∃ l, F[0]? = some (.label l) ∧ l ∈ entries callBodies := by
  have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 bodies_entry).1 F h
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h1
  refine ⟨l, ?_, List.mem_filterMap.2 ⟨F, h, hl⟩⟩
  unfold entryOf at hl
  split at hl
  · exact congrArg _ (congrArg _ (Option.some.inj hl))
  · cases hl

private theorem apart_own {G : List Directive} {l0 : Label} (h0 : G[0]? = some (.label l0)) (hf : l0 ∈ foreign) (hG : lacks (entries callBodies) G = true) : callBodies.all (apart · G) = true :=
  List.all_eq_true.2 fun F hF ↦ by
    obtain ⟨l, h1, h2⟩ := body_entry hF
    have h3 := lacks_spec foreign_noDots (List.all_eq_true.1 bodies_lack F hF)
    have h4 := lacks_spec (Bool.and_eq_true_iff.1 bodies_entry).2 hG
    unfold apart
    rw [h1, h0]
    dsimp only
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.any_eq_false, List.any_eq_false]
    refine ⟨fun d hd he ↦ ?_, fun d hd he ↦ ?_⟩
    · rw [Kraken.Directive.isLabel_iff.1 he] at hd
      exact h3 _ hd hf
    · rw [Kraken.Directive.isLabel_iff.1 he] at hd
      exact h4 _ hd h2

private theorem prove_beside : callBodies.all (apart · ProverX64V3Clmul.Prove.CpuProve.code) = true := apart_own (l0 := ProverX64V3Clmul.Prove.CpuProve.entryLabel) rfl (by simp [foreign]) (List.all_eq_true.1 own_lack _ (by simp))

private theorem execution_beside : callBodies.all (apart · ProverX64V3Clmul.Prove.CpuProveExecution.code) = true := apart_own (l0 := ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel) rfl (by simp [foreign]) (List.all_eq_true.1 own_lack _ (by simp))

private theorem entry_beside : callBodies.all (apart · ProverX64V3Clmul.Prove.LeanvmProverProve.code) = true := apart_own (l0 := ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel) rfl (by simp [foreign]) (List.all_eq_true.1 own_lack _ (by simp))

public section

variable [H : Host] {fs : List (Nat × List Directive)} {kp ke k : Nat}

theorem Shuts.cons {G : Nat × List Directive} (h : Shuts fs) (hp : Placed G.2 G.1) (hb : callBodies.all (apart · G.2) = true) : Shuts (G :: fs) :=
  ⟨List.forall_mem_cons.2 ⟨hp, h.placed⟩, List.forall_mem_cons.2 ⟨hb, h.beside⟩⟩

/-- `cpu::prove` and `cpu::prove_execution`. -/
theorem shuts_own (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (he : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) : Shuts [(kp, ProverX64V3Clmul.Prove.CpuProve.code), (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code)] :=
  .cons (.cons ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩ he execution_beside) hp prove_beside

/-- Prove, `cpu::prove` and `cpu::prove_execution`. -/
theorem shuts_prove (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (he : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) :
    Shuts [(k, ProverX64V3Clmul.Prove.LeanvmProverProve.code), (kp, ProverX64V3Clmul.Prove.CpuProve.code), (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code)] := (shuts_own hp he).cons hk entry_beside

/-- **Each body of the two calls is placed at the host with `fs` and the stop entries masked.** -/
theorem placed_shut (hf : Shuts fs) (hs : LabelsAlone stopLabels) {F : List Directive} {i : Nat} (hF : F ∈ callBodies) (h : Placed F i) : @Placed (H.mask (AtBad (Closed fs stopLabels))) F i :=
  h.mask fun j hj hz hc ↦ by
    obtain ⟨l0, h0, -⟩ := body_entry hF
    have h1 : ∀ l, .label l ∈ F → l ∉ stopLabels := fun l hl h ↦ lacks_spec foreign_noDots (List.all_eq_true.1 bodies_lack F hF) l hl (List.mem_append_right _ h)
    rcases hc with ⟨G, hG, n, hn, hz', e⟩ | ⟨l, hl, e⟩
    · exact off_of_apart h (hf.placed G hG) (List.all_eq_true.1 (hf.beside G hG) F hF) hn j hj (addr_unique hz hz' e)
    · exact off_labels hs h h0 h1 hj hz l hl e

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.placed_shut
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.shuts_prove
