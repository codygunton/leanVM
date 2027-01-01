module

public import ProverAsm.Runtime.X64.LinkedChecks
public import ProverAsm.Runtime.X64.PlacedOfLayout
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy

/-!
# One check on a layout for the linked file of Prove

`proverLayoutOk spec lay X` is one `Bool`. With `structuralOkExt` it gives, on the host of the layout
(`proverLayout_facts`): the placed functions of the two lists, `LinkedFacts` for Prove's image and the executor's own
objects, and the body of `LayoutSecs`.

No field speaks of the memory of the process: that the file is
loaded at these addresses is a premise of its own.

The two parts are apart, since the first compares whole functions: `proverCodeOk_of_mem` gives it without an evaluation
for a specification that has the functions by its definition.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)
open ProverAsm.Bus.X64.LayoutTables (inPrefixLabel)
open ProverAsm.Statement.Bus (keccakHeadLabel)

@[expose] public section

/-- **The functions**: the code of those of `proverFunctions` is in the specification, that of those of
`proverFunctionsMore` there or in `X`. -/
def proverCodeOk (spec : X64ElfSpec) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  proverFunctions.all (fun f ↦ spec.codeFns.any fun g ↦ decide (g.2 = f.2)) &&
    proverFunctionsMore.all fun f ↦ (spec.codeFns.any fun g ↦ decide (g.2 = f.2)) || X.any fun s ↦ decide (s.prog = f.2)

/-- **The one check on a layout** beside `structuralOkExt`. -/
def proverLayoutOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  proverCodeOk spec X && linkedOk (dataSecs spec lay X) proveImageAll execOnly

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- The code part, for a specification that has the functions. -/
theorem proverCodeOk_of_mem (h : proverFunctions ⊆ spec.codeFns)
    (hm : ∀ f ∈ proverFunctionsMore, f ∈ spec.codeFns ∨ ∃ s ∈ X, s.prog = f.2) : proverCodeOk spec X = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun f hf ↦
    List.any_eq_true.mpr ⟨f, h hf, decide_eq_true rfl⟩, List.all_eq_true.mpr fun f hf ↦ Bool.or_eq_true_iff.mpr ?_⟩
  exact (hm f hf).imp (fun h ↦ List.any_eq_true.mpr ⟨f, h, decide_eq_true rfl⟩) fun ⟨s, hs, e⟩ ↦
    List.any_eq_true.mpr ⟨s, hs, decide_eq_true e⟩

/-- **The linked-file premises of Prove's run, from the one check**: the bodies of `ListPlaced` and `MorePlaced` (the check covers `proverFunctionsMore`, with its last function, the start of a thread),
`LinkedFacts`, and the body of `LayoutSecs`. -/
theorem proverLayout_facts (hX : lay.structuralOkExt spec X = true) (h : proverLayoutOk spec lay X = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (∀ f ∈ proverFunctions, ∃ k, NativeRustcX64.Placed f.2 k) ∧
      (∀ f ∈ proverFunctionsMain, ∃ k, NativeRustcX64.Placed f.2 k) ∧
      LinkedFacts proveImageAll execOnly ∧
      ∃ p q v, flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true ∧
        p ∈ lay.sortedSectionsExt spec X ∧ q ∈ lay.sortedSectionsExt spec X ∧ v ∈ lay.sortedSectionsExt spec X ∧
        Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr ∧ Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr ∧
        Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr ∧ 0 < p.vaddr ∧ 0 < q.vaddr ∧
        288 ≤ q.byteLen ∧ 32 ≤ v.byteLen := by
  obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
  have key : ∀ {F : Program}, (spec.codeFns.any fun g ↦ decide (g.2 = F)) = true →
      letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
      ∃ k, NativeRustcX64.Placed F k := fun h ↦ by
    obtain ⟨g, hg, e⟩ := List.any_eq_true.mp h
    obtain ⟨k, hk⟩ := placed_of_mem hX hg
    exact ⟨k, of_decide_eq_true e ▸ hk⟩
  refine ⟨fun f hf ↦ key (List.all_eq_true.mp h1 f hf), fun f hf ↦ ?_,
    linkedFacts_of_ok hX dataSecs_sub proveImageAll_names hd, layoutSecs_of_ok hX dataSecs_sub hd⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h2 f (List.mem_append_left _ hf)) with h | h
  · exact key h
  · obtain ⟨s, hs, e⟩ := List.any_eq_true.mp h
    obtain ⟨k, hk, -⟩ := X64ElfLayout.structuralOkExt_addrOf hX (List.mem_append_right (lay.rawSections spec) hs)
    exact ⟨k, of_decide_eq_true e ▸ hk⟩

end

#guard_axioms proverCodeOk_of_mem
#guard_axioms proverLayout_facts

end ProverAsm.Runtime.X64
