module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Merge
public import ProverAsm.Bus.X64.Sort.QsU.Small.Ins
public import ProverAsm.Heavy

/-!
# `quicksort<usize>`'s inlined `small_sort_network` meets its contract

`small_net : SmallNetSpec`: from `sm`, the presort and the insertion with the whole frame as a table of cuts
(`QsU.Small.Region`'s `node`, `fact`, `μ`, each step `cut_step`) to their exits (`Exit`): below `18` elements the
return (`cr_step`), else the merge to the return (`mg_done`).
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (F PSm SmallNetSpec)

set_option Elab.async false

@[expose] public section

variable [Host] {k : Nat} {rt : Runtime} {S L Sc : Nat}

/-- **`quicksort<usize>`'s inlined `small_sort_network` meets its contract.** -/
theorem small_net : SmallNetSpec k rt S L Sc := by
  intro hp hcpy hSc σ xs m0 hpre g st hA
  have hS : F ≤ S := by omega
  have h0 : AtQ 8 F k S σ xs m0 (node 0) (fact rt S σ xs m0 0) g st := hA
  refine Eventually.bind (Cfg.spec2 node (fun _ => Qs.H 8 xs m0) (fact rt S σ xs m0) μ
    (Q := Exit k S rt σ xs m0) (fun j g st hA => cut_step hp hpre hS j g st hA) h0) fun st' h => ?_
  rcases h with ⟨g', h⟩ | ⟨g', h⟩
  · exact cr_step hp hpre hS h
  · exact mg_done hp hpre hS hcpy hSc h

end

#guard_axioms small_net

end ProverAsm.Bus.X64.Sort.QsU.Small
