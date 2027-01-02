module

public import ProverAsm.Bus.X64.Sort.QsUE.Facts
public import ProverAsm.Bus.X64.Sort.QsL.Entry

/-!
# `quicksort<(usize, F192)>`'s code as a Lomuto `quicksort`

`CE`: the ingested code, its jump table, its callees' labels and the walks from `QsUE.Walks` with their checks.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05

set_option Elab.async false

@[expose] public section

/-- The code. -/
def CE : QsL.Code sE where
  code := code
  jt := jumpTable code
  smallL := smallSortUsizeELabel
  heapL := heapsortUsizeELabel
  m3L := median3UsizeELabel
  selfL := quicksortUsizeELabel
  wE := ⟨wEntry.S0, wEntry.S1, wEntry, okELp, okESmall, regsE1.1, regsE1.2⟩
  wLp := ⟨_, wLp, chkLp _ wLp⟩
  wM3 := ⟨_, wM3, chkM3 _ wM3⟩
  wAn
    | false => ⟨_, wAn, chkAn _ wAn⟩
    | true => ⟨_, wAnB, chkAnB _ wAnB⟩
  wPc eq r o h := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases eq
    exacts [⟨_, wPl0, chkPl0 _ wPl0⟩, ⟨_, wPe0, chkPe0 _ wPe0⟩, ⟨_, wPl1, chkPl1 _ wPl1⟩, ⟨_, wPe1, chkPe1 _ wPe1⟩,
      ⟨_, wPlA, chkPlA _ wPlA⟩, ⟨_, wPeA, chkPeA _ wPeA⟩]
  wT
    | false, false, true => ⟨_, wMlS, chkMlS _ wMlS⟩
    | false, false, false => ⟨_, wMlA, chkMlA _ wMlA⟩
    | true, false, true => ⟨_, wMeS, chkMeS _ wMeS⟩
    | true, false, false => ⟨_, wMeA, chkMeA _ wMeA⟩
    | false, true, true => ⟨_, wTlS, chkTlS _ wTlS⟩
    | false, true, false => ⟨_, wTlA, chkTlA _ wTlA⟩
    | true, true, true => ⟨_, wTeS, chkTeS _ wTeS⟩
    | true, true, false => ⟨_, wTeA, chkTeA _ wTeA⟩
  wFs
    | true => ⟨_, wFs0, chkFs0 _ wFs0⟩
    | false => ⟨_, wFsA, chkFsA _ wFsA⟩
  wFe
    | true => ⟨_, wFe0, chkFe0 _ wFe0⟩
    | false => ⟨_, wFeA, chkFeA _ wFeA⟩
  wRq := ⟨_, wRq, chkRq _ wRq⟩

end

end ProverAsm.Bus.X64.Sort.QsUE
