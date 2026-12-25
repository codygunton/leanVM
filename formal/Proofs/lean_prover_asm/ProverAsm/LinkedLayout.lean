module

public import Bridge.ProverAsm.StatementX64.BinaryX64

/-!
# `structuralOkExt`'s one-size-per-directive check on small layouts (untrusted tests)

A tiny spec: one checked function `f` at `0x1010`, its label and one 6-byte `jmpq *g@GOTPCREL(%rip)`
(`f`'s sizes `[1, 6]`). Each section of `X` here is a label and a 2-byte array: it declares `byteLen := 2`,
and every `dirSizes` below sums to 2 as well, so a case differs from the valid one ONLY in the number of
sizes. Kraken's byte size of the section (no bytes for the label, 2 for the array) does not read the
sizes, so `flatSecsOk`'s byte sum holds in every case.

Each malformed case is ACCEPTED by the old predicate (`oldOk`: `structuralOkExt` without the length
conjunct, copied here) and REJECTED by the new one, so the length conjunct is what rejects it:
- one section after the checked code, too few (`[2]`) or too many (`[1, 0, 1]`) sizes: nothing after it
  reads the shifted entries, so the old predicate cannot see it;
- two sections before the checked code, one short (`[2]`) and one long (`[1, 0, 1]`): the flattened total
  is right again at `f`, so `f`'s byte sum holds, while every directive between them reads its
  neighbour's size.
The valid section before the checked code is accepted by both. The lemmas are in Bridge/Elf/X64/BinaryBridge.lean
(`structuralOkExt_dirSizes`, `structuralOkExt_nil`, `sortedSectionsExt_dirSizes`, `flattenDirSizes_getElem?`).
-/

namespace ProverAsm.Statement.X64.LayoutTest

open NativeRustc NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

/-- One checked function `f` at `0x1010`. -/
def spec : X64ElfSpec :=
  { proverX64ElfSpec with
    codeFns := [("f", [.label "f", .instr (pltStubInstr "g")])], rodataSecs := [], relroSecs := [],
    dataSecs := [] }

/-- `f`'s address and its one instruction's size. -/
def lay : X64ElfLayout := { codeAddrs := [0x1010], instrSizes := [[6]], rodataAddrs := [], gotAddrs := [] }

/-- A section of `X` at `vaddr`: the label `l` and a 2-byte array, `byteLen := 2`, the sizes `szs`. -/
def xsec (vaddr : Nat) (l : Label) (szs : List Nat) : FlatSec Instr ConstExpr :=
  { vaddr, prog := [.label l, .byteArray ⟨#[1, 2]⟩], dirSizes := szs, byteLen := 2 }

/-- The old predicate: `structuralOkExt` without the length conjunct on `X`, as before the check. -/
def oldOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  let secs := lay.sortedSectionsExt spec X
  let l := lay.flatLayoutExt spec X
  let prog := lay.flatProgExt spec X
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  decide (lay.relroAddrs.length = spec.relroSecs.length) &&
  decide (lay.dataAddrs.length = spec.dataSecs.length) &&
  decide ((flattenDirSizes secs).length ≤ 1048576) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-- The valid section, before the checked code. -/
def valid : List (FlatSec Instr ConstExpr) := [xsec 0x1000 "x" [1, 1]]
/-- Too few sizes (sum 2), after the checked code. -/
def fewAfter : List (FlatSec Instr ConstExpr) := [xsec 0x2000 "x" [2]]
/-- Too many sizes (sum 2), after the checked code. -/
def manyAfter : List (FlatSec Instr ConstExpr) := [xsec 0x2000 "x" [1, 0, 1]]
/-- One section short and one long (each sum 2), both before the checked code. -/
def compensating : List (FlatSec Instr ConstExpr) := [xsec 0x1000 "x" [2], xsec 0x1004 "y" [1, 0, 1]]

theorem valid_accepted : (oldOk spec lay valid && lay.structuralOkExt spec valid) = true := by decide +kernel
theorem fewAfter_refused : (oldOk spec lay fewAfter && !lay.structuralOkExt spec fewAfter) = true := by
  decide +kernel
theorem manyAfter_refused : (oldOk spec lay manyAfter && !lay.structuralOkExt spec manyAfter) = true := by
  decide +kernel
theorem compensating_refused : (oldOk spec lay compensating && !lay.structuralOkExt spec compensating) = true := by
  decide +kernel
/-- No further section: as `structuralOk`. -/
theorem nil_eq : (lay.structuralOkExt spec [] == lay.structuralOk spec) = true := by decide +kernel

end ProverAsm.Statement.X64.LayoutTest
