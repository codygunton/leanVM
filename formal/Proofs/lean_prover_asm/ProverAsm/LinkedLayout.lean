module

public import Bridge.ProverAsm.StatementX64.BinaryX64

/-!
# `structuralOkExt`'s one-size-per-directive check on small layouts (untrusted tests)

A tiny spec (one checked function `f`, a 6-byte `jmpq *g@GOTPCREL(%rip)` at `0x1010`) and further
sections `X`: a section of `X` with too few or too many sizes, its byte sum unchanged, is rejected; two
sections whose mismatches compensate in the flattened total are rejected; a valid section of `X` before the
checked code is accepted. The lemmas are `X64ElfLayout.structuralOkExt_dirSizes`, `structuralOkExt_nil`,
`sortedSectionsExt_dirSizes` and `flattenDirSizes_getElem?` (Bridge/Elf/X64/BinaryBridge.lean).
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

/-- A 2-byte data section of `X` at `0x1000` with the sizes `szs`. -/
def xsec (vaddr : Nat) (l : Label) (szs : List Nat) : FlatSec Instr ConstExpr :=
  { vaddr, prog := [.label l, .byteArray ⟨#[1, 2]⟩], dirSizes := szs, byteLen := 2 }

-- A valid section of `X` before the checked code: accepted.
#guard lay.structuralOkExt spec [xsec 0x1000 "x" [1, 1]]
-- Too few sizes, the byte sum unchanged: rejected.
#guard !lay.structuralOkExt spec [xsec 0x1000 "x" [1]]
-- Too many sizes, the byte sum unchanged: rejected.
#guard !lay.structuralOkExt spec [xsec 0x1000 "x" [1, 1, 1]]
-- Two sections whose mismatches compensate in the flattened total: rejected.
#guard !lay.structuralOkExt spec [xsec 0x1000 "x" [1], xsec 0x1004 "y" [1, 1, 1]]
-- No further section: as `structuralOk`.
#guard lay.structuralOkExt spec [] == lay.structuralOk spec

end ProverAsm.Statement.X64.LayoutTest
