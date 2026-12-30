module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Iface

/-!
# The climb's cuts

The cuts after `NR` (`.LBB188_218`), a new root:

- `NC` (`.LBB188_218 + 2`): `NR`, the middle entry's capacity stored at `56(%rsp)`; `malloc(464)`
  returns to `NM`.
- `NM` (`.LBB188_218 + 5`): `malloc` returned RAX (ghost `96`).
- `NB` (`.LBB188_218 + 7`): the block not null, the new root (region `13`, 464 bytes).
- `NS` (`.LBB188_343`): `handle_alloc_error(8, 464)`.

The panics `.LBB188_344` (the height plus one overflows) and `.LBB188_345` (the split not at the
root's height) are cuts too, which no run reaches.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The new root's frame words: `NR`'s, the middle entry's capacity at `56(%rsp)`. -/
def ncW : List Write := nrW ++ [slotW 56 (.var 91)]

/-- The new root's registers: the old root in RBX, the split's height in R14, R13's and RBP's. -/
def ncR : List (Reg64 × Sym) := [(.rbx, .ptr 11 0), (.r14, .var 90), (.r13, .var 67), (.rbp, .var 74)]

/-- **`malloc(464)` for the new root** (`.LBB188_218 + 2`). -/
def NC : Cut2 :=
  mk (label_218Offset + 2) ncR ncW (extra := [(69, 368), (95, 368)]) (born := [11, 12])
    (ret := label_218Offset + 5)

/-- **`malloc` returned** (`.LBB188_218 + 5`): RAX ghost `96`. -/
def NM : Cut2 :=
  mk (label_218Offset + 5) ((.rax, .var 96) :: ncR) ncW (extra := [(69, 368), (95, 368)])
    (born := [11, 12])

/-- **The new root's block** (`.LBB188_218 + 7`): region `13`, 464 bytes at ghost `96`. -/
def NB : Cut2 :=
  mk (label_218Offset + 7) ((.rax, .ptr 13 0) :: ncR) ncW
    (extra := [(69, 368), (95, 368), (96, 464)]) (born := [11, 12, 13])

/-- `handle_alloc_error(8, 464)` for the new root. -/
def nrStop : Nat := label_343Offset

/-- The climb's cuts' directives: the insert's, the new root's, the panics and the stops. -/
def ccuts : List Nat :=
  cuts ++ [label_218Offset + 2, label_218Offset + 5, label_218Offset + 7, label_343Offset,
    label_344Offset, label_345Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
