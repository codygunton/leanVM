module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# `Program::new`'s failures (P9): the cuts

The two failure paths, to the return:

- `err` (`.LBB188_132`): the slot's words `-1` and `24`; `drop_glue::<CompiledProgram>` called on
  `compiled`, back at `errD` (`label_132Offset + 6`); then, the stacked buffer's capacity not `0`,
  `free` of its buffer as a tail call (`jmpq *free@GOTPCREL(%rip)`), else the return
  (`.LBB188_326`).
- `err87` (`.LBB188_87`): the slot's words; the capacity not `0`, `free` of the stacked buffer,
  back at `errF` (`.LBB188_89`); then `drop_glue::<CompiledProgram>` as a tail call
  (`jmp drop_glue`).

`jt`: the two conditional jumps the walks take, as a literal (`jumpTable code` would search the
function's 2723 directives in each walk's kernel check).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Err

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The failure's two words in the slot (region `1`): the niche `2^64 - 1` and `bytecodeShape`. -/
def resW : List Write :=
  [⟨1, 0, 8, .lit 18446744073709551615⟩, ⟨1, 8, 8, .lit 24⟩]

/-- After the drop on `err`'s path: the stacked buffer's buffer and capacity, the slot's words. -/
def errD : Cut2 :=
  mk (label_132Offset + 6) [] ([slotW 152 (.var 31), slotW 232 (.var 36)] ++ resW) (dirty := [(1, 0, 16)])

/-- After `free` on `err87`'s path: the slot's words. -/
def errF : Cut2 := mk label_89Offset [] resW (dirty := [(1, 0, 16)])

/-- The jumps of the failure paths: `je .LBB188_326` after the drop, `je .LBB188_89` before the
`free`. -/
def jt : List (Nat × Nat) := [(label_132Offset + 7, label_326Offset), (label_87Offset + 5, label_89Offset)]

/-- The walks' cuts. -/
def cuts : List Nat := [label_132Offset + 6, label_89Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Err
