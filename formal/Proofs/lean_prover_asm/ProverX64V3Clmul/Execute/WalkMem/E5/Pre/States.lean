module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData

/-!
# `walk::<Mem>`'s `KECCAK` handler before its inlined `keccak_f` (x86-64): the walks' states

`Op::Keccak { m, tail, b8, cap, out, x, flags }` (`execute.rs:1411`, `.LBB484_586`, directive
3497) up to the inlined `keccak_f` (4237). Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `3497` (`.LBB484_586`) | the entry: the ten offsets to `1888(%rsp)`, the flags to `1928(%rsp)`, `1416`, `1344`, `1348`; the counts (`2208`), reads (`144`) and cells (`2336`) zeroed |
| `3555` (`.LBB484_588`) | cell `c` (RBX `4 c`): `cell_parts`' entry `c`, `at(at(fp, offset)?, step)?` to `2336 + 4 c` |
| `3565`, `3580` | `fp + offset` or the cell past `MAX_CELLS`: `ExecError::new`, back at `3570`, `3585` |
| `3730` (`.LBB484_623`) | the cells done: `out` (R12) to `2080`, `place`'s byte (R15) to `1296` |
| `3736` (`.LBB484_624`) | read `c` (R15 `4 c`, R14 `272 - 16 c`), `Machine::read` inlined, R13 the `Mem` |
| `4151` (`.LBB484_695`) | the reads done: `keccak_input(464(%rsp), flags, 144(%rsp))` |
| `4167` | `Ok`: the lanes to `752(%rsp)`, the fill to `2072`, the push on `keccak_steps` |
| `4237` | the inlined `keccak_f` (`Rounds`) |

Every walk's states are `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`,
then the extra ones.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (keccakCells)

@[expose] public section

/-- No extra region. -/
def sNone : SState := handlerS [] [] [] []

/-- The op's address, RAX plus RCX at the entry. -/
def opA : Sym := .bin .add .W64 (.reg .rax) (.reg .rcx)

/-- At the entry: region `5` the op's 48 bytes (read-only). -/
def sEnt : SState := handlerS [48] [5] [] [] [(opA, 5, 0)]

/-- `cell_parts`' table as known words of region `5`: entry `c`'s operand at `16 c`, its step at
`16 c + 8`. -/
def partsWords : List Write :=
  (List.range 17).flatMap fun c ↦
    [⟨5, 16 * c, 8, .lit (keccakCells.getD c (0, 0)).1⟩,
      ⟨5, 16 * c + 8, 8, .lit (keccakCells.getD c (0, 0)).2⟩]

/-- Cell `c`'s iteration (`3555`): region `5` `cell_parts`' table at its label, RBX `4 c`. -/
def sCellAt (c : Nat) : SState :=
  handlerS [272] [5] [(.rbx, .lit (4 * c))] partsWords [] [(cellPartsLabel, 5)]

/-- Read `c`'s iteration (`3736`): R15 `4 c`, R14 `272 - 16 c`, R13 the `Mem`. -/
def sReadAt (c : Nat) : SState :=
  handlerS [] [] [(.r15, .lit (4 * c)), (.r14, .lit (272 - 16 * c)), (.r13, .ptr 2 0)] []

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
