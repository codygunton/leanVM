module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# `Program::new`'s entry (P0): the cuts

From the entry (`entry`): `n` (`16(%rsi)`) checked for the stacked buffer's `128 n` bytes (the
capacity panic `.LBB188_2`, dead under `ProgramNewPre`'s `n < 2^56`), then `n = 0` to `err` (no
buffer: capacity `0`, buffer `8`), else `calloc(128 n, 1)`, back at `ent2`; a null result to
`.LBB188_2` (`handle_error`, an allocation failure); else, past `.LBB188_7`'s first stores, at
`ent3` with the first instruction (region `11`, its tag below `6`), and the jump through `.LJTI188_0` to its arm.

`jt`: the conditional jumps the walks take, as a literal.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The first instruction's tag, as the dispatch reads it. -/
def tagSym : Sym := .un (.zext .W8) .W32 (.load 11 0 1)

/-- **Back from `calloc`** (`label_3Offset + 9`): RAX its result (ghost `31`), R12 `n` (`30`), R13
`128 n` (`55`), RBX `16 n` (`40`), R14 the compiled program; the slot at `296(%rsp)`. -/
def ent2 : Cut2 :=
  { mk (label_3Offset + 9) [(.rax, .var 31), (.r12, .var 30), (.r13, .var 55), (.rbx, .var 40),
      (.r14, .ptr 2 0)] [] with
    words := baseW ++ [slotW 296 (.ptr 1 0)] }

/-- **The first instruction** (`label_7Offset + 3`, past `movq 8(%r14), %rcx`): RCX the
instruction (region `11`, 48 bytes, base ghost `35`, read-only), RAX the stacked buffer (`31`), R12
`n`, RBX `16 n`, R13 `128 n`, R14 the compiled program; the buffer (`152(%rsp)`), its capacity
(`232(%rsp)`, ghost `36`), `128 n` (`408(%rsp)`). -/
def ent3 : Cut2 :=
  mk (label_7Offset + 3) [(.rcx, .ptr 11 0), (.rax, .var 31), (.r12, .var 30), (.r13, .var 55),
      (.rbx, .var 40), (.r14, .ptr 2 0)]
    [slotW 152 (.var 31), slotW 232 (.var 36), slotW 408 (.var 55)] (extra := [(35, 48)])
    (bounds := [(tagSym, 6)]) (ro := [11])

/-- The walks' cuts: `.LBB188_2` (the panic's block), `ent3`, `err`. -/
def cuts : List Nat := [label_2Offset, label_7Offset + 3, label_132Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Entry
