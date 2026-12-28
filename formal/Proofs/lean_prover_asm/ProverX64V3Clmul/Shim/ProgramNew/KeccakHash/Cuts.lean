module

public import Elf.X64.Sym.Walk

/-!
# `keccak_hash`'s cuts (x86-64)

`keccak_hash(out, data, len)` (RDI, RSI, RDX), ingested as `ProverX64V3Clmul.Isa.HashKeccakHash`. Its
frame is the 536 bytes from 528 below the entry's RSP: its calls' return slot (offset 0), the state
(8 to 207), the last block (216 to 351), copies of the state's lanes 0 to 13 (360 to 471), the five
pushed registers (488 to 527) and its return address (528). After the prologue RSP is the frame's
offset 8.

| symbolic state | directives | what |
|---|---|---|
| `entryS` | `0` to `38` or the call at `79` | the prologue, the whole blocks' count, the zero state |
| `loopS` | `38` to the call at `55` | a block (region 1, at R12) XORed into the rate, `keccak_f` |
| `backS` | `56` to `38` or the call at `79` | the next block; at the end the lanes' copies, `memcpy` |
| `padS` | `80` | the byte after the tail (region 0): `PAD_FIRST` |
| `lastS` | `81` | the block's last byte (region 0): `PAD_LAST` |
| `finS` | `82` to the call at `101` | the last block XORed into the rate, `keccak_f` |
| `outS` | `102` to `ret` | the digest at `out` (region 1), the epilogue |

The byte after the tail is at an index, which the executor places as a region of its own: each `xorb`
is a walk of one directive from a state whose only region is the byte it changes.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `memcpy`'s GOT slot (region 1) and its word. -/
def withMemcpy (rsp : Nat) : SState :=
  (init [536, 8] [(.rsp, .ptr 0 rsp)]
    (aliases := [(.label "memcpy@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "memcpy")

/-- At the entry. -/
def entryS : SState := withMemcpy 528

/-- At the loop's head, the block at region 1. -/
def loopS : SState := init [536, 136] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

/-- After a block's `keccak_f`. -/
def backS : SState := withMemcpy 8

/-- The address `208(%rsp,%r14)`. -/
def padAddr : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r14)) (.lit 208)

/-- After `memcpy`: the byte after the tail (region 0). -/
def padS : SState := init [1] [] (aliases := [(padAddr, (0, 0))])

/-- The address `343(%rsp)`. -/
def lastAddr : Sym := .bin .add .W64 (.reg .rsp) (.lit 343)

/-- After `PAD_FIRST`: the block's last byte (region 0). -/
def lastS : SState := init [1] [] (aliases := [(lastAddr, (0, 0))])

/-- After `PAD_LAST`. -/
def finS : SState := init [536] [(.rsp, .ptr 0 8)]

/-- After the last `keccak_f`, `out` at region 1. -/
def outS : SState := init [536, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The prologue's slots in the frame. -/
def slots : List (Nat × Reg64) := [(520, .r15), (512, .r14), (504, .r13), (496, .r12), (488, .rbx)]

/-- The multiply-high of the length. -/
def mulS : Sym := .bin .mulhi .W64 (.reg .rdx) (.lit 17361641481138401521)

/-- The whole blocks' bytes, as the prologue computes them. -/
def blocksS : Sym :=
  .bin .add .W64 (.bin .and .W64 mulS (.lit 18446744073709551488))
    (.bin .mul .W64 (.bin .shr .W64 mulS (.lit 7)) (.lit 8))

/-- There is a whole block, as the prologue tests it. -/
def blocksC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 blocksS blocksS) (.lit 0))

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
