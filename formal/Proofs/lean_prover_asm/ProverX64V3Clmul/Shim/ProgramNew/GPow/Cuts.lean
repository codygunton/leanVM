module

public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `g_pow`'s cuts

`isa::program::g_pow(e)` (`ProverX64V3Clmul.Isa.ProgramGPow.code`, `.Lfunc_begin190` of the pinned
assembly): `pushq %rbx`; if `TABLES`' `Once` word is not `0`, `OnceLock::initialize` (`.LBB190_1`),
`e` kept in RBX; then, `TABLES` built, `e`'s high half `e >> 16` not `0` (`.LBB190_6`): the bounds
checks of `TABLES[0][e & 0xffff]` and `TABLES[1][e >> 16]`, their product (`verifier::field::clmul`
and the reduction); else (`.LBB190_3`) the bounds check of `TABLES[0][e]` and the word. The bounds
checks' panics (`.LBB190_7`, `_10`, `_11`) are dead: each table has `2^16` words.

**The frame** (region `0`, base ghost `17`): the pushed RBX and the calls' return slot, `fsz = 16`
bytes below the return address; RSP `8` above the base past the push. Region `1` is `TABLES`
(56 bytes, a label region, read-only to the function: only its initializer writes it).

**The cuts**:

| cut | directive | what | ghosts |
| --- | --- | --- | --- |
| `entry` | 0 | the call | |
| `ini` | `.LBB190_1 + 3` | back from the initializer | `20` `e` (RBX) |
| `lo b` | `.LBB190_6 + 9` | both bounds checks passed | `21` `e & 0xffff` (RDI), `22` `e >> 16` (RAX) |
| `cl` | `.LBB190_6 + 14` | back from `clmul` | `25`, `26` its low and high words |
| `l3 b` | `.LBB190_3 + 5` | the bounds check passed, `e < 2^16` | `21` `e` (RDI) |

`lo b` has the two tables' buffers as regions `2`, `3` (base ghosts `23`, `24`, `2^19` bytes each,
read-only, aliased by the loads of `TABLES + 8` and `TABLES + 32`), `l3 b` the first as region `2`;
born unless `TABLES` was built at the entry (`b`), a buffer then handed out by the initializer.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.GPow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramGPow
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

set_option Elab.async false

@[expose] public section

/-- The frame: the pushed RBX and the calls' return slot. -/
abbrev fsz : Nat := 16

/-- `TABLES`, region `1`. -/
def tabLabs : List (Label × Nat) := [(gPowTablesLabel, 1)]

/-- **The entry**: the frame and `TABLES`; the initializer returns to `ini`. -/
def entry : Cut2 := Cut2.entry fsz [] [(gPowTablesLabel, 56)] [] (label_1Offset + 3)

/-- The return address and the pushed RBX. -/
def frameW : List Write := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var Reg64.rbx.idx⟩]

/-- The callee-saved registers the function never writes: the caller's. -/
def savedR : List (Reg64 × Sym) :=
  [Reg64.rbp, .r12, .r13, .r14, .r15].map fun r ↦ (r, .var r.idx)

/-- A cut past the push at directive `i`: the frame and `TABLES`, and the cut's own `extra` regions
(from `2`); RSP past the push; the frame's words; memory changed since the entry in the frame and
`TABLES`; the callee-saved registers but RBX the caller's (`savedR`); `TABLES` read-only past the
initializer. -/
def gcut (i : Nat) (regs : List (Reg64 × Sym)) (extra : List (Nat × Nat) := [])
    (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := [])
    (ro : List Nat := []) (born : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := [(17, fsz + 8), (18, 56)] ++ extra
  regs := (.rsp, .ptr 0 8) :: savedR ++ regs
  words := frameW
  aliases := aliases
  bounds := bounds
  dirty := [(0, 0, fsz), (1, 0, 56)]
  born := born
  labels := tabLabs
  ro := 1 :: ro

/-- **Back from `TABLES`' initializer**: RBX `e` (ghost `20`). -/
def ini : Cut2 := gcut (label_1Offset + 3) [(.rbx, .var 20)]

/-- **Both bounds checks passed** (`TABLES` built, `e >> 16` not `0`): RDI `e & 0xffff` (ghost `21`),
RAX `e >> 16` (ghost `22`), both below `2^16`; the tables' buffers regions `2`, `3`. -/
def lo (b : Bool) : Cut2 :=
  gcut (label_6Offset + 9) [(.rdi, .var 21), (.rax, .var 22)] (extra := [(23, 2 ^ 19), (24, 2 ^ 19)])
    (aliases := [(.load 1 8 8, 2, 0), (.load 1 32 8, 3, 0)])
    (bounds := [(.var 21, 2 ^ 16), (.var 22, 2 ^ 16)]) (ro := [2, 3])
    (born := if b then [] else [2, 3]) (ret := label_6Offset + 14)

/-- **Back from `clmul`**: RAX and RDX its words (ghosts `25`, `26`). -/
def cl : Cut2 := gcut (label_6Offset + 14) [(.rax, .var 25), (.rdx, .var 26)]

/-- **The bounds check passed** (`TABLES` built, `e < 2^16`): RDI `e` (ghost `21`), below `2^16`;
the first table's buffer region `2`. -/
def l3 (b : Bool) : Cut2 :=
  gcut (label_3Offset + 5) [(.rdi, .var 21)] (extra := [(23, 2 ^ 19)])
    (aliases := [(.load 1 8 8, 2, 0)]) (bounds := [(.var 21, 2 ^ 16)]) (ro := [2])
    (born := if b then [] else [2])

/-- The directives the walks stop at: the cuts and the panics' blocks, which the walks show
unreachable. -/
def cuts : List Nat :=
  [label_1Offset + 3, label_6Offset + 9, label_6Offset + 14, label_3Offset + 5, label_7Offset,
    label_10Offset, label_11Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.GPow
