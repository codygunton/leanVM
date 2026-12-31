module

public import ProverAsm.Runtime.X64.Topology.Str.Kit
public meta import ProverAsm.Runtime.X64.Topology.Str.Kit
public import Bridge.ProverX64V3Clmul.Code.Std.TrimMatchesIsWhitespace
public meta import Bridge.ProverX64V3Clmul.Code.Std.TrimMatchesIsWhitespace
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The copy of `str::trim_matches` in `parallel`: the walks

Those of `Str/TrimWalks.lean`; the code differs from the copy in `std` in one register.

Regions, all read only but for the entry's pushes: `0` the frame, 16 bytes and the return address; `1` the table
`WHITESPACE_MAP`; `2` the bytes of one character.

The cuts of the loop over the first characters: `22` at a character, `65` past it, its value in R9, `19` it is white.
Then `107`, the rest of the string after the first character that is not white. The loop over the last characters:
`123` at a character's end, `166` before it, its value in R10, `120` it is white, `194` it is not. `197` is the return.
At `22` and `123` the walk is one per width of the character: a path that reads more bytes than the character has is
stuck, and its conditions are false of the character's bytes.
-/

namespace ProverAsm.Runtime.Topo.TrimPar

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Std.TrimMatchesIsWhitespace

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [19, 22, 65, 107, 120, 123, 166, 194, 197]

/-- A state without a character's bytes. -/
def cut (bds : List (Sym × Nat)) (regs : List (Reg64 × Sym)) : SState :=
  roCut [24, 256] ((.rsp, .ptr 0 0) :: regs) [(whiteMap, 1)] bds

/-- A state with the `w` bytes of a character. -/
def cutC (w : Nat) (regs : List (Reg64 × Sym)) : SState :=
  roCut [24, 256, w] ((.rsp, .ptr 0 0) :: regs) [(whiteMap, 1)]

/-- The low byte of `r` is below 256: the index into the table. -/
def low8 (r : Reg64) : List (Sym × Nat) := [(.un (.zext .W8) .W32 (.reg r), 256)]

/-- The entry: the frame is written. -/
def entry : SState := { init [24, 256] [(.rsp, .ptr 0 16)] [(whiteMap, 1)] with roRegions := [1] }

/-- The table's address in R8. -/
def mapR8 : Reg64 × Sym := (.r8, .label whiteMap)

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 entry
sym_walk w19 := run code jumpTargets cuts 19 (cut [] [])
sym_walk w22a := run code jumpTargets cuts 22 (cutC 1 [(.rsi, .ptr 2 0)])
sym_walk w22b := run code jumpTargets cuts 22 (cutC 2 [(.rsi, .ptr 2 0)])
sym_walk w22c := run code jumpTargets cuts 22 (cutC 3 [(.rsi, .ptr 2 0)])
sym_walk w22d := run code jumpTargets cuts 22 (cutC 4 [(.rsi, .ptr 2 0)])
sym_walk w65 := run code jumpTargets cuts 65 (cut (low8 .r9) [mapR8])
sym_walk w107 := run code jumpTargets cuts 107 (cut [] [])
sym_walk w120 := run code jumpTargets cuts 120 (cut [] [])
sym_walk w123a := run code jumpTargets cuts 123 (cutC 1 [(.rdi, .ptr 2 1)])
sym_walk w123b := run code jumpTargets cuts 123 (cutC 2 [(.rdi, .ptr 2 2)])
sym_walk w123c := run code jumpTargets cuts 123 (cutC 3 [(.rdi, .ptr 2 3)])
sym_walk w123d := run code jumpTargets cuts 123 (cutC 4 [(.rdi, .ptr 2 4)])
sym_walk w166 := run code jumpTargets cuts 166 (cut (low8 .r10) [mapR8])
sym_walk w194 := run code jumpTargets cuts 194 (cut [] [])
sym_walk w197 := run code jumpTargets cuts 197 (cut [] [])

end ProverAsm.Runtime.Topo.TrimPar
