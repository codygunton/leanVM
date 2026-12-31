module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `core::fmt::write` with the writer for `stderr`: the walks

Regions: `0` the frame, 112 bytes below the entry's RSP and the return address; read only, `1` the table's word for `write_str`, at `24` in
the table, `2` the template's byte, `3` the argument, two words. In the frame: `16` the address of `write_str`, `24` to `48` the `Formatter`,
`48` the table, `56` the number of arguments written.

Directives: `30` a piece, its first byte in RAX and its address in R13; `39` the return of `write_str`; `25` the next piece, its address in
R12; `113` the call of an argument's function; `120` its return; `132`, `54` and `65` the forms that no message here has.
-/

namespace ProverAsm.Runtime.Eprint.FmtTo

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr
open ProverX64V3Clmul.Runtime.FmtWrite

set_option Elab.async false

@[expose] public section

/-- A cut's state: the regions `szs` besides the frame and the table's word. -/
def cut (szs : List Nat) (regs : List (Reg64 × Sym)) (als : List (Sym × Nat × Int)) (kn : List Write) : SState :=
  cutS 112 0 (8 :: szs) regs [] [] als (⟨1, 0, 8, .label adapterWriteStr⟩ :: kn)

/-- The frame's words in the function's body, `var 0` arguments written. -/
def body : List Write := [⟨0, 16, 8, .label adapterWriteStr⟩, ⟨0, 48, 8, .ptr 1 (-24)⟩, ⟨0, 56, 8, .var 0⟩]

/-- RSP and RBP in the body. -/
def bodyR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)]

sym_walk w0 := run code jumpTargets [30, 132] 0 (cut [1] [(.rsp, .ptr 0 112), (.rsi, .ptr 1 (-24)), (.rdx, .ptr 2 0)] [] [])
sym_walk w25 := run code jumpTargets [30] 25 (cut [1] (bodyR ++ [(.r12, .ptr 2 0)]) [] body)
sym_walk w30 := run code jumpTargets [54, 65, 113] 30 (cut [] bodyR [] body)
sym_walk w39 := run code jumpTargets [25] 39 (cut [] bodyR [] body)
sym_walk w113 := run code jumpTargets [] 113 (cut [16] bodyR [(.bin .add .W64 (.reg .rbx) (.reg .rax), 2, 0)] (body ++ [⟨2, 0, 8, .var 1⟩, ⟨2, 8, 8, .var 2⟩]))
sym_walk w120 := run code jumpTargets [25] 120 (cut [] bodyR [] body)

end

end ProverAsm.Runtime.Eprint.FmtTo
