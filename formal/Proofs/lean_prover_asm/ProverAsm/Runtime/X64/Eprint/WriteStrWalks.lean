module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteStr
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteStr
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Adapter<StderrLock>::write_str`: the walks

Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the writer's error, at `8` in it; `2` the borrow flag of
`stderr`, at `16` in it; `3` `OS_FUNCTIONS`; read only, `4` the writer's first word and `5` the word it is the address of, which holds
`stderr`'s address.

`w0`: from the entry to the call of `write_all`, the flag taken. `w14`: from its return, RAX its result, to the return. `var 0` is the result.
-/

namespace ProverAsm.Runtime.Eprint.WriteStr

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr
open ProverX64V3Clmul.Runtime.StderrWriteStr

set_option Elab.async false

@[expose] public section

/-- A cut's state, the writer's address in the register `r`. -/
def cut (r : Reg64) (regs : List (Reg64 × Sym)) (kn : List Write) : SState :=
  cutS 48 3 [8, 8, 8, 8, 8] regs [] [] [(.reg r, 4, 0), (.bin .add .W64 (.reg r) (.lit 8), 1, 0)]
    ([⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 2 (-16)⟩, ⟨1, 0, 8, .lit 0⟩] ++ kn)

sym_walk w0 := run code jumpTargets [] 0 (cut .rdi [(.rsp, .ptr 0 48)] [⟨2, 0, 8, .lit 0⟩])
sym_walk w14 := run code jumpTargets [] 14 (cut .rbx [(.rsp, .ptr 0 8), (.r15, .ptr 2 (-16))] [⟨2, 0, 8, .lit 18446744073709551615⟩])

end

end ProverAsm.Runtime.Eprint.WriteStr
