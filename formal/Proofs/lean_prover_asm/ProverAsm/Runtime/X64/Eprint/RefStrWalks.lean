module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtRefString
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtRefString
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `<&String as Display>::fmt`, for any writer: the walk

`r0`: region `0` is the return address, read only `1` is the cell at RDI that holds the address of the `String`, `2` the `String` (its capacity, its text's
address at `8`, its length at `16`). The function loads the text's address and length from the `String` and jumps to `Formatter::pad`.
-/

namespace ProverAsm.Runtime.Eprint.RefStr

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr

set_option Elab.async false

@[expose] public section

/-- The state at the entry: the cell's word is the `String`'s address, the `String`'s words are the text's address and length. -/
def entry : SState :=
  cutS 0 0 [8, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] [] [(.var 0, 2, 0)] [⟨1, 0, 8, .var 0⟩, ⟨2, 8, 8, .var 1⟩, ⟨2, 16, 8, .var 2⟩]

sym_walk r0 := run ProverX64V3Clmul.Runtime.FmtRefString.code ProverX64V3Clmul.Runtime.FmtRefString.jumpTargets [] 0 entry

end

end ProverAsm.Runtime.Eprint.RefStr
