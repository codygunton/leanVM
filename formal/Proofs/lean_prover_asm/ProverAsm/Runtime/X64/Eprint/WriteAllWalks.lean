module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteAll
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteAll
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Stderr::write_all`: the walks

Regions: `0` the frame, 64 bytes below the entry's RSP and the return address; `1` `OS_FUNCTIONS`; read only, `2` and `3` the GOT slots of
`write` and `__errno_location`, `4` the word of `is_interrupted` in std's table, at `16` in it, and `5` the thread's `errno`.

Directives: `20` the call of `write` for the bytes left, `17` the test whether bytes are left, `25` the return of `write`, `38` the
return of `__errno_location`, `42` `OS_FUNCTIONS` set, `46` the return of `is_interrupted`, and `71` the panic for a
count that is too large. `r14` is the number of bytes left, `r15` their
address.
-/

namespace ProverAsm.Runtime.Eprint.WriteAll

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr
open ProverX64V3Clmul.Runtime.StderrWriteAll

set_option Elab.async false

@[expose] public section

/-- The regions' labels. -/
def labs : List (Label × Nat) := [(hrkOsFunctions, 1), (gotLabel "write", 2), (gotLabel "__errno_location", 3)]

/-- The words of the image. -/
def slots : List Write := [⟨2, 0, 8, .label "write"⟩, ⟨3, 0, 8, .label "__errno_location"⟩, ⟨4, 0, 8, .label hrkIsInterrupted⟩]

/-- A cut's state. -/
def cut (regs : List (Reg64 × Sym)) (kn : List Write) : SState := cutS 64 1 [8, 8, 8, 8] regs labs [] [] (slots ++ kn)

/-- RSP in the function's body, `write` in R13 and std's table in RBX. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .label "write"), (.rbx, .label hrkOsTable)]

/-- The return of `__errno_location`. -/
def errS : SState := cutS 64 1 [8, 8, 8, 8, 4] (body ++ [(.rax, .ptr 5 0)]) labs [] [] slots

sym_walk w0 := run code jumpTargets [20] 0 (cut [(.rsp, .ptr 0 64)] [])
sym_walk w17 := run code jumpTargets [20] 17 (cut body [])
sym_walk w20 := run code jumpTargets [] 20 (cut body [])
sym_walk w25 := run code jumpTargets [17, 71] 25 (cut body [])
sym_walk w38 := run code jumpTargets [42] 38 errS
sym_walk w42 := run code jumpTargets [] 42 (cut body [⟨1, 0, 8, .ptr 4 (-16)⟩])
sym_walk w46 := run code jumpTargets [17] 46 (cut body [])

end

end ProverAsm.Runtime.Eprint.WriteAll
