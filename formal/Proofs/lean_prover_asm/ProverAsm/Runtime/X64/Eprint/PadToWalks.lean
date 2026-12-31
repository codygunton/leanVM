module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Formatter::pad_integral` without options, for any writer: the walks

`pad_integral`: region `0` is the frame, 128 bytes below the entry's RSP and the return address; read only, `1` is the table's word for
`write_str`, at `24` in the table, and `2` the `Formatter`. `w0` goes to the call of `write_prefix`, `w51` from its return, RAX `0`, to the
jump to `write_str`. Directive `78` is the way for a width.

`write_prefix`: region `0` is its frame, 40 bytes. With no sign and no prefix it returns `0`.
-/

namespace ProverAsm.Runtime.Eprint.PadTo

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr

set_option Elab.async false

@[expose] public section

/-- `pad_integral`'s `Formatter`, without options, and the table's word. -/
def fmtK : List Write :=
  [⟨1, 0, 8, .label adapterWriteStr⟩, ⟨2, 0, 8, .var 0⟩, ⟨2, 8, 8, .ptr 1 (-24)⟩, ⟨2, 16, 4, .lit 0x60000020⟩, ⟨2, 20, 2, .lit 0⟩]

sym_walk w0 := run ProverX64V3Clmul.Runtime.FmtPadIntegral.code ProverX64V3Clmul.Runtime.FmtPadIntegral.jumpTargets [78] 0
  (cutS 128 0 [8, 24] [(.rsp, .ptr 0 128), (.rdi, .ptr 2 0), (.rsi, .lit 1), (.rcx, .lit 0)] [] [] [] fmtK)
sym_walk w51 := run ProverX64V3Clmul.Runtime.FmtPadIntegral.code ProverX64V3Clmul.Runtime.FmtPadIntegral.jumpTargets [] 51
  (cutS 128 0 [8, 24] [(.rsp, .ptr 0 8), (.rax, .lit 0), (.r14, .ptr 1 (-24))] [] [] [] fmtK)
sym_walk p0 := run ProverX64V3Clmul.Runtime.FmtWritePrefix.code ProverX64V3Clmul.Runtime.FmtWritePrefix.jumpTargets [] 0
  (cutS 40 0 [] [(.rsp, .ptr 0 40), (.rdx, .lit 4294967295), (.rcx, .lit 0)] [] [] [] [])

end

end ProverAsm.Runtime.Eprint.PadTo
