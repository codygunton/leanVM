module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import ProverAsm.Runtime.X64.Fmt.Disp
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Formatter::pad` without options, and `Display` of `String` and `str`, for any writer: the walks

`p0`: `pad` with no width and no precision: region `0` is its frame, 88 bytes below the entry's RSP and the return address; read only, `1` is
the table's word for `write_str`, at `24` in the table, and `2` the `Formatter`. It jumps to `write_str`.

`s0`, `c0`, `v0`: the three functions of a text: region `0` is the return address, read only `1` the text's address and length. They jump to `pad`.
-/

namespace ProverAsm.Runtime.Eprint.StrTo

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr

set_option Elab.async false

@[expose] public section

/-- `pad`'s `Formatter`, without options, and the table's word. -/
def fmtK : List Write := [⟨1, 0, 8, .label adapterWriteStr⟩, ⟨2, 0, 8, .var 0⟩, ⟨2, 8, 8, .ptr 1 (-24)⟩, ⟨2, 16, 4, .lit 0x60000020⟩]

/-- The state at the entry of a text's function, the words at `o` in the value. -/
def txt (o : Nat) : SState := cutS 0 0 [o + 16] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] [] [] [⟨1, o, 8, .var 0⟩, ⟨1, o + 8, 8, .var 1⟩]

sym_walk p0 := run ProverX64V3Clmul.Runtime.FmtPad.code ProverX64V3Clmul.Runtime.FmtPad.jumpTargets [] 0
  (cutS 88 0 [8, 24] [(.rsp, .ptr 0 88), (.rdi, .ptr 2 0)] [] [] [] fmtK)
sym_walk s0 := run ProverX64V3Clmul.Runtime.FmtString.code ProverX64V3Clmul.Runtime.FmtString.jumpTargets [] 0 (txt 8)
sym_walk c0 := run ProverX64V3Clmul.Runtime.FmtStrCore.code ProverX64V3Clmul.Runtime.FmtStrCore.jumpTargets [] 0 (txt 0)
sym_walk v0 := run ProverX64V3Clmul.Runtime.FmtStrVerifier.code ProverX64V3Clmul.Runtime.FmtStrVerifier.jumpTargets [] 0 (txt 0)

end

end ProverAsm.Runtime.Eprint.StrTo
