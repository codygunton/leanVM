module

public import ProverAsm.Runtime.X64.Topology.Read.IoCut
public meta import ProverAsm.Runtime.X64.Topology.Read.IoCut
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToEnd
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToEnd
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `default_read_to_end::<&std::fs::File>`: the walks

Regions: those of `Read/IoCut.lean`, then `6` the descriptor's 4 bytes and `7` `errno`. The frame is 144 bytes below the
entry's RSP (six pushes, 88 bytes, a callee's return slot). Its slots, from the frame's base: `8` the 24 bytes of
`finish_grow`'s result, `32` the size hint's tag, `40` and `48` the end of the initialized bytes, `56` the address of
the descriptor, `64` the length at the entry, `72` the capacity at the entry, `80` the address of the `Vec`, `88` the
most that one read asks for.

The loop: `66` its head, `76` the probe of a full `Vec`, `100` the growth, `131` the size of the next read, `163` the
read. The returns: `45` and `80` of `small_probe_read`, `115` of `finish_grow`, `169` of `read`, `172` of
`__errno_location`, `181` of `is_interrupted`; `177`: `OS_FUNCTIONS` is std's table. `37` is the first probe,
`171` the call of `__errno_location`.
-/

namespace ProverAsm.Runtime.Topo.Read.ToEnd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.Runtime.ReadToEnd

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [37, 66, 76, 100, 131, 163, 171, 177]

/-- The registers of the body. -/
def regsB : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 136)]

/-- With the address of the `Vec`. -/
def regsV : List (Reg64 × Sym) := (.r13, .ptr 1 0) :: regsB

/-- The frame's word at `56`. -/
def fdW : Write := ⟨0, 56, 8, .ptr 6 0⟩

/-- The frame's word at `80`, where RBP or R13 hold something else. -/
def vecW : Write := ⟨0, 80, 8, .ptr 1 0⟩

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0
  (iocut 144 [4] [(.rsp, .ptr 0 144), (.rsi, .ptr 1 0), (.rdi, .ptr 6 0)])
sym_walk w37 := run code jumpTargets cuts 37 (iocut 144 [4] regsV [] [fdW])
sym_walk w45 := run code jumpTargets cuts 45 (iocut 144 [4] regsV [] [fdW])
sym_walk w66 := run code jumpTargets cuts 66 (iocut 144 [4] regsV [] [fdW])
sym_walk w76 := run code jumpTargets cuts 76 (iocut 144 [4] regsV [] [fdW])
sym_walk w80 := run code jumpTargets cuts 80 (iocut 144 [4] regsV [] [fdW])
sym_walk w100 := run code jumpTargets cuts 100 (iocut 144 [4] regsV [] [fdW])
sym_walk w115 := run code jumpTargets cuts 115 (iocut 144 [4] regsV [] [fdW])
sym_walk w131 := run code jumpTargets cuts 131 (iocut 144 [4] regsV [] [fdW])
sym_walk w163 := run code jumpTargets cuts 163 (iocut 144 [4] regsB [] [fdW, vecW])
sym_walk w169 := run code jumpTargets cuts 169 (iocut 144 [4] regsB [] [fdW, vecW])
sym_walk w171 := run code jumpTargets cuts 171 (iocut 144 [4] regsB [] [fdW, vecW])
sym_walk w172 := run code jumpTargets cuts 172 (iocut 144 [4, 4] ((.rax, .ptr 7 0) :: regsB) [] [fdW, vecW])
sym_walk w177 := run code jumpTargets cuts 177 (iocut 144 [4] regsB [] [fdW, vecW, ⟨2, 0, 8, .label hrkOsTable⟩])
sym_walk w181 := run code jumpTargets cuts 181 (iocut 144 [4] regsB [] [fdW, vecW])

end ProverAsm.Runtime.Topo.Read.ToEnd
