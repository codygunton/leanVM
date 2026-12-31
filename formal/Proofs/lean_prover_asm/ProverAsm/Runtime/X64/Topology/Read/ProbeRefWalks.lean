module

public import ProverAsm.Runtime.X64.Topology.Read.IoCut
public meta import ProverAsm.Runtime.X64.Topology.Read.IoCut
public import Bridge.ProverX64V3Clmul.Code.Runtime.SmallProbeRef
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.SmallProbeRef
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `small_probe_read::<&std::fs::File>`: the walks

Regions: those of `Read/IoCut.lean`, then `6` the descriptor's 4 bytes, `7` the GOT slot of `memcpy`, `8` `errno`. The
frame is 96 bytes below the entry's RSP (six pushes, 40 bytes, a callee's return slot); the buffer of 32 bytes is at
`8`, the address of the `Vec` at `40`.

`17` is the read loop's head, `23` `read`'s return, `26` that of `__errno_location`, `30` where `OS_FUNCTIONS` is std's
table, `34` the return of `is_interrupted`, `90` that of `do_reserve_and_handle`; at `52` the `Vec` has room, at `83`
it has not, at `58` the bytes are copied; `25` is the call of `__errno_location`, `77` the stop.
-/

namespace ProverAsm.Runtime.Topo.Read.ProbeRef

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.Runtime.SmallProbeRef

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [17, 25, 30, 52, 58, 77, 83]

/-- The registers in the loop. -/
def regsL : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .ptr 0 88), (.r12, .label hrkOsTable), (.r13, .label "read"),
    (.r14, .label "__errno_location"), (.r15, .ptr 6 0)]

/-- The registers after it. -/
def regsM : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 88), (.r14, .ptr 1 0)]

/-- The label of the walk's own region. -/
def lx : List (Label × Nat) := [(gotLabel "memcpy", 7)]

/-- Its word, `memcpy`. -/
def cpyW : Write := ⟨7, 0, 8, .label "memcpy"⟩

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 (iocut 96 [4, 8] [(.rsp, .ptr 0 96), (.rsi, .ptr 1 0), (.rdi, .ptr 6 0)]
    lx [cpyW])
sym_walk w17 := run code jumpTargets cuts 17 (iocut 96 [4, 8] regsL lx [cpyW])
sym_walk w23 := run code jumpTargets cuts 23 (iocut 96 [4, 8] regsL lx [cpyW, ⟨0, 40, 8, .ptr 1 0⟩])
sym_walk w25 := run code jumpTargets cuts 25 (iocut 96 [4, 8] regsL lx [cpyW])
sym_walk w26 := run code jumpTargets cuts 26 (iocut 96 [4, 8, 4] ((.rax, .ptr 8 0) :: regsL) lx [cpyW])
sym_walk w30 := run code jumpTargets cuts 30 (iocut 96 [4, 8] regsL lx [cpyW, ⟨2, 0, 8, .label hrkOsTable⟩])
sym_walk w34 := run code jumpTargets cuts 34 (iocut 96 [4, 8] regsL lx [cpyW])
sym_walk w77 := run code jumpTargets cuts 77 (iocut 96 [4, 8] [(.rsp, .ptr 0 8)] lx [cpyW])
sym_walk w83 := run code jumpTargets cuts 83 (iocut 96 [4, 8] regsM lx [cpyW])
sym_walk w90 := run code jumpTargets cuts 90 (iocut 96 [4, 8] regsM lx [cpyW])
sym_walk w52 := run code jumpTargets cuts 52 (iocut 96 [4, 8] regsM lx [cpyW])
sym_walk w58 := run code jumpTargets cuts 58 (iocut 96 [4, 8] regsM lx [cpyW])

end ProverAsm.Runtime.Topo.Read.ProbeRef
