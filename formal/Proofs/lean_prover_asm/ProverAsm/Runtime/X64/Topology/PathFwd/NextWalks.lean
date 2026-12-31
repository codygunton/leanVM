module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathNext
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathNext
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `<Components as Iterator>::next`: the walks

`next(out, comps)` (RDI, RSI) takes the first component off a path. Regions: `0` the frame, 32 bytes below the
entry's RSP and the return address; `1` the first 24 bytes of the result; `2` the `Components`, 59 bytes; read only,
`3` a window of the path's bytes where a walk reads them.

The code is one loop, compiled twice: `A` for a path with a root (`.LBB976_7`), `B` for one without (`.LBB976_27`).
The cuts, by directive: `24` past the tests of `front` and `back`; `A`'s then `B`'s: `38` and `105` the loop's head;
`44` and `119` the scan for a `/`; `63` and `150` the scan's end at a nonempty piece; `82` and `170` the piece
classified; and `132` the start of a path without a root.
-/

namespace ProverAsm.Runtime.Topo.PathNext

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.Topo.PathBack (cutS)
open ProverX64V3Clmul.Runtime.PathNext

set_option Elab.async false

@[expose] public section

/-- A state without a window of the path. -/
def st0 (regs : List (Reg64 × Sym)) (kn : List Write) : SState := cutS [40, 24, 59] [] regs [] kn

/-- A state with a window of `w` bytes of the path at the address `x`. -/
def st1 (w : Nat) (x : Sym) (regs : List (Reg64 × Sym)) : SState := cutS [40, 24, 59, w] [3] regs [(x, 3, 0)]

/-- The entry, `front` at `f` (`1` or `2`), `back` at `2`. -/
def entryS (f : Nat) : SState :=
  st0 [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [⟨2, 56, 1, .lit f⟩, ⟨2, 57, 1, .lit 2⟩]

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 24), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]

/-- `B`'s registers: R8 is `back`. -/
def bodyB : List (Reg64 × Sym) := body ++ [(.r8, .lit 2)]

/-- Past the tests: R10 is `front`; the root flag `h`. -/
def startS (f h : Nat) : SState := st0 (bodyB ++ [(.r10, .lit f)]) [⟨2, 58, 1, .lit h⟩]

/-- The walks' cuts. -/
def cuts : List Nat := [24, 38, 44, 63, 82, 105, 119, 132, 150, 170]

sym_walk wE1 := run code jumpTargets cuts 0 (entryS 1)
sym_walk wE2 := run code jumpTargets cuts 0 (entryS 2)

sym_walk w24a := run code jumpTargets cuts 24 (startS 1 1)
sym_walk w24b := run code jumpTargets cuts 24 (startS 1 0)
sym_walk w24c := run code jumpTargets cuts 24 (startS 2 1)
sym_walk w24d := run code jumpTargets cuts 24 (startS 2 0)

sym_walk w38 := run code jumpTargets cuts 38 (st0 body [])
sym_walk w44 := run code jumpTargets cuts 44 (st1 1 (.bin .add .W64 (.reg .r9) (.reg .r8)) body)
sym_walk w63 := run code jumpTargets cuts 63 (st0 body [])
sym_walk w63a := run code jumpTargets cuts 63 (st1 1 (.reg .r9) (body ++ [(.r8, .lit 1)]))
sym_walk w63b := run code jumpTargets cuts 63 (st1 2 (.reg .r9) (body ++ [(.r8, .lit 2)]))
sym_walk w82 := run code jumpTargets cuts 82 (st0 body [])

sym_walk w105 := run code jumpTargets cuts 105 (st0 bodyB [])
sym_walk w119 := run code jumpTargets cuts 119 (st1 1 (.bin .add .W64 (.reg .rax) (.reg .rdx)) bodyB)
sym_walk w150 := run code jumpTargets cuts 150 (st0 bodyB [])
sym_walk w150a := run code jumpTargets cuts 150 (st1 1 (.reg .rax) (bodyB ++ [(.rdx, .lit 1)]))
sym_walk w150b := run code jumpTargets cuts 150 (st1 2 (.reg .rax) (bodyB ++ [(.rdx, .lit 2)]))
sym_walk w170 := run code jumpTargets cuts 170 (st0 bodyB [])

sym_walk w132 := run code jumpTargets cuts 132 (st0 (bodyB ++ [(.r9, .lit 0), (.rdx, .lit 0)]) [])
sym_walk w132a := run code jumpTargets cuts 132
  (st1 1 (.reg .rax) (bodyB ++ [(.r9, .lit 1), (.rdx, .lit 1)]))
sym_walk w132b := run code jumpTargets cuts 132 (st1 2 (.reg .rax) bodyB)

end

end ProverAsm.Runtime.Topo.PathNext
