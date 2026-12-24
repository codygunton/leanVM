module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec3
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec3

/-!
# `drop_glue::<Vec<Coord>>`'s cuts

`ProverX64V3Clmul.Bus.LeafCoordVec3.code` (75 directives): the seven pushes; RBX the buffer, RBP the
length; for each coordinate (the loop at `.LLeafCoordVec3_2`, directive 23) whose tag's low dword is
at least `6` (a `Sum`) a recursive call on its terms' `Vec` (the coordinate plus `8`), which returns
to 28; then (`.LLeafCoordVec3_5`, 29) a tail jump to `free` of the buffer when the capacity is not
`0`, else the return.

The frame (region 0) is the seven pushes and the callee's return slot: 56 bytes below the return
address. Region 1 is the `Vec`'s 24 bytes at RDI (R14), region 2 `free`'s GOT slot, both read only.
At the loop's cuts region 3 is the coordinate `i` (32 bytes, read only, ghost 19), R15 its address
plus `40`.

- `entry` (0);
- `h` (23): the loop's head at coordinate `i`: RBX the buffer (ghost 20), R13 the coordinates left
  after this one (21), R12 `i + 1` (22), RBP the length (23);
- `c` (28): after the recursive call on coordinate `i`'s terms.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafCoordVec3 (code)

set_option Elab.async false

@[expose] public section

/-- The entry: the frame, the `Vec` (RDI, 24 bytes), `free`'s GOT slot; the recursive call returns
to 28. -/
def entry : Cut2 := Cut2.entryGot 56 [(5, 24)] ["free"] 28

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 56, 8, .var 16⟩, ⟨0, 48, 8, .var 7⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩,
    ⟨0, 24, 8, .var 13⟩, ⟨0, 16, 8, .var 12⟩, ⟨0, 8, 8, .var 1⟩]

/-- `free`'s GOT slot (region 2) and its word. -/
def gotW : Write := ⟨2, 0, 8, .label "free"⟩

/-- A loop cut at directive `i`. -/
def loopCut (i : Nat) : Cut2 where
  i := i
  rs := [(17, 64), (5, 24), (18, 8), (19, 32)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .var 20), (.r15, .ptr 3 40), (.r13, .var 21),
    (.r12, .var 22), (.rbp, .var 23)]
  words := pushW ++ [gotW]
  dirty := [(0, 0, 56)]
  labels := [(gotLabel "free", 2)]
  ro := [2, 3]
  ret := 28

/-- The loop's head. -/
def h : Cut2 := loopCut 23

/-- After the recursive call. -/
def c : Cut2 := loopCut 28

/-- The cuts' directives. -/
def cuts : List Nat := [23, 28]

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wH := run code (jumpTable code) cuts h.i h.S

sym_walk wC := run code (jumpTable code) cuts c.i c.S

end ProverAsm.Bus.X64.LayoutOf.CoordDrop
