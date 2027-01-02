module

public import ProverX64V3Clmul.Whir.Project.Calls
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisFlush
public import Elf.X64.Sym.Cfg.Got
public meta import ProverX64V3Clmul.Whir.Project.Calls
public meta import ProverX64V3Clmul.Whir.Kernels.Fold
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisFlush
public meta import Elf.X64.Sym.Cfg.Got

/-!
# `basis::flush`: the cuts

`flush` is called with one ring. If the ring has a pending fold (its tag's low bit), the code copies the 64 elements to the frame, and adds their products with the ring's mass to the ring's 64 sums,
eight at a time. Then it clears the tag and the mass.

The frame (region `0`) has 1904 bytes: the callee's return slot, 1848 of locals and six pushes. Regions: `1` `memcpy`'s GOT slot, `2` the table of the products (ghosts `18`, `19`); the tag `3`,
the mass `4`, the sums `5` (ghosts `20`, `21`, `22`).
-/

namespace ProverX64V3Clmul.Whir.Project.Flush

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk
open ProverAsm.Field.Lanes (tab0 tab1)

set_option Elab.async false

@[expose] public section

def baseW : List Write := [⟨0, 1904, 8, .var 16⟩, ⟨1, 0, 8, .label "memcpy"⟩, ⟨2, 0, 8, .lit tab0⟩, ⟨2, 8, 8, .lit tab1⟩, ⟨2, 16, 8, .lit tab0⟩, ⟨2, 24, 8, .lit tab1⟩]

def L0 : Lay where
  F := 1904
  ro := [(18, 8), (19, 32)]
  labs := [(gotLabel "memcpy", 1), (".LCPI731_0", 2)]
  words := baseW
  al := [24]
  cal := [(2, 5)]

/-- From the pushes on: the saved registers and the mass's address. -/
def L : Lay := { L0 with words := baseW ++ [⟨0, 1896, 8, .var 7⟩, ⟨0, 1888, 8, .var 15⟩, ⟨0, 1880, 8, .var 14⟩, ⟨0, 1872, 8, .var 13⟩, ⟨0, 1864, 8, .var 12⟩, ⟨0, 1856, 8, .var 1⟩,
  ⟨0, 16, 8, .ptr 4 0⟩] }

def owR : List (Nat × Nat) := [(20, 8), (21, 24), (22, 1536)]

def c0 : Cut2 := L0.cut 0 [] [] owR [(.rsp, .ptr 0 1904), (.rdi, .ptr 3 0), (.rsi, .lit 1), (.rdx, .ptr 4 0), (.rcx, .lit 1), (.r8, .ptr 5 0), (.r9, .lit 64), (.rbx, .var 1), (.rbp, .var 7),
  (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)] [] (ret := 46)

/-- After the copy. -/
def c46 : Cut2 := L.cut 46 [] [] owR [(.rsp, .ptr 0 8), (.rbx, .lit 1), (.r12, .ptr 3 0), (.r13, .lit 0), (.r14, .ptr 5 160), (.r15, .ptr 4 0), (.rbp, .ptr 0 480)] []

end

end ProverX64V3Clmul.Whir.Project.Flush
