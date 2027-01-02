module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd
public import Elf.X64.Sym.Cfg.Got
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd
public meta import Elf.X64.Sym.Cfg.Got

/-!
# The standard library's `RawVecInner::finish_grow`: the cuts

The frame (region `0`) has 80 bytes: the callees' return slot, the code's 24 bytes, the six saved registers from `32` on; the return address is at `80`. Regions `1` and `2` are the GOT slots of
`malloc` and `realloc`.

Ghosts: `3` the old block, `4` the old capacity, `5` the result, `8` the alignment; `20` the new block's bytes, `21` the new block.

The cuts: `c0` the entry, `c25` the layout is right, `c79` after `realloc`, `c88` after `malloc`; `c90` the new block goes to the result, `c95` the failure does.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowStd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

def L0 : Lay where
  F := 80
  ro := [(18, 8), (34, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "realloc", 2)]
  words := [⟨0, 80, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "realloc"⟩]

/-- From the pushes on: the saved registers. -/
def L : Lay where
  F := 80
  ro := [(18, 8), (34, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "realloc", 2)]
  words := [⟨0, 80, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "realloc"⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩, ⟨0, 48, 8, .var 13⟩,
    ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]

def c0 : Cut2 := L0.cut 0 [] [] [] [(.rsp, .ptr 0 80), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.r8, .var 8), (.r9, .var 9), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12),
  (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)] []

def c25 : Cut2 := L.cut 25 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .var 5), (.rsi, .var 4), (.r15, .var 3), (.r14, .var 20), (.r8, .var 8), (.r13, .lit 1)] [] (ret := 79)

def c56 : Cut2 := L.cut 56 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .var 5), (.r14, .var 20), (.r8, .var 8), (.r13, .lit 1)] [] (ret := 88)

def c79 : Cut2 := L.cut 79 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .var 5), (.rax, .var 21), (.r14, .var 20), (.r13, .lit 1)] [⟨0, 16, 8, .var 8⟩]

def c88 : Cut2 := { c79 with i := 88 }

def c90 : Cut2 := L.cut 90 [] [] [(5, 24)] [(.rsp, .ptr 0 8), (.rbx, .ptr 3 0), (.rax, .var 21), (.r14, .var 20)] [] (aliases := [(.var 5, 3, 0)])

def c95 : Cut2 := L.cut 95 [] [] [(5, 24)] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 3 0), (.r14, .var 20), (.r13, .lit 1)] [⟨0, 16, 8, .var 8⟩] (aliases := [(.var 5, 3, 0)])

def cuts : List Nat := [25, 56, 90, 95]

end

end ProverX64V3Clmul.Whir.Open.GrowStd
