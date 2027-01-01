module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Runtime.VecVecU8GrowOne
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.VecVecU8GrowOne

/-!
# `RawVec<Vec<u8>>::grow_one`: the cuts

The frame (region `0`) has 64 bytes: the callee's return slot, the callee's result from `16` on, the saved registers from `40` on; the return address is at `64`. Region `1` is the list's capacity and
block.

Ghosts: `19` the new capacity, `20` the result's tag, `21` the new block or the alignment.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

def L0 : Lay where
  F := 64
  ro := []
  words := [⟨0, 64, 8, .var 16⟩]

def L : Lay where
  F := 64
  ro := []
  words := [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 1⟩]

/-- The return of `finish_grow`, and the one of `handle_error`. -/
def iRet : Nat := 18
def iErr : Nat := 32

def c0 : Cut2 := L0.cut 0 [] [] [(5, 16)] [(.rsp, .ptr 0 64), (.rdi, .var 5), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)] [] (aliases := [(.var 5, 1, 0)]) (ret := iRet)

def cR : Cut2 := L.cut iRet [] [] [(5, 16)] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56), (.rbx, .ptr 1 0), (.r14, .var 19), (.r12, .var 12), (.r13, .var 13), (.r15, .var 15)]
  [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .var 21⟩] (aliases := [(.var 5, 1, 0)]) (ret := iErr)

def cuts : List Nat := []

end

end ProverX64V3Clmul.Whir.Open.GrowVecs
