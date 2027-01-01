module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddMerkleOpening
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddMerkleOpening

/-!
# `ProverState::add_merkle_opening`: the cuts

The frame (region `0`) has 32 bytes: the callee's return slot and three saved registers. Region `1` is the opening's `Vec`; then, written, the openings' vector, in the `ProverState` at `264`.

Ghosts: `5` the `ProverState`, `4` the opening's `Vec`, `18` the openings' vector; `19` its length, `20` its capacity, `21` its buffer, `22` the place of the new element.

The cuts: `c0` the entry, `c11` there is room, `c11b` the same after the vector grew.
-/

namespace ProverX64V3Clmul.Whir.Open.AddOpening

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

def L0 : Lay where
  F := 32
  ro := [(4, 24)]
  words := [⟨0, 32, 8, .var 16⟩]

def L : Lay where
  F := 32
  ro := [(4, 24)]
  words := [⟨0, 32, 8, .var 16⟩, ⟨0, 24, 8, .var 15⟩, ⟨0, 16, 8, .var 14⟩, ⟨0, 8, 8, .var 1⟩]

def c0 : Cut2 := L0.cut 0 [] [] [(18, 24)] [(.rsp, .ptr 0 32), (.rdi, .var 5), (.rsi, .var 4), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  [⟨2, 0, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩, ⟨2, 16, 8, .var 19⟩] (aliases := [(.var 4, 1, 0), (.var 5, 2, -264)]) (ret := 11)

def regsV : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 4), (.r14, .var 5), (.r15, .var 19), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13)]

def c11 : Cut2 := L.cut 11 [] [] [(18, 24)] regsV [⟨2, 0, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩] (aliases := [(.var 4, 1, 0), (.var 5, 2, -264)])

/-- The place of the new element is a part of the vector's block. -/
def c13 : Cut2 := L.cut 13 [] [] [(18, 24), (22, 24)] (regsV ++ [(.rax, .var 21)]) [⟨2, 0, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩]
  (aliases := [(.var 4, 1, 0), (.var 5, 2, -264), (.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 19) (.lit 2))) (.lit 8)), 3, 0)])

def cuts : List Nat := [11, 13]

end

end ProverX64V3Clmul.Whir.Open.AddOpening
