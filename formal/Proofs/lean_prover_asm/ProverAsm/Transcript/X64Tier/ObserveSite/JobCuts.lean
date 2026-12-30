module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `add_scalar` inlined into `leaf::prove_balance`: the cuts of a job's value and of a table's value

For each fragment `cO` is the start, whose walk ends at the call of `observe`, and `cS` its return, whose walk ends at
the call of `send`: 5274, 5277 to 5284 for a job's value (`Job`), 5552, 5561 to 5568 for a table's value (`Share`).
Region 0 is the callee's return slot and the frame's 2528 bytes, so the slot `o(%rsp)` is its offset `o + 8`. The ghosts
are `ghosts`'.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## A job's value -/

namespace Job

/-- The cuts' directives: the two calls' returns. -/
def cuts : List Nat := [5277, 5284]

/-- The registers the fragment keeps. -/
def keptS : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 26), (.r14, .var 27),
    (.r15, .var 28)]

/-- The frame's words that both walks read: the scalar and the `ProverState`'s address. -/
def wordsS : List Write :=
  [⟨0, 1256, 8, .var 23⟩, ⟨0, 1264, 8, .var 24⟩, ⟨0, 1272, 8, .var 25⟩, ⟨0, 2528, 8, .var 19⟩]

/-- **The start.** -/
def cO : Cut2 where
  i := 5274
  rs := [(17, 2536)]
  regs := keptS
  words := wordsS
  ret := 5277

/-- **After `observe`**: `1248(%rsp)` and `272(%rsp)` are 16-byte aligned. -/
def cS : Cut2 where
  i := 5277
  rs := [(17, 2536)]
  regs := keptS
  words := wordsS
  bounds := [alignFactAt 0 1256 16, alignFactAt 0 280 16]
  ret := 5284

/-- What the first walk writes: the return slot. -/
def limO : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- What the second walk writes: the return slot and the spilled scalar. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 280, 304)]

/-- The registers at the call of `observe`. -/
def argsO : List (Reg64 × Sym) := [(.rdi, .var 19), (.rsi, .ptr 0 1256), (.rsp, .ptr 0 0)]

/-- The registers at the call of `send`. -/
def argsS : List (Reg64 × Sym) := [(.rdi, .var 19), (.rsi, .ptr 0 280), (.rsp, .ptr 0 0)]

end Job

/-! ## A table's value -/

namespace Share

/-- The cuts' directives: the two calls' returns. -/
def cuts : List Nat := [5561, 5568]

/-- The registers the fragment keeps: RBX has the scalar's third word. -/
def keptS : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 20), (.rbx, .var 25), (.r12, .var 22), (.r13, .var 26), (.r15, .var 28)]

/-- **A cut** at `i` with the callee's return `r`: the scalar's first two words and the `ProverState`'s address in the
frame, `208(%rsp)` and `272(%rsp)` 16-byte aligned. -/
def cutAt (i r : Nat) : Cut2 where
  i := i
  rs := [(17, 2536)]
  regs := keptS
  words := [⟨0, 216, 8, .var 23⟩, ⟨0, 224, 8, .var 24⟩, ⟨0, 2528, 8, .var 19⟩]
  bounds := [alignFactAt 0 216 16, alignFactAt 0 280 16]
  ret := r

/-- **The start.** -/
def cO : Cut2 := cutAt 5552 5561

/-- **After `observe`.** -/
def cS : Cut2 := cutAt 5561 5568

/-- What both walks write: the return slot and the spilled scalar. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 280, 304)]

/-- What the first walk writes: also the count at `32(%rsp)`. -/
def limO : List (Nat × Nat × Nat) := limS ++ [(0, 40, 48)]

/-- The registers at both calls. -/
def argsS : List (Reg64 × Sym) := [(.rdi, .var 19), (.rsi, .ptr 0 280), (.rsp, .ptr 0 0)]

end Share

end

end ProverAsm.Transcript.X64Tier.ObserveSite
