module

public import ProverX64V3Clmul.Whir.Ends
public import Bridge.ProverAsm.Statement.Whir.Layout
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverX64V3Clmul.Code.Std.SpecFromIterNestedFromIter

/-!
# `Vec<u8>::from_iter(tokens.into_iter().rev().flatten())` of `pcs`: its contract (x86-64)

The opening collects its tokens, byte strings, from the last to the first. The bytes of `tokens.into_iter().rev().flatten()` go into one new `Vec<u8>`. The call takes the
tokens' vector and each token: it frees all their blocks.

- `Args`: the vector's buffer and its tokens. `JoinPre`: the entry, the iterator before its first step. `JoinPost`: the return.
- `JoinSpec`: the contract. The ends besides the return are the refused `malloc` and the refused growth of the new vector (`joinStage`).
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt LiveSwap)
open ProverAsm.Statement.Whir (VecBytesAt)

@[expose] public section

/-- The vector's capacity and buffer, and its tokens, each with its own. -/
structure Args where
  buf : VecHdr
  toks : List (VecHdr × List UInt8)

/-- The blocks that the call takes: the vector's buffer and the tokens'. -/
def Args.blocks (a : Args) : List (BitVec 64 × Nat) := a.buf.block 24 ++ a.toks.flatMap fun t ↦ t.1.block 1

/-- The joined bytes, the last token first. -/
def Args.bytes (a : Args) : List UInt8 := a.toks.reverse.flatMap (·.2)

/-- **The entry of `from_iter`**, with `S` bytes of stack: the calling rule, the runtime at `σ`; the result's 24 bytes at RDI; at RSI the 96 bytes of the iterator, that of a whole
vector: its buffer, the next token, which is the first, the capacity, the tokens' end, and no token begun at either end (the words at `32` and `64` are `0`, and then the three words after each are any);
the tokens, each in its own block. `some`: there is a token, and none is empty, so the code never drops an iterator without a byte. Conditions not shown together: no example state meets the whole entry. All blocks are live, and all regions are apart. `few`: the bytes are so few that no growth overflows its layout, which would be a panic. -/
structure JoinPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  result : Mapped m.dmem (reg m .rdi) 24
  iter : Mapped m.dmem (reg m .rsi) 96
  buf : WordAt m.dmem (reg m .rsi) 8 a.buf.ptr.toNat
  next : WordAt m.dmem (off (reg m .rsi) 8) 8 a.buf.ptr.toNat
  cap : WordAt m.dmem (off (reg m .rsi) 16) 8 a.buf.cap.toNat
  stop : WordAt m.dmem (off (reg m .rsi) 24) 8 (off a.buf.ptr (24 * a.toks.length)).toNat
  front : WordAt m.dmem (off (reg m .rsi) 32) 8 0
  back : WordAt m.dmem (off (reg m .rsi) 64) 8 0
  bufNZ : a.buf.ptr ≠ 0
  len : a.toks.length ≤ a.buf.cap.toNat
  toks : ∀ i (h : i < a.toks.length), VecHdrAt m.dmem (off a.buf.ptr (24 * i)) a.toks[i].1 a.toks[i].2.length ∧ a.toks[i].1.ptr ≠ 0 ∧
    a.toks[i].1.cap.toNat < 2 ^ 63 ∧ BytesAt m.dmem a.toks[i].1.ptr a.toks[i].2
  live : ∀ b ∈ a.blocks, b ∈ σ.live
  some : a.toks ≠ [] ∧ ∀ t ∈ a.toks, 0 < t.2.length
  few : a.bytes.length < 2 ^ 51
  apart : Regions σ m S ([(reg m .rdi, 24), (reg m .rsi, 96)] ++ a.blocks)

/-- **The return of `from_iter`**: at RDI the `Vec<u8>` of the joined bytes. Its buffer, if it has one, is a new live block; the blocks of the tokens and of their vector are gone,
and no other block came or went. Memory changed in the result, the iterator, these blocks and what the runtime may change. -/
def JoinPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (m m' : MachineData) : Prop :=
  ∃ σ' ptr cap, let new := if cap = 0 then [] else [(ptr, cap)]
    RtPostRel rt S σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi) 96 p ∨ InRegions a.blocks p) (InRegions a.blocks) m m' ∧
    (∀ p, InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi) 96 p → ¬ σ'.own p) ∧ VecBytesAt m'.dmem (reg m .rdi) ptr cap a.bytes ∧
    LiveSwap σ σ' a.blocks new ∧ (∀ b ∈ new, Handed S σ σ' (InRegions a.blocks) m m' b.1 b.2) ∧ m'.df = false

/-- **The function's calls that may be refused**: its `malloc`, and the growth of the new vector. -/
def joinStage [Host] (k : Nat) : Stage := allocEnds Std.SpecFromIterNestedFromIter.code k [Std.AllocGlobal2.entryLabel]

/-- **The contract of `from_iter`**, its code at `k`. -/
def JoinSpec [Host] (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a, SpecOrStage (joinStage k) (Kraken.label! Std.SpecFromIterNestedFromIter.entryLabel) (JoinPre rt S σ a) (JoinPost rt S σ a)

end

public section

/-- The form without the calls' names. -/
theorem JoinSpec.orAbort [Host] {k : Nat} {rt : Runtime} {S : Nat} (h : JoinSpec k rt S) (σ : RtState) (a : Args) :
    ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! Std.SpecFromIterNestedFromIter.entryLabel) (JoinPre rt S σ a) (JoinPost rt S σ a) :=
  (h σ a).orAbort (allocEnds_ok _ k _)

end

end ProverX64V3Clmul.Whir.JoinBytes
