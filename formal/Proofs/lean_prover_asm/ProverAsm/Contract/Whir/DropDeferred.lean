module

public import Bridge.ProverAsm.Statement.Commit.Layout
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.Elf.X64.Spec.Got

/-!
# The contract of the opening's drop of the deferred ring-switch outputs, on the model

`open_batch_mixed_whir_stacked` (`crates/prover/pcs/src/stack_open.rs`) maps a
`Vec<DeferredRingSwitchOutput>` by value (`into_iter().map(..)`); rustc keeps the iterator's drop
out of line in the pinned `x86v3clmul` tier
(`drop_glue::<Map<IntoIter<DeferredRingSwitchOutput>, {closure#3}>>`, ingested as
`ProverX64V3Clmul.Whir.RingSwitchDeferredRingSwitchOutputMap`). It frees the heap buffer of each
output not yet taken (`RingWeight::point`, a `Vec<F192>`), then the iterator's buffer.

The iterator at RDI (`Iter`, 32 bytes, the pinned assembly's offsets): the buffer at `0`, the next
output at `8`, the capacity at `16`, the end at `24`. An output is `4656` bytes; its `point`'s
capacity and buffer at `0` and `8`.

This is a package contract (untrusted, `ProverAsm.Contract`): the proof is
`ProverAsm.Whir.X64.DropDeferred.drop_spec`.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir.DropDeferred

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

/-- The drop's label. -/
def dropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters3map3MapINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11ring_switch24DeferredRingSwitchOutputENCNvNtB21_10stack_open29open_batch_mixed_whir_stackeds1_0EEB21_"

/-- A `DeferredRingSwitchOutput`'s size. -/
abbrev elemSize : Nat := 4656

/-- An output's `RingWeight::point`, a `Vec<F192>`: its capacity and buffer. -/
structure Point where
  cap : Nat
  ptr : BitVec 64

/-- The iterator: its buffer and capacity, the next output's address, the outputs left. -/
structure Iter where
  buf : BitVec 64
  cap : Nat
  cur : BitVec 64
  rest : List Point

/-- **The iterator at `it`**: its four words, and each output's `point` capacity and buffer. -/
def IterAt (d : DataMem) (it : BitVec 64) (x : Iter) : Prop :=
  UsizeAt d it x.buf.toNat ∧ UsizeAt d (off it 8) x.cur.toNat ∧ UsizeAt d (off it 16) x.cap ∧
    UsizeAt d (off it 24) (off x.cur (elemSize * x.rest.length)).toNat ∧
    ∀ i (h : i < x.rest.length), UsizeAt d (off x.cur (elemSize * i)) x.rest[i].cap ∧
      UsizeAt d (off x.cur (elemSize * i + 8)) x.rest[i].ptr.toNat

/-- The heap blocks of the outputs' `point`s that own one (capacity not `0`). -/
def pointBlocks (ps : List Point) : List (BitVec 64 × Nat) :=
  (ps.filter (·.cap != 0)).map fun p => (p.ptr, 24 * p.cap)

/-- The iterator's buffer, if it owns one. -/
def bufBlock (x : Iter) : List (BitVec 64 × Nat) :=
  if x.cap = 0 then [] else [(x.buf, elemSize * x.cap)]

/-- The blocks the drop frees, in order. -/
def blocks (x : Iter) : List (BitVec 64 × Nat) := pointBlocks x.rest ++ bufBlock x

/-- The drop's stack: four pushes and a slot, then a call of `free` with `S` bytes. -/
abbrev dropStack (S : Nat) : Nat := 48 + S

/-- The `n` bytes from `a` do not wrap around and are apart from the `S` bytes below RSP and the
return address. -/
def OffStack (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- The drop's entry state, with `S` bytes of stack for `free`: the runtime at `σ`, `free`'s GOT
slot; the iterator at RDI; the iterator's words and the outputs left off the stack and none of the
runtime's; each block to free live, not null, off the stack, and listed once; the `point` blocks
apart from the iterator's words and the outputs left (the buffer holds the outputs: it is freed
last); the return address and the GOT slot none of the runtime's. -/
def DropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : Iter) (m : MachineData) :
    Prop :=
  let n := dropStack S; let it := reg m .rdi; let arr := elemSize * x.rest.length
  RtPre rt n σ m ∧ GotAt m n ([(it, 32), (x.cur, arr)] ++ pointBlocks x.rest) ["free"] ∧
    IterAt m.dmem it x ∧ OffStack m n it 32 ∧ OffStack m n x.cur arr ∧
    (∀ i < 32, ¬σ.own (off it i)) ∧ (∀ i < arr, ¬σ.own (off x.cur i)) ∧
    (∀ b ∈ blocks x, b ∈ σ.live ∧ b.1 ≠ 0 ∧ OffStack m n b.1 b.2) ∧ (blocks x).Nodup ∧
    (∀ b ∈ pointBlocks x.rest, Apart b.1 b.2 it 32 ∧ Apart b.1 b.2 x.cur arr) ∧
    ∀ p, InRange (rspOf m) 8 p ∨ InRange (gotAddr "free") 8 p → ¬σ.own p

/-- **The drop's return**: memory as `RtPost` allows with the freed blocks given, and those
blocks no longer live. -/
def DropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : Iter) (m m' : MachineData) :
    Prop :=
  ∃ σ', RtPost rt (dropStack S) σ σ' (fun p ↦ ∃ b ∈ blocks x, InRange b.1 b.2 p) m m' ∧
    σ'.live = (blocks x).foldl List.erase σ.live

/-- **The drop's contract.** -/
def DropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x, Spec (Kraken.label! dropLabel) (DropPre rt S σ x) (DropPost rt S σ x)

end ProverAsm.Contract.Whir.DropDeferred

end
