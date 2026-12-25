module

public import ProverAsm.Model.Ntt.Drivers.Openings
public import Bridge.ProverAsm.Statement.Commit.Layout
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.Elf.X64.Spec.Got

/-!
# The contract of `Rebuild::new`'s coset iterator, on the model

`Rebuild::new` (`crates/prover/pcs/src/ntt/openings.rs`) collects

```text
subs.chunk_by(|a, b| a >> g == b >> g)
    .map(|run| { next += run.len(); (run[0] >> g, next - run.len()..next, run.iter().map(|sub| sub & (rows - 1)).collect()) })
```

and rustc keeps the iterator's `next` out of line in the pinned `x86v3clmul` tier
(`<Map<ChunkBy<usize, _>, _> as Iterator>::next`, ingested as
`ProverX64V3Clmul.Ntt.OpeningsRebuildNext`). One call is one step of the model's
`rebuildCosets g subs` (`ProverAsm.Model.Ntt`): the first run of the slice left by the model's
`chunk_by` (`blockRuns`, key `x / 2^g`), its coset, its places in `subs` and its group rows
`x % 2^g` in a new heap block.

The iterator at RSI (`IterAt`, 48 bytes, the pinned assembly's offsets): the slice left (address,
length) at `0`, `8`; the `chunk_by` closure's `&g` at `16`; the `map` closure's `&mut next`, `&g`,
`&rows` at `24`, `32`, `40`. The result at RDI, an `Option<(usize, Range<usize>, Vec<usize>)>` of
48 bytes: the coset at `16`, the range at `0` and `8`, the `Vec`'s capacity, buffer and length at
`24`, `32`, `40`; `None` is the capacity `2^64 - 1` (the niche).

This is a package contract (untrusted, `ProverAsm.Contract`): the proof is
`ProverAsm.Ntt.X64.RebuildNext.next_spec`.
-/

@[expose] public section

namespace ProverAsm.Contract.Commit.RebuildNext

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Model.Ntt

/-- The iterator's `next`. -/
def nextLabel : Label :=
  "_RNvXs0_NtNtNtCskADBYZwJmSU_4core4iter8adapters3mapINtB5_3MapINtNtNtBb_5slice4iter7ChunkByjNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtB1x_7Rebuild3new0ENCB1s_s_0ENtNtNtB9_6traits8iterator8Iterator4nextB1B_"

/-! ## Regions

`OffStack` and `Regions` as `ProverAsm.Statement.Commit.X64` has them; that module does not
build on this branch's runtime statement, so they are restated here until the union port. -/

/-- The `n` bytes from `a` do not wrap around and are apart from the `S` bytes below RSP and the
return address. -/
def OffStack (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- The regions `rs` are pairwise apart, each off the stack and none of the runtime's. -/
def Regions (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  (∀ r ∈ rs, OffStack m S r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (off r.1 i)) ∧
    rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- `next`'s stack: six pushes, a 24-byte frame, then a call of `malloc` with `S` bytes. -/
abbrev nextStack (S : Nat) : Nat := 80 + S

/-- **The model's step**: the first run of `rest` by the key `x / 2^g`, empty when `rest` is. -/
def firstRun (g : Nat) (rest : List Nat) : List Nat :=
  ((blockRuns (· / 2 ^ g) rest).head?).getD []

/-- The iterator's fields: the slice left at `ptr` holding `rest`, the closures' `&g` (`gp`,
`gp2`), `&mut next` (`np`) and `&rows` (`rp`). -/
structure Iter where
  ptr : BitVec 64
  rest : List Nat
  gp : BitVec 64
  np : BitVec 64
  gp2 : BitVec 64
  rp : BitVec 64

/-- **The iterator at `it`**: its six words, and the slice's words. -/
def IterAt (d : DataMem) (it : BitVec 64) (x : Iter) : Prop :=
  UsizeAt d it x.ptr.toNat ∧ UsizeAt d (off it 8) x.rest.length ∧ UsizeAt d (off it 16) x.gp.toNat ∧
    UsizeAt d (off it 24) x.np.toNat ∧ UsizeAt d (off it 32) x.gp2.toNat ∧
    UsizeAt d (off it 40) x.rp.toNat ∧
    ∀ i (h : i < x.rest.length), UsizeAt d (off x.ptr (8 * i)) x.rest[i]

/-- The regions `next` writes: the result, the iterator, `next`. -/
def rwRegions (m : MachineData) (x : Iter) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 48), (reg m .rsi, 48), (x.np, 8)]

/-- The regions `next` only reads: the slice, `g` (twice), `rows`. They may overlap. -/
def roRegions (x : Iter) : List (BitVec 64 × Nat) :=
  [(x.ptr, 8 * x.rest.length), (x.gp, 8), (x.gp2, 8), (x.rp, 8)]

/-- `next`'s entry state, with `S` bytes of stack for `malloc`: the runtime at `σ`, `malloc`'s GOT
slot; the iterator at RSI over `rest`, `g < 64` at both `&g`, `2^g` at `&rows`, `next` at
`&mut next`; the result's 48 bytes at RDI; the written regions apart, each off the stack and none
of the runtime's, and apart from the read regions, which are off the stack and none of the
runtime's; the return address and the GOT slot none of the runtime's (the reviewed `RtPre`'s
`scratchRet` and `GotApart`, which this branch's runtime statement does not have yet). -/
def NextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : Iter) (g next : Nat)
    (m : MachineData) : Prop :=
  let n := nextStack S
  RtPre rt n σ m ∧ GotAt m n (rwRegions m x ++ roRegions x) ["malloc"] ∧
    IterAt m.dmem (reg m .rsi) x ∧ UsizeAt m.dmem x.gp g ∧ UsizeAt m.dmem x.gp2 g ∧
    UsizeAt m.dmem x.rp (2 ^ g) ∧ UsizeAt m.dmem x.np next ∧ g < 64 ∧
    Mapped m.dmem (reg m .rdi) 48 ∧ Regions σ m n (rwRegions m x) ∧
    (∀ r ∈ roRegions x, OffStack m n r.1 r.2 ∧ ∀ i < r.2, ¬σ.own (off r.1 i)) ∧
    (∀ r ∈ rwRegions m x, ∀ q ∈ roRegions x, Apart r.1 r.2 q.1 q.2) ∧
    ∀ p, InRange (rspOf m) 8 p ∨ InRange (gotAddr "malloc") 8 p → ¬σ.own p

/-- What `next` may write besides the runtime's: the result, the iterator's slice words, `next`. -/
def written (m : MachineData) (x : Iter) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 48 p ∨ InRange (reg m .rsi) 16 p ∨ InRange x.np 8 p

/-- **`next`'s return**: memory as `RtPost` allows with `written` given; for an empty slice `None`,
the runtime's live blocks kept; else, `run` the model's first run (`firstRun`), `L` its length:
the result `Some((run[0] / 2^g, next..next + L, v))`, `v` a `Vec<usize>` of length and capacity `L`
in a heap block `malloc` handed out, now live, holding the group rows `run[j] % 2^g`, the slice advanced by `L`, `next`
increased by `L` (wrapping, as `usize` arithmetic in release). -/
def NextPost (rt : Runtime) (S : Nat) (σ : RtState) (x : Iter) (g next : Nat) (m m' : MachineData) :
    Prop :=
  let n := nextStack S; let out := reg m .rdi; let it := reg m .rsi
  ∃ σ', RtPost rt n σ σ' (written m x) m m' ∧
    match firstRun g x.rest with
    | [] => UsizeAt m'.dmem (off out 24) (2 ^ 64 - 1) ∧ σ'.live = σ.live
    | q :: run' =>
      let L := run'.length + 1
      ∃ blk : BitVec 64, Handed n σ σ' (fun _ ↦ False) m m' blk (8 * L) ∧
        σ'.live = (blk, 8 * L) :: σ.live ∧
        UsizeAt m'.dmem out next ∧ UsizeAt m'.dmem (off out 8) ((next + L) % 2 ^ 64) ∧
        UsizeAt m'.dmem (off out 16) (q / 2 ^ g) ∧ UsizeAt m'.dmem (off out 24) L ∧
        UsizeAt m'.dmem (off out 32) blk.toNat ∧ UsizeAt m'.dmem (off out 40) L ∧
        (∀ j (h : j < L), UsizeAt m'.dmem (off blk (8 * j)) ((q :: run')[j] % 2 ^ g)) ∧
        UsizeAt m'.dmem it (off x.ptr (8 * L)).toNat ∧
        UsizeAt m'.dmem (off it 8) (x.rest.length - L) ∧
        UsizeAt m'.dmem x.np ((next + L) % 2 ^ 64)

/-- **`next`'s contract**: it returns as `NextPost`, or stops (the allocation failed). -/
def NextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x g next, SpecOrStop (Kraken.label! nextLabel) (NextPre rt S σ x g next)
    (NextPost rt S σ x g next)

end ProverAsm.Contract.Commit.RebuildNext

end
