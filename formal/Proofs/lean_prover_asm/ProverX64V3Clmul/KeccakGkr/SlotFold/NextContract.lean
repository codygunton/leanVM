module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverAsm.Model.KeccakGkr.Open.Model
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure0Next

/-!
# `slot_sumcheck`'s `FlatMap::next`: contract (x86-64)

`slot_sumcheck`'s `fold(table, c)` (`crates/prover/keccak_gkr/src/open.rs`) collects

```text
table.as_chunks::<128>().0.iter().flat_map(|pair| (0..64).map(move |z| interp(pair[z], pair[64 + z], c)))
```

and `<FlatMap<…> as Iterator>::next(out, it)` (`Closure0Closure0Next`, RDI, RSI) gives its entries
one at a time. Entry `k` of `P` pairs of slots is `item tab c k`, the model's `foldSlots tab c`
entry `k` (`ProverAsm.Model.KeccakGkr.foldSlots`).

`FmAt d s T cp P c k`: the iterator's 120 bytes at `s` after `k` entries, of the table at `T` with
`P` pairs (`3072` bytes each), `c` behind `&c = cp`: the front inner iterator none for `k = 0`, else
pair `(k - 1) / 64` with `c` and the range `[(k - 1) % 64 + 1, 64)`; the back one none; the slice
iterator at pair `⌈k / 64⌉` of `P`. `fold` builds `FmAt _ _ _ _ _ _ 0` and keeps it.

`NextPre`: the iterator at RSI after `k ≤ 64 P` entries, the table's entries `tab` at `T` (`T`
nonzero, the table below the top of the address space, `P = tab.length / 128`), `c` at `cp`, the reduction table at `.LCPI259_0` (16-aligned); the
result's 32 bytes at RDI, the iterator, the stack's `8` bytes and the return address, the table,
`c` and the reduction table pairwise apart.

`NextPost`: the callee-saved registers, mapped memory and the direction flag kept; memory changed
only on the stack's `8` bytes, the result, the iterator and what was not data memory; for `k < 64 P` the result `Some(item tab
c k)` (the tag `1` at `0`, the entry at `8`) and the iterator `FmAt … (k + 1)`, else `None` (the tag
`0`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)

@[expose] public section

/-- Entry `k` of `fold(tab, c)`: `interp(pair[k % 64], pair[64 + k % 64], c)` of pair `k / 64`. -/
def item (tab : List E) (c : E) (k : Nat) : E :=
  ProverAsm.Model.KeccakGkr.interp (tab.getD (128 * (k / 64) + k % 64) 0)
    (tab.getD (128 * (k / 64) + 64 + k % 64) 0) c

/-- The address of pair `j` of the table at `T`. -/
abbrev pairAt (T : BitVec 64) (j : Nat) : BitVec 64 := T + BitVec.ofNat 64 (3072 * j)

/-- **The iterator after `k` entries.** -/
structure FmAt (d : DataMem) (s T cp : BitVec 64) (P : Nat) (c : E) (k : Nat) : Prop where
  front : WordAt d s 8 (if k = 0 then 0 else (pairAt T ((k - 1) / 64)).toNat)
  cv : 0 < k → EAt d (s + 8#64) c
  start : 0 < k → WordAt d (s + 32#64) 8 ((k - 1) % 64 + 1)
  stop : 0 < k → WordAt d (s + 40#64) 8 64
  back : WordAt d (s + 48#64) 8 0
  cur : WordAt d (s + 96#64) 8 (pairAt T ((k + 63) / 64)).toNat
  last : WordAt d (s + 104#64) 8 (pairAt T P).toNat
  cRef : WordAt d (s + 112#64) 8 cp.toNat

/-- The reduction table's label. -/
def nextTable : Label := ".LCPI259_0"

/-- **`next`'s precondition.** -/
structure NextPre [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (c : E) (k : Nat)
    (m : MachineData) : Prop where
  it : FmAt m.dmem (reg m .rsi) T cp (tab.length / 128) c k
  le : k ≤ 64 * (tab.length / 128)
  entries : EsAt m.dmem T tab
  t0 : T ≠ 0
  /-- The table ends below the top of the address space, so the slice iterator's end is no null
  pointer. -/
  tLt : T.toNat + 24 * tab.length < 2 ^ 64
  cAt : EAt m.dmem cp c
  table : WordAt m.dmem (addrOf nextTable) 16 spillWord
  table16 : (addrOf nextTable).toNat % 16 = 0
  stack : StackOk m 8
  /-- The result, the iterator, the stack, the table, `c` and the reduction table: data memory,
  not wrapping, pairwise apart. -/
  areas : ∀ a ∈ [(reg m .rdi, 32), (reg m .rsi, 120), (rspOf m - 8#64, 16), (T, 24 * tab.length),
    (cp, 24), (addrOf nextTable, 16)], Mapped m.dmem a.1 a.2 ∧ NoWrap a.1 a.2
  apart : [(reg m .rdi, 32), (reg m .rsi, 120), (rspOf m - 8#64, 16), (T, 24 * tab.length),
    (cp, 24), (addrOf nextTable, 16)].Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 ∨ a.2 = 0 ∨ b.2 = 0

/-- **`next`'s postcondition.** -/
def NextPost (T cp : BitVec 64) (tab : List E) (c : E) (k : Nat) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = m.df ∧
    SameOutside m.dmem m'.dmem (fun p ↦ scratch m 8 p ∨ InRange (reg m .rdi) 32 p ∨
      InRange (reg m .rsi) 120 p ∨ (m.dmem.get? p).isNone) ∧
    if k < 64 * (tab.length / 128) then
      WordAt m'.dmem (reg m .rdi) 8 1 ∧ EAt m'.dmem (reg m .rdi + 8#64) (item tab c k) ∧
        FmAt m'.dmem (reg m .rsi) T cp (tab.length / 128) c (k + 1)
    else WordAt m'.dmem (reg m .rdi) 8 0

/-- **`next`'s contract.** -/
def NextSpec [Host] : Prop :=
  ∀ T cp tab c k, Spec (Kraken.label! KeccakGkr.Closure0Closure0Next.entryLabel)
    (NextPre T cp tab c k) (NextPost T cp tab c k)

end

end ProverX64V3Clmul.KeccakGkr.SlotFold
