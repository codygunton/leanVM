module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.NextContract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSumcheckClosure0

/-!
# `slot_sumcheck`'s `fold`: contract (x86-64)

`slot_sumcheck`'s closure `fold(table, c) -> Vec<F192>` (`crates/prover/keccak_gkr/src/open.rs`,
`SlotSumcheckClosure0`) collects the `FlatMap` iterator whose `next` `NextSpec` states: the `Vec`'s
24 bytes `out` at RDI, the table's pointer and length in RSI and RDX, `&c` in RCX. `Vec::from_iter`
takes the first entry, allocates `max(4, lower size hint + 1)` entries by `malloc` (`64` here),
then pushes the rest, growing the `Vec` by `do_reserve_and_handle` (`ReserveKg.reserveSym`) when it
is full. Its one other end is a refused allocation (`AllocAbort`): no size overflows, as the table has few entries.

`FoldPre rt S σ T cp tab c`: the runtime's precondition with `S` bytes for the callees below the
function's `400` (`RtPre rt (S + 400) σ`), at least `next`'s `8`; the calling rule (`CallRule`); the
table's `tab.length ≥ 128` entries at `T` (fewer than `2 ^ 57`, `T` nonzero, ending below
the top of the address space), `c` at `cp`, `next`'s reduction table at `.LCPI259_0` (16-aligned); `out`, the table, `c` and the
reduction table data memory, apart from the stack, from the runtime's memory and from its GOT, and
pairwise apart.

`FoldPost rt S σ tab c`: the callee-saved registers and the mapped memory that the runtime did not own kept, the
direction flag clear; `out` holds `(cap, buf, 64 P)` with `P = tab.length / 128` pairs and `64 P ≤ cap`, entry `i`
at `buf + 24 i` the model's `foldSlots tab c`; the run's effect a `Frame` from the entry that writes
the stack and `out` and gives the runtime nothing; `buf`'s block of `cap` entries live, its bytes the
runtime's or no data memory at the entry; the live blocks of positive size still live,
and no other new one; `buf` a multiple of `8`; the hole of the
C library's data as at the entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)

@[expose] public section

/-- `n` bytes at `a` the function reads or writes: data memory, not wrapping, apart from the stack
the call gives (`S + 400` bytes and the return address), the runtime's memory and its GOT. -/
def Area [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) :
    Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    Apart (rspOf m - BitVec.ofNat 64 (S + 400)) (S + 408) a n ∧
    GotApart a n ∧ ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- **`fold`'s precondition.** -/
structure FoldPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T cp : BitVec 64)
    (tab : List E) (c : E) (m : MachineData) : Prop where
  rt : RtPre rt (S + 400) σ m
  hS : 8 ≤ S
  rule : CallRule m
  tabR : reg m .rsi = T
  lenR : reg m .rdx = BitVec.ofNat 64 tab.length
  cR : reg m .rcx = cp
  pairs : 128 ≤ tab.length
  entries : EsAt m.dmem T tab
  t0 : T ≠ 0
  /-- The table ends below the top of the address space. -/
  tLt : T.toNat + 24 * tab.length < 2 ^ 64
  /-- Few entries: no capacity overflows as the `Vec` grows. -/
  few : tab.length < 2 ^ 57
  cAt : EAt m.dmem cp c
  table : WordAt m.dmem (addrOf nextTable) 16 spillWord
  table16 : (addrOf nextTable).toNat % 16 = 0
  out : Area S σ m (reg m .rdi) 24
  tabA : Area S σ m T (24 * tab.length)
  cA : Area S σ m cp 24
  tableA : Area S σ m (addrOf nextTable) 16
  apart : [(reg m .rdi, 24), (T, 24 * tab.length), (cp, 24), (addrOf nextTable, 16)].Pairwise
    fun a b ↦ Apart a.1 a.2 b.1 b.2

/-- **`fold`'s postcondition.** -/
def FoldPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tab : List E) (c : E)
    (m m' : MachineData) : Prop :=
  let len := 64 * (tab.length / 128); let out := reg m .rdi
  SavedOff σ.own m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (cap buf : BitVec 64),
    Frame rt σ σ' (fun p ↦ scratch m (S + 400) p ∨ InRange out 24 p) (fun _ ↦ False) m m' ∧
    WordAt m'.dmem out 8 cap.toNat ∧ WordAt m'.dmem (out + 8#64) 8 buf.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 len ∧ len ≤ cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
    (∀ i < len, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * i))
      ((ProverAsm.Model.KeccakGkr.foldSlots tab.toArray c).getD i 0)) ∧
    (buf, 24 * cap.toNat) ∈ σ'.live ∧
    (∀ p, InRange buf (24 * cap.toNat) p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∈ σ'.live) ∧ (∀ b ∈ σ'.live, b ∈ σ.live ∨ b = (buf, 24 * cap.toNat)) ∧
    buf.toNat % 8 = 0 ∧ HoleKept m m'

/-- **`fold`'s contract**, given `next`'s, `malloc`'s and `do_reserve_and_handle`'s. -/
def FoldSpec [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T cp : BitVec 64) (tab : List E)
    (c : E) : Prop :=
  ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! KeccakGkr.SlotSumcheckClosure0.entryLabel) (FoldPre rt S σ T cp tab c)
    (FoldPost rt S σ tab c)

end

end ProverX64V3Clmul.KeccakGkr.SlotFold
