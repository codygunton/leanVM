module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public import ProverX64V3Clmul.Runtime.RealRun.FoldGroupAt

/-!
# C9.10 draft on a record: `fold_group::<N>` at its entry, for `N` = 8, 16, 32, 64

`ProverFv.Draft.C9.StepGroupLayouts` (draft `C9Kernels.lean`, text only): four statements, one for each instance; each says that if the instance is placed, `frame N + Sm ≤ S` and `memset` meets `MemsetSpec Sm`, then `fold_group::<N>` meets `FoldGroupSpec`. The row has a stop at the entry
of each instance, the first arrival, and checks what `FoldGroupPre N S ws cs n slots start out m` says of the registers, the stack and the arguments,
and that each slot's 64 words are inside `committed` (`∀ s ∈ slots, s * n + start + 64 ≤ cs.length`).

The variables, and how each is read from the record:

- `k8`, `k16`, `k32`, `k64 : ℕ`: where the instance is placed on the record's host (`placeOf`).
- `S`, `Sm : ℕ`: the model's stacks, one pair for the four instances: `Sm = 2048` for `memset`, `S = frame 64 + Sm` (so `frame N + Sm ≤ S` for each `N`), checked to be mapped.
- `ws`, `cs`, `n`, `slots`, `start`, `out`: by `foldPremise` (lemma `foldGroupPre_of`): the weights from the `BitFold`'s nibble tables, whose bytes are then all compared with the model's `bitFoldNew ws`, the column at RSI,
  the others from the registers and stack words that `FoldArgs` names.

**An honest run does not meet `fold_group::<32>` (`c3`).** `step_sums` takes a table's weighted slots eight at a time and the rest in powers of two. Its tables have 25 slots (the committed outputs), 9 (the caller's claim) and 50
(the inputs) at `KECCAK_DEPTH` 12: 8 + 8 + 8 + 1, 8 + 1 and 6 times 8 + 2. A group of four needs slots whose 64 weights are all zero, so a challenge that is exactly 0 or 1: a chance of about 2^-187. This is read from the Rust,
not proved. So the row stays `partly`; the instance's premises hold together in the built state of `fold32_joint` (`Runtime/Witness/Joint/FoldGroup.lean`), for any weights and any committed words.

Each slot's 64 words inside `cs` is `foldInsideB` (lemma `foldInside_of`).

What the theorem claims besides (not premises; no run decides it): the call returns with `out` the fold of the slots' columns, without a panic.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- `p`, but where the run missed the stop `e` the answer is the reason `why`, and the row is `partly`. -/
def orMissed (e why : String) (p : Premise) : Premise := { p with check := fun cx ↦ if cx.rcd.missed.contains e then (.notChecked why, "") else p.check cx }

def rare32 : String := "an honest run does not meet this instance: it needs a challenge that is exactly 0 or 1 (about 2^-187); a built state meets the premises, fold32_joint"

/-- The premises of the instance `N` (`c` its prefix `c1:` …) at the stop `e`; `code` its code. -/
def c910Premises (c e : String) (N : Nat) (code : List Directive) : List Premise :=
  let met := if N = 32 then orMissed e rare32 else id
  [{ name := s!"{c}:mem", check := fun _ ↦ (verdictOf (decide (N ∈ chunkCounts)) "", "") },
    placedP s!"{c}:PlacedN" code,
    { name := s!"{c}:le", check := fun _ ↦ (verdictOf (decide (frame N + foldSm ≤ foldS)) "", s!"S = {foldS}, Sm = {foldSm}") },
    .notChecked s!"{c}:MemsetSpec" "a contract of the C library over all states: no run decides it",
    met (foldPremise s!"{c}:FoldGroupPre" e N),
    met (atStop e s!"{c}:forall" (foldInsideB · N) (fun s ↦ s!"slots {foldSlots s N}, n {(s.reg .rcx).toNat}, start {foldStart s N}, committed {(s.reg .rdx).toNat} words") "the same slots, n, start and cs as FoldGroupPre's"),
    .notChecked s!"{c}:DataOk" "free: rt.DataOk, the fixed bytes of the C library that the runtime's invariant names (rt is free)"]

def rowD9_10 : Row where
  id := "C9.10d"
  thm := "ProverFv.Draft.C9.StepGroupLayouts"
  work := ["C9.10d"]
  stops := [
    { id := "e8", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup8.code), directive := some 0 },
    { id := "e16", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup16.code), directive := some 0 },
    { id := "e32", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup32.code), directive := some 0 },
    { id := "e64", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup64.code), directive := some 0 }]
  premises :=
    c910Premises "c1" "e8" 8 ProverX64V3Clmul.KeccakGkr.FoldGroup8.code ++
    c910Premises "c2" "e16" 16 ProverX64V3Clmul.KeccakGkr.FoldGroup16.code ++
    c910Premises "c3" "e32" 32 ProverX64V3Clmul.KeccakGkr.FoldGroup32.code ++
    c910Premises "c4" "e64" 64 ProverX64V3Clmul.KeccakGkr.FoldGroup64.code

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
