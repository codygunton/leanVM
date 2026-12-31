module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Elem
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Runtime.X64.CallRule

/-!
# `driftsort_main<(K, Vec<u16>)>`'s callees, by contract

`driftsort_main` (`DriftsortBcSpec`) sizes a scratch and calls `drift::sort`, which calls
`quicksort` on its unsorted runs; `quicksort` calls `median3_rec` for its pivot, itself on the right
part, and eager `drift::sort` when its limit is spent. Each of the three keeps the slice a
permutation of itself, whatever the order: the contracts promise no more. None stops: the panics
of `quicksort` (`ud2` below a short scratch, `panic_fmt` and `slice_index_fail` on a partition's
count, `panic_on_ord_violation` in the small sort's merge) are dead.

- `DriftPre`, `DriftSpec`: `drift::sort(v, len, scratch, k, eager)` on `1 ≤ len ≤ 2^14` entries,
  `k ≥ len - len / 2` and `k ≥ 32`; with `eager`, the flag (`R8`'s low byte) set. It writes the slice
  and the scratch (`SortBcPost`).
- `QsPre`, `QsSpec`: `quicksort(v, len, scratch, k, limit, ancestor)` on `len ≤ 2^14`
  entries, `k ≥ len`, the limit (`R8D`) at most `L`; the ancestor pivot (`R9`) none or an entry's
  32 bytes apart from the slice and the scratch.
- `QsSpecLe`: `quicksort`'s contract on at most `N` entries. The eager `drift::sort` sorts its runs by
  `quicksort` on at most `32` entries, the small sort, so its proof does not need `QsSpec`, whose
  proof calls eager `drift::sort` at the limit `0`.
- `median3_rec`: `Median3Spec` (`Contract.Sort`) on `EntAt`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

@[expose] public section

/-! ## Labels -/

/-- `drift::sort<(K, Vec<u16>), _>`. -/
def driftLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTNtNtCs2L9M1WNSt1a_8verifier5field1KINtNtCsgFX3jaOk65H_5alloc3vec3VectEENCINvMNtB1B_5sliceSBW_11sort_by_keyjNCNCNvMNtB11_8bytecodeNtB2N_8Bytecode3news_0s0_0E0EB11_"

/-- `quicksort<(K, Vec<u16>), _>`. -/
def qsLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTNtNtCs2L9M1WNSt1a_8verifier5field1KINtNtCsgFX3jaOk65H_5alloc3vec3VectEENCINvMNtB1K_5sliceSB15_11sort_by_keyjNCNCNvMNtB1a_8bytecodeNtB2X_8Bytecode3news_0s0_0E0EB1a_"

/-- `median3_rec<(K, Vec<u16>), _>`. -/
def med3Label : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTNtNtCs2L9M1WNSt1a_8verifier5field1KINtNtCsgFX3jaOk65H_5alloc3vec3VectEENCINvMNtB1J_5sliceSB14_11sort_by_keyjNCNCNvMNtB19_8bytecodeNtB2W_8Bytecode3news_0s0_0E0EB19_"

/-! ## The slice and the scratch -/

section
variable [Kraken.Labels]

/-- What a sort of the slice at RDI (`n` entries) with the scratch at RDX (`k` entries, RCX) writes. -/
def SlScr (m : MachineData) (n : Nat) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) (32 * n) p ∨ InRange (reg m .rdx) (32 * (reg m .rcx).toNat) p

/-- A sort's return: memory changed only in the slice and the scratch (`RtPost`), the runtime's state
as it was (the sorts allocate nothing); the slice a permutation of `xs`; the direction flag clear; the
hole left alone (`HoleKept`); no byte of data memory released (`Kept`: the sorts call neither the allocator nor `free`).
The order of `ys` is not stated: no reader of `Program::new`'s result needs it. -/
def SortBcPost (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Ent) (m m' : MachineData) : Prop :=
  ∃ ys : List Ent, RtPost rt S σ σ (SlScr m xs.length) m m' ∧ ElemsAt EntAt 32 m'.dmem (reg m .rdi) ys ∧
    ys.Perm xs ∧ m'.df = false ∧ HoleKept m m' ∧ Kept m.dmem m'.dmem

/-! ## `drift::sort` -/

/-- `drift::sort(v, len, scratch, k, eager)`'s entry: `xs` at RDI, `1 ≤ len ≤ 2^14` (RSI), the scratch
at RDX of `k` entries (RCX) data memory, `k ≥ len - len / 2` (the lazy runs' and merges' bound) and
`k ≥ 32` (the eager runs' small sorts); with `eager` the flag (`R8`'s low byte) set; the slice and the
scratch apart, off the stack, none of the runtime's (`Regions`); the slice ending below `2^64`; the
direction flag clear. -/
def DriftPre (rt : Runtime) (S : Nat) (σ : RtState) (eager : Bool) (xs : List Ent)
    (m : MachineData) : Prop :=
  let v := reg m .rdi; let scr := reg m .rdx; let k := (reg m .rcx).toNat
  RtPre rt S σ m ∧ CallRule m ∧ ElemsAt EntAt 32 m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧
    0 < xs.length ∧ xs.length ≤ 2 ^ 14 ∧ Mapped m.dmem scr (32 * k) ∧ xs.length - xs.length / 2 ≤ k ∧
    32 ≤ k ∧ (eager → (reg m .r8).toNat % 256 ≠ 0) ∧ Regions σ m S [(v, 32 * xs.length), (scr, 32 * k)] ∧
    v.toNat + 32 * xs.length < 2 ^ 64

end

/-- **`drift::sort`'s contract**; with `eager`, for the eager mode only. -/
def DriftSpec [Host] (rt : Runtime) (S : Nat) (eager : Bool) : Prop :=
  ∀ σ xs, Spec (Kraken.label! driftLabel) (DriftPre rt S σ eager xs) (SortBcPost rt S σ xs)

/-! ## `quicksort` -/

section
variable [Kraken.Labels]

/-- `quicksort(v, len, scratch, k, limit, ancestor)`'s entry: `xs` at RDI, `len ≤ 2^14` (RSI), the
scratch at RDX of `k ≥ len` entries (RCX) data memory, the limit (`R8D`) at most `L`; the ancestor
pivot (R9) none or 32 bytes of data memory; the slice, the scratch and the ancestor apart, off the
stack, none of the runtime's (`Regions`); the slice ending below `2^64`; the direction flag clear. -/
def QsPre (rt : Runtime) (S : Nat) (σ : RtState) (L : Nat) (xs : List Ent) (m : MachineData) : Prop :=
  let v := reg m .rdi; let scr := reg m .rdx; let k := (reg m .rcx).toNat; let a := reg m .r9
  RtPre rt S σ m ∧ m.df = false ∧ ElemsAt EntAt 32 m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧
    xs.length ≤ 2 ^ 14 ∧ Mapped m.dmem scr (32 * k) ∧ xs.length ≤ k ∧ (reg m .r8).toNat % 2 ^ 32 ≤ L ∧
    (a = 0 ∧ Regions σ m S [(v, 32 * xs.length), (scr, 32 * k)] ∨
      a ≠ 0 ∧ Mapped m.dmem a 32 ∧ Regions σ m S [(v, 32 * xs.length), (scr, 32 * k), (a, 32)]) ∧
    v.toNat + 32 * xs.length < 2 ^ 64

end

/-- **`quicksort`'s contract**, for limits at most `L`. -/
def QsSpec [Host] (rt : Runtime) (S L : Nat) : Prop :=
  ∀ σ xs, Spec (Kraken.label! qsLabel) (QsPre rt S σ L xs) (SortBcPost rt S σ xs)

/-- **`quicksort`'s contract on at most `N` entries**, for limits at most `L`. -/
def QsSpecLe [Host] (rt : Runtime) (S L N : Nat) : Prop :=
  ∀ σ xs, xs.length ≤ N → Spec (Kraken.label! qsLabel) (QsPre rt S σ L xs) (SortBcPost rt S σ xs)

/-- `quicksort`'s contract, on at most `N` entries. -/
theorem QsSpec.le [Host] {rt : Runtime} {S L : Nat} (h : QsSpec rt S L) (N : Nat) : QsSpecLe rt S L N :=
  fun σ xs _ => h σ xs

/-- The precondition's length bound: the contract on at most `2^14` entries is the contract. -/
theorem QsSpecLe.spec [Host] {rt : Runtime} {S L : Nat} (h : QsSpecLe rt S L (2 ^ 14)) : QsSpec rt S L :=
  fun σ xs m hpre => h σ xs hpre.2.2.2.2.1 m hpre

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift
