module

public import ProverAsm.Model.KeccakGkr.Stage.Weights
public import ProverAsm.Model.End.Entry
public import ProverX64V3Clmul.Shim.Contracts
public import Bridge.ProverAsm.Statement.Stages
public import Bridge.ProverAsm.Statement.Bus.X64
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `verifier::keccak::weights_of`'s contract (x86-64)

`weights_of(windows, words, len) -> Vec<F192>` (`crates/verifier/src/keccak.rs`), pinned assembly lines 424214 to
424980 (`.Lfunc_begin1159`), ingested as `ProverX64V3Clmul.Verifier.KeccakWeightsOf.code`. Arguments: RDI the 24-byte
result slot (`sret`), RSI the function pointer `windows`, RDX and RCX the slice `words`, R8 `len`. The code allocates
`24 · len` bytes (`malloc`, failure to `raw_vec::handle_error`), zeroes them, and for each word `w` calls `windows(w)`
through the pointer, then for each window and each bit `z` adds `words[w] · x^(to + z)` at `64 · slot + from + z` (the
product `E · K` inlined: a carry-less product by integer multiplication of the four classes of bit positions, the
high word by bit reversal, then the reduction). It writes `(len, buf, len)`.

`cpu::prove_execution` calls it twice, with constants (`WeightTable`, `weightTables`):

- line 106062: `output_word_windows`, 36 words, `len` 1600 (`output_weights`, inlined): `outputTable`;
- line 106187: `input_word_windows`, 27 words, `len` 4096 (`input_weights`): `inputTable`.

LTO specializes the code to them: it does not check `24 · len` for overflow, its zeroing loop needs `len ≥ 9`, and
its word loop runs at least once. So the contract is stated for the two tables and for `1 ≤ |words| ≤ t.words`.

Exits: the return, `raw_vec::handle_error` (an allocation failure, `AtAllocFailure`), `panic_bounds_check` at the index
`64 · slot + from + z < len`, and in `windows` the panics `w ≥ N` and `slice_index_fail`. The proof refutes the panics
(every window of both tables lies in the first `len` bits; `w < |words| ≤ N`; every window count is at most `2`), so
the contract is a `SpecOrAlloc` (decision 14(c)).

Model: `ProverAsm.Model.KeccakGkr.Stage.weightsOf`, the Rust's loop. `Stage.inputWeights rho` is
`weightsOf inputWordWindows (rho.take keccakInputWords) 4096` (the call site passes `min(|rho|, 27)` words), and
`Verifier.outputWeights words` is `weightsOf outputWordWindows (words.take keccakOutputWords) keccakBits`.
-/

namespace ProverAsm.Contract.KeccakGkr.Open

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.End ProverX64V3Clmul.Shim

@[expose] public section

/-- A table of word windows `weights_of` is called with: the function `windows` points to, its word count `N`, its
windows (the specification's, which the static it reads holds: `keccakWindowsTables`), and the length of the
weights. -/
structure WeightTable where
  fnLabel : Label
  words : Nat
  windows : Nat → List Window
  len : Nat

/-- The output words' table: `output_word_windows`, `1600` weights. -/
def outputTable : WeightTable :=
  ⟨outputWordWindowsLabel, keccakOutputWords, outputWordWindows, keccakBits⟩

/-- The input words' table: `input_word_windows`, `64` weights per slot of `q_keccak`. -/
def inputTable : WeightTable :=
  ⟨inputWordWindowsLabel, keccakInputWords, inputWordWindows, 64 * (qkeccakSlots + qkeccakSpare)⟩

/-- The two tables of `prove_execution`'s calls. -/
def weightTables : List WeightTable := [outputTable, inputTable]

/-- The frame: six pushes, `subq $568`, the return address, and the `16` bytes of the call to `windows` (its push
and its return address). -/
def weightsOfFrame : Nat := 640

/-- `weights_of`'s entry state for the table `t` and the words `words`: the runtime at `σ`, with `S` bytes of
stack for `malloc` below the frame, the direction flag clear, RSP `8` modulo `16`; RSI the address of `t`'s
function; the words at RDX, `1 ≤ |words| ≤ t.words` in RCX, their bytes in `R`; `t.len` in R8; the result's 24
bytes at RDI mapped; the read-only data at its labels (`weightsOfTables`); the result and the tables apart, off the
stack, none of the runtime's (`Regions`); `R` none of the runtime's, off the stack and apart from the result.
`prove_execution`'s two calls pass `outputTable` (line 106062) and `inputTable` (line 106187). -/
def WeightsOfPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (R : BitVec 64 → Prop) (t : WeightTable)
    (words : List E) (m : MachineData) : Prop :=
  let out := reg m .rdi
  RtPre rt (S + weightsOfFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    reg m .rsi = addrOf t.fnLabel ∧
    ElemsAt 24 (F192At R) m.dmem (reg m .rdx).toNat words ∧ (reg m .rcx).toNat = words.length ∧
    1 ≤ words.length ∧ words.length ≤ t.words ∧ (reg m .r8).toNat = t.len ∧
    Mapped m.dmem out 24 ∧ TablesAt m (S + weightsOfFrame) weightsOfTables ∧
    Regions σ m (S + weightsOfFrame) ((out, 24) :: tableRegions weightsOfTables) ∧
    ∀ p, R p → ¬ σ.own p ∧ ¬ scratchRet m (S + weightsOfFrame) p ∧ ¬ InRange out 24 p

/-- `weights_of`'s return: the runtime from `σ` to some `σ'`, memory changed only at the result slot, the
runtime's memory, the stack and what was unmapped (`RtPostW`: the call gives the runtime nothing); the hole left
alone (`HoleKept`, decision 11); the direction flag clear; the result a `Vec<F192>` of the model's
`weightsOf t.windows words t.len`, its capacity `t.len` and its buffer `buf`, in their own bytes; `buf`'s
`24 · t.len` bytes handed out by the call (`Owned`), the one block that became live. -/
def WeightsOfPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (t : WeightTable) (words : List E)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  ∃ σ' buf, RtPostW rt (S + weightsOfFrame) σ σ' (InRange out 24) m m' ∧ HoleKept m m' ∧ m'.df = false ∧
    VecEAt (fun p ↦ InRange out 24 p ∨ InRange buf (24 * t.len) p) m'.dmem out
      (ProverAsm.Model.KeccakGkr.Stage.weightsOf t.windows words t.len).toList ∧
    fieldOf m'.dmem out 0 = t.len ∧ fieldOf m'.dmem out 1 = buf.toNat ∧
    Bus.X64.Owned (S + weightsOfFrame) σ σ' (fun _ ↦ False) m m' buf (24 * t.len) ∧
    ∀ b, b ∈ σ'.live ↔ b = (buf, 24 * t.len) ∨ b ∈ σ.live

/-- **`weights_of`'s contract**, for both tables. -/
def WeightsOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ t ∈ weightTables, ∀ σ R words,
    SpecOrAlloc (Kraken.label! weightsOfLabel) (WeightsOfPre rt S σ R t words) (WeightsOfPost rt S σ t words)

end

end ProverAsm.Contract.KeccakGkr.Open
