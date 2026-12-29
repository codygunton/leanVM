module

public import ProverAsm.Contract.Bus.TableInputs
public import ProverAsm.Model.KeccakGkr.Stage.Weights
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `verifier::keccak::weights_of`'s contract, as `cpu::prove_execution` calls it

`weights_of(windows, words, len)` returns `len` weights: for each word `w`, each of its windows and each bit `z` of the
window, `words[w] · x^(to + z)` added at `64 · slot + from + z`. RDI has the result's 24 bytes, RSI the address of the
function `windows`, RDX and RCX the slice `words`, R8 `len`.

`prove_execution` calls it twice, with constants (`weightTables`): `output_word_windows` on 36 words for 1600 weights,
and `input_word_windows` on 27 words for 4096. The compiler specialized the code to these calls: it zeroes at least one
element, its loop over the words runs at least once, and it does not check `24 · len` for overflow. So the contract is
for these two tables, `1 ≤ |words| ≤ t.words`.

The result is the model's `Stage.weightsOf`. The only stop is a failed allocation (`AllocStop`): the bounds check on the
index and the two checks in the window functions pass, since every window of both tables lies in the first `len` bits.

**The data the code reads is a premise here**: its constants (`weightsConsts`, `.LCPI1159_*`), their alignments
(`weightsAligns`), and the two tables of windows (`keccakWindowsTables`). No definition of the trusted statement gives
them for this function. The caller derives them from the checked image (`proveObjects`).
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.WeightsOf

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Build.X64 (keccakWindowsTables)
open ProverAsm.Contract.Bus.TableInputs (bufBlock)

/-- `verifier::keccak::weights_of`. -/
def weightsOfLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak10weights_of"

/-- `verifier::keccak::output_word_windows`. -/
def outputWordWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak19output_word_windows"

/-- `verifier::keccak::input_word_windows`. -/
def inputWordWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak18input_word_windows"

/-- A table of windows that `weights_of` is called with: the function that `windows` points to, its number of words, its
windows, and the number of weights. -/
structure WeightTable where
  fnLabel : Label
  words : Nat
  windows : Nat → List Window
  len : Nat

/-- The output words' table: 1600 weights. -/
def outputTable : WeightTable := ⟨outputWordWindowsLabel, keccakOutputWords, outputWordWindows, keccakBits⟩

/-- The input words' table: 64 weights for each slot of `q_keccak`, 4096 in all. -/
def inputTable : WeightTable :=
  ⟨inputWordWindowsLabel, keccakInputWords, inputWordWindows, 64 * (qkeccakSlots + qkeccakSpare)⟩

/-- The two tables of `prove_execution`'s calls. -/
def weightTables : List WeightTable := [outputTable, inputTable]

/-- `weights_of`'s constants: the masks of the four classes of bit positions, and the byte reversal and nibble tables of
its bit reversal. -/
def weightsConsts : List (Label × List UInt8) :=
  let c0 : UInt8 := 0x11; let c1 : UInt8 := 0x22; let c2 : UInt8 := 0x44; let c3 : UInt8 := 0x88
  [(".LCPI1159_0", [c1, c0].flatMap (List.replicate 8)),
    (".LCPI1159_1", [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]), (".LCPI1159_2", List.replicate 16 15),
    (".LCPI1159_3", [0, 128, 64, 192, 32, 160, 96, 224, 16, 144, 80, 208, 48, 176, 112, 240]),
    (".LCPI1159_4", [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]),
    (".LCPI1159_5", [c3, c1].flatMap (List.replicate 8)), (".LCPI1159_6", [c0, c2].flatMap (List.replicate 8)),
    (".LCPI1159_9", List.replicate 16 c3), (".LCPI1159_7", [c2, c3, c1, c0].flatMap (List.replicate 8)),
    (".LCPI1159_8", [c0, c1, c3, c2].flatMap (List.replicate 8))]

/-- The constants that the code loads with `vmovdqa`, and their alignments. -/
def weightsAligns : List (Label × Nat) :=
  [(".LCPI1159_0", 16), (".LCPI1159_1", 16), (".LCPI1159_2", 16), (".LCPI1159_3", 16), (".LCPI1159_4", 16),
    (".LCPI1159_8", 32)]

/-- What `weights_of` and the two window functions read. -/
def weightsData : List (Label × List UInt8) := weightsConsts ++ keccakWindowsTables

/-- `weights_of`'s entry state for the table `t` and the words `ws`, with `S` bytes of stack: the runtime at `σ`, the
direction flag clear, RSP `8` modulo `16`; the arguments; the result's 24 bytes; the data it reads (`weightsData`,
`weightsAligns`), which with the words is apart from the result. -/
def WeightsOfPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (t : WeightTable) (ws : List E)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ reg m .rsi = addrOf t.fnLabel ∧
    EsAt m.dmem (reg m .rdx) ws ∧ (reg m .rcx).toNat = ws.length ∧ 1 ≤ ws.length ∧ ws.length ≤ t.words ∧
    (reg m .r8).toNat = t.len ∧ Mapped m.dmem (reg m .rdi) 24 ∧ Statement.TablesAt m S weightsData ∧
    (∀ a ∈ weightsAligns, (addrOf a.1).toNat % a.2 = 0) ∧
    RegionsRo σ m S [(reg m .rdi, 24)] ((reg m .rdx, 24 * ws.length) :: Statement.tableRegions weightsData)

/-- `weights_of`'s return: at RDI a `Vec<F192>` of capacity `t.len` with the model's weights, its buffer the one new
live
block, handed out during the call; memory changed only in the result and the runtime's; the runtime owns none of the
result; the hole kept; the direction flag clear. -/
def WeightsOfPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (t : WeightTable) (ws : List E)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ (σ' : RtState) (p : BitVec 64), RtPost rt S σ σ' (InRange a 24) m m' ∧ NoGift σ σ' m ∧ HoleKept m m' ∧
    m'.df = false ∧ VecEAt m'.dmem a p (ProverAsm.Model.KeccakGkr.Stage.weightsOf t.windows ws t.len).toList ∧
    UsizeAt m'.dmem a t.len ∧ σ'.live = bufBlock p (24 * t.len) ++ σ.live ∧ Fresh S σ σ' m m' p (24 * t.len)

/-- **`weights_of`'s contract**, for both tables: it returns as `WeightsOfPost`, or stops at a failed allocation. -/
def WeightsOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ t ∈ weightTables, ∀ σ ws,
    SpecOrStopIn AllocStop (Kraken.label! weightsOfLabel) (WeightsOfPre rt S σ t ws) (WeightsOfPost rt S σ t ws)

end ProverAsm.Contract.Bus.WeightsOf

end
