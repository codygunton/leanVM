module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish

/-!
# C4 and C5 on a record: the NTT's and the Merkle builder's rows at a function's entry

C4.01 (`standard(out = RDI, dim = RSI)`), C4.02 (`twiddle(table = RDI, layer = RSI, block = RDX)`), C5.02
(`MerkleBuilder::new(out = RDI, numLeaves = RSI, rowWords = RDX, dataWords = RCX, leafWords = R8)`), C5.03 (`absorb`, the
precondition of C2.07:absorb), C5.03:complete (`complete(builder = RDI, level = RSI, first = RDX, n = RCX)`), C5.05:finish
(`finish(out = RDI, builder = RSI)`).

Each is a contract's row (`Rows/Plain.lean`, C2.05): one stop `entry`, the placements as `placedP`, the callees' contracts as
`contract`, the stacks and the runtime as `model`, one premise per conjunct of the precondition. The word counts and `dim` etc.
are the registers: the theorem's equations `rsi = dim` are the ghosts' choice, so only the bounds on them are checked.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- **C4.01.** `C401`: the placement, the contracts and the stack bounds, then `StandardSpec rt S`. -/
def c401 : Row where
  id := "C4.01"
  thm := "Deployment.C4.Target.C401"
  stops := [entryStop ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code]
  premises := [
    placedP "Placed Ntt.AdditiveNttF64Standard.code k" ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code,
    model "6648 + Sc ≤ S, invStack ≤ Sc" "the stacks of the model: chosen",
    contract "MallocSpec rt Sc",
    contract "MemcpySpec Sc",
    contract "MemsetSpec Sc",
    contract "F64::inv's contract (InvPre / InvPost)",
    contract "FreeSpec rt S",
    dfAt "entry" "StandardPre",
    rspModAt "entry" "StandardPre" 16 8,
    rtPreAt "entry" "StandardPre",
    mappedAt "entry" "StandardPre" "rdi" 48,
    needs "StandardPre: TablesAt m S standardTables" "tablesAtB (Kinds.lean)",
    needs "StandardPre: Regions σ m S ((rdi, 48) :: tableRegions standardTables)" "regionsB (Kinds.lean)",
    onStop "entry" "StandardPre: 1 ≤ dim ≤ 63 (dim = rsi)" ["rsi"] fun s ↦ decide (1 ≤ regNat s "rsi" ∧ regNat s "rsi" ≤ 63)]

/-- **C4.02.** `C402`: `Placed AdditiveNttF64Twiddle.code k → TwiddleSpec`. -/
def c402 : Row where
  id := "C4.02"
  thm := "Deployment.C4.Target.C402"
  stops := [entryStop ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code]
  premises := [
    placedP "Placed Ntt.AdditiveNttF64Twiddle.code k" ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code,
    stackAt "entry" "TwiddlePre dim layer block" "twiddleStack" ProverAsm.Statement.Commit.X64.twiddleStack,
    needs "TwiddlePre dim layer block: TablesAt m twiddleStack twiddleTables" "tablesAtB (Kinds.lean)",
    needs "TwiddlePre dim layer block: NttAt m.dmem rdi ev tb dim, its regions off the stack, dim ≤ 63" "nttAtB (the table's header and buffers)",
    onStop "entry" "TwiddlePre dim layer block: layer < dim (layer = rsi < 63 here; with dim ≤ 63)" ["rsi"] fun s ↦
      decide (regNat s "rsi" < 63),
    onStop "entry" "TwiddlePre dim layer block: block < 2^layer (block = rdx, layer = rsi)" ["rdx", "rsi"] fun s ↦
      decide (regNat s "rsi" < 64 ∧ regNat s "rdx" < 2 ^ regNat s "rsi"),
    needs "TwiddlePre dim layer block: layer < dim (dim from the table at rdi)" "nttAtB (the table's header)"]

/-- **C5.02.** `C502`: the placement, the contracts, the stack bound, then `NewSpec rt Srt lanes`. -/
def c502 : Row where
  id := "C5.02"
  thm := "Deployment.C5.Target.C502"
  stops := [entryStop ProverX64V3Clmul.Commit.MerkleBuilderNew.code]
  premises := [
    placedP "Placed Commit.MerkleBuilderNew.code k" ProverX64V3Clmul.Commit.MerkleBuilderNew.code,
    model "608 + Sc ≤ Srt ≤ S" "the stacks of the model: chosen",
    contract "MallocSpec rt Srt",
    contract "CallocSpec rt Srt",
    contract "KeccakFSpec",
    rtPreAt "entry" "NewPre",
    dfAt "entry" "NewPre",
    rspModAt "entry" "NewPre" 16 8,
    mappedAt "entry" "NewPre" "rdi" 328,
    needs "NewPre: TablesAt m S keccakFTables" "tablesAtB (Kinds.lean)",
    needs "NewPre: Regions σ m S ((rdi, builderBytes) :: tableRegions keccakFTables)" "regionsB (Kinds.lean)",
    onStop "entry" "NewPre: 8 * rowWords < 2^64 (rdx)" ["rdx"] fun s ↦ decide (8 * regNat s "rdx" < 2 ^ 64),
    onStop "entry" "NewPre: 8 * dataWords < 2^64 (rcx)" ["rcx"] fun s ↦ decide (8 * regNat s "rcx" < 2 ^ 64),
    onStop "entry" "NewPre: 8 * leafWords < 2^64 (r8)" ["r8"] fun s ↦ decide (8 * regNat s "r8" < 2 ^ 64)]

/-- **C5.03.** `C503` (`absorb_spec`): the three placements, the contracts, then `AbsorbSpec rt S lanes`; the precondition is C2.07's. -/
def c503 : Row where
  id := "C5.03"
  thm := "Deployment.C5.Target.C503"
  stops := [entryStop ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code]
  premises := [
    placedP "Placed Commit.MerkleBuilderAbsorb.code k" ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code,
    placedP "Placed Commit.MerkleProgressClosure0.code ki" ProverX64V3Clmul.Commit.MerkleProgressClosure0.code,
    placedP "Placed Commit.MerkleProgressClosure02.code kc" ProverX64V3Clmul.Commit.MerkleProgressClosure02.code,
    model "0 < lanes ≤ 512, the stack sums ≤ S" "lanes and the stacks of the model: chosen",
    contract "OnceCallSpec rt S0",
    contract "CallocSpec rt S0",
    contract "LeafHashSpec Sl",
    contract "HashManySpec Sh",
    contract "MemcpySpec Sm",
    contract "CompleteSpec Sc lanes"] ++ absorbPre "AbsorbPre rt S lanes σ st np up ups fp done first xs"

/-- **C5.03:complete.** `C503Complete`: the placement and `HashManySpec S0`, the stack bound, then `CompleteSpec S lanes`. -/
def c503Complete : Row where
  id := "C5.03:complete"
  thm := "Deployment.C5.Target.C503Complete"
  stops := [entryStop ProverX64V3Clmul.Commit.MerkleBuilderComplete.code]
  premises := [
    placedP "Placed Commit.MerkleBuilderComplete.code k" ProverX64V3Clmul.Commit.MerkleBuilderComplete.code,
    contract "HashManySpec S0",
    model "fsz + hashManyStack S0 ≤ S; StackOk m S" "S, S0 are chosen; checked as stackB at entry once S is fixed",
    dfAt "entry" "CompletePre",
    builderAtP "CompletePre" "rdi",
    builderP "CompletePre" "rdi" "NodesBound st" fun _ v ↦ nodesBoundB v.st,
    mappedAt "entry" "CompletePre" "rdi" 328,
    needs "CompletePre: ∀ r ∈ builderRegions, OffStack m S r.1 r.2, and the regions pairwise Apart" "offStackB, regionsB (Kinds.lean)",
    onStop "entry" "CompletePre: n = 2^k (n = rcx)" ["rcx"] fun s ↦ isPow2 (regNat s "rcx"),
    onStop "entry" "CompletePre: first % n = 0 (first = rdx, n = rcx)" ["rdx", "rcx"] fun s ↦
      decide (0 < regNat s "rcx") && decide (regNat s "rdx" % regNat s "rcx" = 0),
    builderP "CompletePre" "rdi" "st.cut ≤ level (level = rsi), first + n ≤ st.width level (first = rdx, n = rcx)" fun s v ↦
      decide (v.st.cut ≤ regNat s "rsi") && decide (regNat s "rdx" + regNat s "rcx" ≤ v.st.width (regNat s "rsi")),
    builderP "CompletePre" "rdi" "Builder.CompleteOk keccakF1600 64 st level first n (level = rsi, first = rdx, n = rcx)"
      fun s v ↦ completeOkB LeanVM.Semantics.keccakF1600 64 v.st (regNat s "rsi") (regNat s "rdx") (regNat s "rcx"),
    needs "CompletePre: TablesAt m S absorbTables" "tablesAtB (Kinds.lean)",
    needs "CompletePre: ∀ r ∈ builderRegions, ApartTables r.1 r.2 absorbTables" "apartTablesB (Kinds.lean)",
    needs "CompletePre: GotAt m S builderRegions [\"memcpy\"]" "gotAtB (Kinds.lean)"]

/-- **C5.05:finish.** `C505Finish`: the placement, the contracts, the bounds, then `FinishSpec rt S lanes`. -/
def c505Finish : Row where
  id := "C5.05:finish"
  thm := "Deployment.C5.Target.C505Finish"
  stops := [entryStop ProverX64V3Clmul.Commit.MerkleBuilderFinish.code]
  premises := [
    placedP "Placed Commit.MerkleBuilderFinish.code k" ProverX64V3Clmul.Commit.MerkleBuilderFinish.code,
    model "Sr + 64 ≤ S, 0 < lanes ≤ 512" "the stack and lanes of the model: chosen",
    contract "ReallocSpec rt Sr",
    contract "DropSpec rt S (drop_in_place::<Progress>)",
    rtPreAt "entry" "FinishPre",
    dfAt "entry" "FinishPre",
    builderAtP "FinishPre" "rsi",
    mappedAt "entry" "FinishPre" "rsi" 328,
    mappedAt "entry" "FinishPre" "rdi" 40,
    needs "FinishPre: Regions σ m S ((rdi, 40) :: builderRegions)" "regionsB (Kinds.lean)",
    builderLiveP "FinishPre" "rsi",
    builderP "FinishPre" "rsi" "∃ done, FlagsAt m.dmem st fp done (done: the flags set)" fun s v ↦ flagsAtB s v]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
