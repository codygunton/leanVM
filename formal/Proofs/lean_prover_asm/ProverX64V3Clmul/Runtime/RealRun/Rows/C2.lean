module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Builder
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure0
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete

/-!
# C2 on a record: the rows at a function's entry (C2.01, C2.03, C2.03:confined, C2.04, C2.04:normal, C2.06, C2.07:absorb)

Each is a contract's row (`Rows/Plain.lean`, C2.05): one stop `entry`, the first arrival at the function's first directive; the
placements of the theorem as `placedP`, the callee contracts as `contract`, the ghost `S` (the scratch stack of the callees) as
`model`, and one premise per conjunct of the precondition.

The registers at the entry are the arguments: `keccak_f(a)`: RDI. `hash_many_from_state_uninit(data, len, state, out)`: RDI, RSI =
`dataLen`, RDX = `len`, RCX, R8, R9 = `outLen`. `LeafHasher::hash(h, rows, rowsLen, out, count)`: RDI, RSI, RDX, RCX, R8.
`positions::linear(a, out)`: RDI, RSI.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.Keccak

@[expose] public section

/-- The conjuncts of `HashManyPre S` at `entry`. -/
def hashManyPre (pre : String) : List Premise := [
  dfAt "entry" pre,
  model s!"{pre}: StackOk m (hashManyStack S)" "S is chosen; checked as stackB at entry once S is fixed",
  needs s!"{pre}: TablesAt m (hashManyStack S) hashManyTables" "tablesAtB (Kinds.lean)",
  onStop "entry" s!"{pre}: outLen % 32 = 0 (outLen = r9)" ["r9"] fun s ↦ decide (regNat s "r9" % 32 = 0),
  onStop "entry" s!"{pre}: outLen < 2^63" ["r9"] fun s ↦ decide (regNat s "r9" < 2 ^ 63),
  onStop "entry" s!"{pre}: dataLen = outLen / 32 * len (dataLen = rsi, len = rdx)" ["rsi", "r9", "rdx"] fun s ↦
    decide (regNat s "rsi" = regNat s "r9" / 32 * regNat s "rdx"),
  needs s!"{pre}: BufAt m n data dataLen (rdi, rsi)" "bufAtB (Kinds.lean)",
  needs s!"{pre}: BufAt m n state 200 (rcx)" "bufAtB (Kinds.lean)",
  needs s!"{pre}: BufAt m n out outLen (r8, r9)" "bufAtB (Kinds.lean)",
  apartRegsAt "entry" pre "r8" "r9" "rdi" "rsi",
  apartRegAt "entry" pre "r8" "r9" "rcx" 200,
  needs s!"{pre}: ApartTables out outLen hashManyTables" "apartTablesB (Kinds.lean)",
  needs s!"{pre}: GotAt m n [(out, outLen)] [\"memcpy\"]" "gotAtB (Kinds.lean)"]

/-- **C2.03.** `hash_many_spec_placed`: both placements, `MemcpySpec S`, then `HashManySpec S`. -/
def c203 : Row where
  id := "C2.03"
  thm := "Deployment.C2.Target.hash_many_spec_placed"
  stops := [entryStop ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code]
  premises := [
    placedP "Placed Keccak.LanesHashManyFromStateUninit.code k" ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
    placedP "Placed Keccak.Keccak256KeccakF.code kf" ProverX64V3Clmul.Keccak.Keccak256KeccakF.code,
    contract "MemcpySpec S"] ++ hashManyPre "HashManyPre S"

/-- **C2.03:confined.** `hash_many_specIn`: both placements, then `HashManySpecIn S`, whose precondition is `HashManyPre S`'s kinds. -/
def c203Confined : Row where
  id := "C2.03:confined"
  thm := "Deployment.C2.Target.hash_many_specIn"
  stops := [entryStop ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code]
  premises := [
    placedP "Placed Keccak.LanesHashManyFromStateUninit.code k" ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
    placedP "Placed Keccak.Keccak256KeccakF.code kf" ProverX64V3Clmul.Keccak.Keccak256KeccakF.code] ++
    hashManyPre "HashManySpecIn S (HashManyPre S's kinds)"

/-- The conjuncts of `LeafHashPre S` at `entry`: `h` = RDI, `rows` = RSI, `rowsLen` = RDX, `out` = RCX, `count` = R8. -/
def leafHashPre (pre : String) : List Premise := [
  dfAt "entry" pre,
  model s!"{pre}: StackOk m (leafHashStack S)" "S is chosen; checked as stackB at entry once S is fixed",
  needs s!"{pre}: TablesAt m n hashManyTables" "tablesAtB (Kinds.lean)",
  needs s!"{pre}: LeafHasherAt m.dmem h staged rowBytes image (the tag, row_bytes and image words at rdi)" "wordAtB (Kinds.lean)",
  needs s!"{pre}: staged → 0 < image ≤ stageTileBytes, 0 < rowBytes, stageTileBytes * rowBytes < 2^64" "wordAtB (the words at rdi)",
  needs s!"{pre}: rowsLen = count * rowBytes (rdx = r8 * the word at rdi + 8)" "wordAtB (the words at rdi)",
  onStop "entry" s!"{pre}: rowsLen < 2^63 (rdx)" ["rdx"] fun s ↦ decide (regNat s "rdx" < 2 ^ 63),
  onStop "entry" s!"{pre}: 32 * count < 2^63 (r8)" ["r8"] fun s ↦ decide (32 * regNat s "r8" < 2 ^ 63),
  needs s!"{pre}: BufAt m n h 224 (rdi)" "bufAtB (Kinds.lean)",
  needs s!"{pre}: BufAt m n rows rowsLen (rsi, rdx)" "bufAtB (Kinds.lean)",
  needs s!"{pre}: BufAt m n out (32 * count) (rcx, r8)" "bufAtB (Kinds.lean)",
  onStop "entry" s!"{pre}: Apart out (32 * count) h 224" ["rcx", "r8", "rdi"] fun s ↦
    apartB (reg64 s "rcx") (32 * regNat s "r8") (reg64 s "rdi") 224,
  onStop "entry" s!"{pre}: Apart out (32 * count) rows rowsLen" ["rcx", "r8", "rsi", "rdx"] fun s ↦
    apartB (reg64 s "rcx") (32 * regNat s "r8") (reg64 s "rsi") (regNat s "rdx"),
  needs s!"{pre}: ApartTables out (32 * count) hashManyTables" "apartTablesB (Kinds.lean)",
  needs s!"{pre}: GotAt m n [(out, 32 * count)] [\"memset\", \"memcpy\"]" "gotAtB (Kinds.lean)"]

/-- **C2.04.** `leaf_hash_specIn_placed`: the three placements, then `LeafHashSpecIn S`. -/
def c204 : Row where
  id := "C2.04"
  thm := "Deployment.C2.Target.leaf_hash_specIn_placed"
  stops := [entryStop ProverX64V3Clmul.Commit.LeafHasherHash.code]
  premises := [
    placedP "Placed Commit.LeafHasherHash.code k" ProverX64V3Clmul.Commit.LeafHasherHash.code,
    placedP "Placed Keccak.LanesHashManyFromStateUninit.code km" ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
    placedP "Placed Keccak.Keccak256KeccakF.code kf" ProverX64V3Clmul.Keccak.Keccak256KeccakF.code] ++
    leafHashPre "LeafHashSpecIn S (LeafHashPre S's kinds)"

/-- **C2.04:normal.** `leaf_hash_correct`: the placement, `LeafHashCallees S`, then `LeafHashSpec S`. -/
def c204Normal : Row where
  id := "C2.04:normal"
  thm := "Deployment.C2.Target.leaf_hash_correct"
  stops := [entryStop ProverX64V3Clmul.Commit.LeafHasherHash.code]
  premises := [
    placedP "Placed Commit.LeafHasherHash.code k" ProverX64V3Clmul.Commit.LeafHasherHash.code,
    contract "LeafHashCallees S (HashManySpec S, MemsetSpec S, MemcpySpec S)"] ++ leafHashPre "LeafHashPre S"

/-- **C2.06.** `linear_spec`: `Placed Keccak.WitnessXor.code k → LinearSpec`. `a` = RDI, `out` = RSI. -/
def c206 : Row where
  id := "C2.06"
  thm := "Deployment.C2.Target.linear_spec"
  stops := [entryStop ProverX64V3Clmul.Keccak.WitnessXor.code]
  premises := [
    placedP "Placed Keccak.WitnessXor.code k" ProverX64V3Clmul.Keccak.WitnessXor.code,
    dfAt "entry" "LinearPre",
    stackAt "entry" "LinearPre" "linearStack" linearStack,
    needs "LinearPre: TablesAt m linearStack linearTables" "tablesAtB (Kinds.lean)",
    needs "LinearPre: BufAt m linearStack a positionsBytes (rdi)" "bufAtB (Kinds.lean)",
    needs "LinearPre: BufAt m linearStack out positionsBytes (rsi)" "bufAtB (Kinds.lean)",
    apartAt "entry" "LinearPre" "rsi" positionsBytes "rdi" positionsBytes,
    needs "LinearPre: ApartTables out positionsBytes linearTables" "apartTablesB (Kinds.lean)"]

/-- The tier's batch width, `lanes()` of `x86v3clmul`. -/
def tierLanes : Nat := 4

/-- The builder's ghosts at the register `r` (`bviewOf`). -/
def bviewAt (s : Stop) (r : String) : BView := bviewOf s (reg64 s r) tierLanes

/-- The ghosts' summary, for the row's output. -/
def bviewText (v : BView) : String :=
  s!"st: {v.st.numLeaves} leaves, cut {v.st.cut}, flags {if v.fp.isSome then "initialized" else "none"}; every node from the cut up written"

/-- `BuilderAt m.dmem p lanes st np up ups fp`, `p` the register `r`, the ghosts read off the builder (`bviewOf`). -/
def builderAtP (pre r : String) : Premise :=
  { name := s!"{pre}: BuilderAt m.dmem {r} lanes st np up ups fp (lanes = {tierLanes})", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦
      let v := bviewAt s r
      (verdictOf (builderAtB s (reg64 s r) tierLanes v) (showRegs s [r]), bviewText v) }

/-- The builder's buffers at the register `r` that are not empty are live blocks of `σ`. -/
def builderLiveP (pre r : String) : Premise :=
  { name := s!"{pre}: the builder's buffers are live blocks of σ (∀ r ∈ builderRegions.tail, 0 < r.2 → r ∈ σ.live)",
    stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦
      (verdictOf (builderLiveB c.rcd s (reg64 s r) (bviewAt s r)) (showRegs s [r]), "σ from stop.live") }

/-- A property of the builder's ghosts at the register `r`. -/
def builderP (pre r name : String) (f : Stop → BView → Bool) : Premise :=
  onStop "entry" s!"{pre}: {name}" [r] fun s ↦ f s (bviewAt s r)

@[nospecialize, noinline] def onceErrnoOkL (L : Kraken.Labels) (s : Stop) (S : Nat) (w : BitVec 64) : Bool :=
  @onceErrnoOkB L s S w

@[nospecialize, noinline] def claimOnceVtableAtL (L : Kraken.Labels) (s : Stop) : Bool := @claimOnceVtableAtB L s

@[nospecialize, noinline] def errnoNotOwnedL (L : Kraken.Labels) (R : Rec) (s : Stop) : Bool :=
  notOwnedB R s (@gotAddr L "__errno_location") 8

/-- The conjuncts of `AbsorbPre rt S lanes σ st np up ups fp done first xs` at `entry`: the builder `rdi`, `first` = RSI, `xs` at RDX
with `xs.length` = RCX. The ghosts `rt`, `σ`, `st`, `np`, `up`, `ups`, `fp`, `done` are the runtime's and the builder's. -/
def absorbPre (pre : String) : List Premise := [
  rtPreAt "entry" pre,
  dfAt "entry" pre,
  rspModAt "entry" pre 16 8,
  builderAtP pre "rdi",
  mappedAt "entry" pre "rdi" 328,
  builderP pre "rdi" "FlagsAt m.dmem st fp done (done: the flags set)" fun s v ↦ flagsAtB s v,
  builderP pre "rdi" "LeafOk st.leaves" fun _ v ↦ leafOkB v.st.leaves,
  builderLiveP pre "rdi",
  builderP pre "rdi" "first = rsi ≤ st.numLeaves" fun s v ↦ decide (regNat s "rsi" ≤ v.st.numLeaves),
  onStop "entry" s!"{pre}: KsAt m.dmem rdx xs, xs.length = rcx (xs the rcx words at rdx)" ["rdx", "rcx"] fun s ↦
    ksAtB s (reg64 s "rdx") (ksOf s (reg64 s "rdx") (regNat s "rcx")),
  onStop "entry" s!"{pre}: 8 * xs.length < 2^63 (xs.length = rcx)" ["rcx"] fun s ↦ decide (8 * regNat s "rcx" < 2 ^ 63),
  needs s!"{pre}: TablesAt m S absorbTables" "tablesAtB (Kinds.lean)",
  { name := s!"{pre}: ClaimOnceVtableAt m.dmem", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ (verdictOf (claimOnceVtableAtL (labelsOnce h) s) "", "") },
  needs s!"{pre}: Regions σ m S (rows, builder's regions, tables, the call_mut slot)" "regionsB (Kinds.lean: apart, off the stack, not owned, off the GOT slots)",
  { name := s!"{pre}: OnceErrnoOk S m (rdi + 304)", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦
      (verdictOf (onceErrnoOkL (labelsOnce h) s libStack (reg64 s "rdi" + 304#64)) (showRegs s ["rdi", "rsp"]),
        s!"S = {libStack}") },
  { name := s!"{pre}: ∀ i < 8, ¬ σ.own (gotAddr \"__errno_location\" + i)", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦
      (verdictOf (errnoNotOwnedL (labelsOnce h) c.rcd s) "", "σ from stop.live") }]

/-- **C2.07:absorb.** `absorb_spec_stack`: the seven placements, the runtime's contracts, then `AbsorbSpec` for four lanes. -/
def c207Absorb : Row where
  id := "C2.07:absorb"
  thm := "Deployment.C2.Target.absorb_spec_stack"
  stops := [entryStop ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code]
  premises := [
    placedP "Placed Commit.MerkleBuilderAbsorb.code k" ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code,
    placedP "Placed Commit.MerkleProgressClosure0.code ki" ProverX64V3Clmul.Commit.MerkleProgressClosure0.code,
    placedP "Placed Commit.MerkleProgressClosure02.code kc" ProverX64V3Clmul.Commit.MerkleProgressClosure02.code,
    placedP "Placed Commit.LeafHasherHash.code kl" ProverX64V3Clmul.Commit.LeafHasherHash.code,
    placedP "Placed Keccak.LanesHashManyFromStateUninit.code kh" ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
    placedP "Placed Keccak.Keccak256KeccakF.code kf" ProverX64V3Clmul.Keccak.Keccak256KeccakF.code,
    placedP "Placed Commit.MerkleBuilderComplete.code km" ProverX64V3Clmul.Commit.MerkleBuilderComplete.code,
    contract "OnceCallSpec rt (S0 + closureFrame)",
    contract "CallocSpec rt S0",
    contract "MemsetSpec S0",
    contract "MemcpySpec S0",
    model "the stack bounds of AbsorbSpec's sums ≤ S" "the model's stacks: chosen"] ++
    absorbPre "AbsorbPre rt S 4 σ st np up ups fp done first xs"

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
