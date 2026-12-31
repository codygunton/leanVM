module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# Wave 3, C8 on a record: the bus balance, the products, the table sumcheck (`drafts/targets/C8.01.lean` to `C8.10.lean`)

No Target file of C8 is on main, so each row is checked against its draft text (`DeploymentDraft.C8_0x`). C8.03 is not in this wave's list.

| row | text | stops |
|---|---|---|
| `C8.01` | `BusCallInputs` | `prove_execution` 3748 |
| `C8.02` | `LeavesAtProductsCall` | `prove_balance`'s entry |
| `C8.04` | `LeaveGroupsOwned` | `leave_groups`' entry |
| `C8.04:fold` | `VerticalFoldInstall` | `prove_products_with` 8350 |
| `C8.05` | `PositiveDepthProducts` | `prove_products_with`'s entry |
| `C8.05:root` | `BalancedFingerprintsHaveSharedRoot` | none: a statement of the model |
| `C8.06` | `DecompositionLoop` | `prove_balance`'s entry, 4805 (side 0) |
| `C8.06:mle` | `DecompositionMleCall` | `prove_balance`'s entry, 5273 |
| `C8.07` | `BytecodeShareReturn` | `prove_balance`'s entry, 4805 (the fourth arrival: side 3) |
| `C8.07:slot` | `PublicSlotMleCall` | `prove_balance`'s entry, 5456 |
| `C8.08` | `TableInputCall` | `prove_execution` 4857 |
| `C8.09` | `RoundsToClaims` | `table_sumcheck::prove`'s entry |
| `C8.10` | `TableReturnAtCaller` | `prove_execution` 5292 (the call), `table_sumcheck::prove`'s entry |
| `C8.10:column` | `OriginalColumnMleCall` | `table_sumcheck::prove` 5287 |

`scaledInputs` (C8.08), `roundScript` (C8.09) and `ClaimMleArguments` (C8.10) are definitions that their statements use, not statements: no row.

**Where a text's state is the conclusion** (the `post` of `FragmentOrStop`, `SpecOrStop`'s second predicate, an `Eventually` target) no premise is
listed: C8.01's `BalancePre` and `BalanceEntry` at the call, C8.02's `ProductsPre` at the callee, C8.08's `TablePre` at the callee. Only the
hypotheses' states are stops. The stops at directives 4805, 5273, 5456, 5287, 5292, 8350 are the texts' (`cD`, `(cJc s).i`, `5456`, `5287`) or
the call sites that the texts name; the directives of `cJc` and of the `Out`/`Hp` cuts are `[INFERENCE]` from the draft's docstrings (the cut
definitions of C8.06 `cJc` are on `a-balC2`, not on main).

**Ghosts.** `k kt`: the placements' directives on the host. `σ`: `Stop.σ`. `T pool wp cell sc`: `TOPOLOGY`/`POOL` words, `fs_base`s, `SCRATCH` lines
(`poolReady`, to come). `a : BalanceArgs / ProductsArgs / TableArgs`: read at the stop (their words, `needs`). `rt S Sb Sg Sm Sc`: the model's
runtime and stacks: chosen (`model`). `m₀`: the state at the function's entry (the stop `entry`). The ghost `g` of `At2` and the `stack`, `taus`:
the words of the frame, decoded at the stop.

**CONTRACTS** (`contract`): the relations `At2 … (cD s) (PDec …)`, `At2 … (cJc s) (PJc …)` over the entry state and the state at a cut (the cut's
registers and frame words and the invariant `Out`, `Hp` that the cut keeps); the stability clause of `BalancePre` (`∀ d, … → a.InputsAt m d`).

**Checks missing** (`needs`): `keAtB`/`ksAtB`, `layoutAtB`, `proverStateAtB`, `rcAtB`, `balanceInputsAtB`, `busProofAtB`, `leavesAtB`, `leavesOfB`,
`layerAtB`, `groupAtB`, `tableInputAtB`, `esAtB`, `regionsB`, `scratchPreB`, `panicFreeB`, `rodataPreB`, `rodataSafeB`, `sharedApartB`,
`vtablesAtB`, `liveBlocksB`, `at2B`, `poolReadyB`, `tlsIndexB`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64

@[expose] public section

abbrev leafCode : List Directive := ProverX64V3Clmul.Bus.LeafProveBalance.code
abbrev leaveGroupsCode : List Directive := ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code
abbrev productsCode : List Directive := ProverX64V3Clmul.Bus.GkrProveProductsWith.code
abbrev tableCode : List Directive := ProverX64V3Clmul.Bus.TableSumcheckProve.code

/-- `PsPre σ ps t m.dmem` where `ps` is read from `src` (a register or a stack word): the three conjuncts. -/
def psPre (pre src : String) : List Premise :=
  needsAll pre [
    (s!"PsPre: ProverStateAt σ m.dmem ({src}) the sponge, the proof, the openings and their heap blocks", "proverStateAtB (the ProverState's words)"),
    ("PsPre: t.sponge.ground = none (no grind's challenge waiting)", "proverStateAtB"),
    ("PsPre: RcAt m.dmem (the round constants)", "rcAtB")]

/-- `BalancePre rt S σ T pool wp cell sc a m` and `BalanceEntry rt S σ a m` at `stop`, every conjunct (`Contract/Bus/Balance.lean`,
`Contract/Bus/BalanceEntry.lean`). -/
def balancePre (stop pre : String) : List Premise := [
  dfAt stop pre,
  rspModAt stop pre 16 8,
  rtPreAt stop pre,
  poolReady stop pre,
  mappedAt stop pre "rdi" 120,
  frameRangeAt stop pre 8 64,
  onStop stop s!"{pre}: BalanceEntry.top: rsp + 72 ≤ 2^64" ["rsp"] fun s ↦ decide (regNat s "rsp" + 72 ≤ 2 ^ 64)] ++
  needsAll pre [
    ("a.InputsAt m m.dmem (the layout, the columns, the bytecode, the owners' lists)", "balanceInputsAtB"),
    ("a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits", "balanceInputsAtB (the bytecode's length word)"),
    ("∀ i < 3 * 2 ^ a.L.logBytecode, a.L.bytecode.getD i 0 = 0", "balanceInputsAtB (the first three slots zero)"),
    ("5 ≤ a.cols.length", "balanceInputsAtB (the columns' count)")] ++
  [contract s!"{pre}: ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.InputsAt m d (the inputs are read from their bytes alone)"] ++
  psPre pre "the eighth stack word" ++
  needsAll pre [
    ("RodataPre S balanceRodata rs m", "rodataPreB (balanceRodata)"),
    ("VtablesAt m.dmem (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables)", "vtablesAtB"),
    ("Regions σ m S rs (rs: the result, the ProverState and its blocks)", "regionsB (Regions.lean)"),
    ("ScratchPre T sc rs", "scratchPreB"),
    ("PanicFree S (rs ++ tableRegions balanceRodata ++ [rc] ++ sc.regions T) m", "panicFreeB"),
    ("RodataSafe σ pool wp T m.dmem (tableRegions balanceRodata ++ busShared)", "rodataSafeB"),
    ("∀ p, a.inputs p → ¬ InRegions rs p ∧ ¬ σ.own p ∧ ¬ InRegions (sc.regions T) p ∧ ¬ scratch m S p ∧ (m.dmem.get? p).isSome", "notOwnedB, offStackRangeB per input byte"),
    ("BalanceEntry.regions: Regions σ m S (preRs m a ++ [rc]) (the stack arguments' 64 bytes, the result, the ProverState)", "regionsB")]

/-- **C8.01, the call of `prove_balance`** (`BusCallInputs`): the state at 3748; the state at the call (`BalancePre`, `BalanceEntry`) is the
conclusion. -/
def c801Call : Row where
  id := "C8.01"
  thm := "DeploymentDraft.C8_01.BusCallInputs"
  stops := [atD "site" proveCode 3748]
  premises := provePlaced "site" ++ [
    model "LeanVM.Protocol.Verifier.buildLayout L.bytecode L.logMemory rows.toList = some L" "the model: the verifier's layout of the guest",
    model "rt S T pool wp cell sc (the runtime, its stack, the pool): the model's" "chosen; the pool's words are read for PoolReady",
    needs "KsAt m.dmem (proveOodLoc.stack m) stack" "ksAtB (the OOD packet's compressed stack: pointer from the frame, words)",
    needs "LayoutAt m.dmem (frameAt m 1896) (layoutOf L.logBytecode L.logMemory rows)" "layoutAtB (the layout's words at rsp + 1896)",
    needs "proveOodLoc.stackLen m = stack.length" "the frame word of the stack's length",
    frameRangeAt "site" "BusCallInputs" 2192 224,
    needs "PsPre σ (proveOodLoc.ps m) t m.dmem" "proverStateAtB (the ProverState's words at the frame's pointer)",
    needs "KsAt m.dmem bc L.bytecode" "ksAtB (the bytecode's buffer)",
    needs "colBufs.length = cols.length" "the columns' list (the frame's vectors)",
    needs "∀ c < cols.length, KsAt m.dmem (colBufs.getD c 0) (cols.getD c [])" "ksAtB per column",
    poolReady "site" "PoolReady σ T pool wp cell sc m.dmem"]

/-- **C8.02, the leaves and the products' call** (`LeavesAtProductsCall`): `prove_balance`'s entry (`BalancePre`, `BalanceEntry`). -/
def c802Leaves : Row where
  id := "C8.02"
  thm := "DeploymentDraft.C8_02.LeavesAtProductsCall"
  stops := [entryStop leafCode]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "Sb, Sg, T, pool, wp, cell, sc (the stacks and the pool)" "the model: chosen"] ++
    balancePre "entry" "BalancePre rt Sb σ T pool wp cell sc a m ∧ BalanceEntry rt Sb σ a m"

/-- `LeaveGroupsPre rt S σ st vp vc m` and the text's extra conjuncts at the entry of `leave_groups`. -/
def c804Owned : Row where
  id := "C8.04"
  thm := "DeploymentDraft.C8_04.LeaveGroupsOwned"
  stops := [entryStop leaveGroupsCode]
  premises :=
    placedAt "Placed Bus.QuaternaryLayerStateLeaveGroups.code k" leaveGroupsCode (symOf leaveGroupsCode) "entry" ++ [
    model "rt S" "the model's runtime and stack: chosen",
    rtPreAt "entry" "LeaveGroupsPre"] ++
    needsAll "LeaveGroupsPre" [
      ("LayerAt m.dmem (reg m .rdi) vp vc st (values, groups, ones, logical rows)", "layerAtB"),
      ("vc = 0 ∨ (vp, 24 * vc) ∈ σ.live", "liveBlocksB (stop.live)"),
      ("Regions σ m S [(rdi, 104)]", "regionsB (Regions.lean)")] ++ [
    onStop "entry" "LeaveGroupsPre: Mapped m.dmem rdi 104 (the state's 104 bytes)" ["rdi"] fun s ↦ mappedAtB s (reg64 s "rdi") 104] ++
    needsAll "" [
      ("st.groups.size ≤ gc, sn ≤ sc", "the state's words (the groups' and the spare's counts)"),
      ("VecAt m.dmem (rdi + 24) gp st.groups.size ∧ UsizeAt m.dmem (rdi + 24) gc", "vecAtB, usizeAtB (the groups' Vec)"),
      ("VecAt m.dmem (rdi + 48) sp sn ∧ UsizeAt m.dmem (rdi + 48) sc", "vecAtB, usizeAtB (the spare's Vec)"),
      ("∃ op oc, VecAt m.dmem (rdi + 72) op st.ones.length ∧ UsizeAt (rdi + 72) oc ∧ st.ones.length ≤ oc ∧ (oc = 0 ∨ (op, 16 * oc) ∈ σ.live) ∧ RegionsApart [(op, 16 * oc)] blocks", "vecAtB, liveBlocksB, regionsApartB"),
      ("∀ b ∈ blocks, b ∈ σ.live (blocks: the values', groups' and spare's allocations, the non-empty ones)", "liveBlocksB"),
      ("Regions σ m S ((rdi, 104) :: blocks)", "regionsB"),
      ("st.ones.Pairwise (fun r r' => r.1 ≤ r'.1)", "rangesAtB (the identity runs)"),
      ("∀ i, covered st.ones (16 i) (16 i + 16) = false → st.groups[i] ≠ none", "groupAtB, rangesAtB"),
      ("EsAt m.dmem (addrOf oneLabel) [1]", "esAtB at the host's label"),
      ("OffStack m S (addrOf oneLabel) 24", "offStackB at the host's label")] ++ [
    dfAt "entry" "LeaveGroupsOwned"]

/-- **C8.04, the vertical fold's teardown** (`VerticalFoldInstall`): the state at 8350 of `prove_products_with`. -/
def c804Fold : Row where
  id := "C8.04:fold"
  thm := "DeploymentDraft.C8_04.VerticalFoldInstall"
  stops := [atD "fold" productsCode 8350]
  premises :=
    placedAt "Placed Bus.GkrProveProductsWith.code k" productsCode (symOf productsCode) "fold" ++ [
    model "ProverAsm.Model.Gkr.verticalRows ≤ (trees 0).logicalRows" "the model: the trees' rows (chosen with the trees)",
    needs "RtAt rt σ m.dmem" "rtAtB (the runtime's invariant: a contract of the model)"] ++
    (List.range 3).flatMap (fun t ↦
      frameRangeAt "fold" s!"t = {t}, LayerAt m.dmem (frameAt m (1808 + 104 t)) (the state's 104 bytes)" (1808 + 104 * t) 104 :: needsAll s!"t = {t}" [
        ("LayerAt m.dmem (state m t) (vp t) (vc t) (trees t)", "layerAtB"),
        ("VecAt m.dmem (state + 24) (gp t) (trees t).groups.size ∧ UsizeAt (state + 24) (gc t)", "vecAtB, usizeAtB"),
        ("VecAt m.dmem (state + 48) (sp t) (next t).groups.size ∧ UsizeAt (state + 48) (sc t)", "vecAtB, usizeAtB"),
        ("gc t = 0 ∨ (gp t, 1536 * gc t) ∈ σ.live; sc t = 0 ∨ (sp t, 1536 * sc t) ∈ σ.live", "liveBlocksB"),
        ("∀ i < (next t).groups.size, GroupAt m.dmem (sp t + 1536 i) (next t).groups[i]", "groupAtB")])

/-- **C8.05:root** (`BalancedFingerprintsHaveSharedRoot`): a statement of the model alone. -/
def c805Root : Row where
  id := "C8.05:root"
  thm := "DeploymentDraft.C8_05.BalancedFingerprintsHaveSharedRoot"
  stops := []
  premises := [
    model "0 < D" "the model: no machine state",
    model "push.size = 2 ^ D, pull.size = 2 ^ D" "the model",
    model "push.toList.Perm pull.toList" "the model: the bus balance (the permutation of the padded fingerprints)"]

/-- `ProductsPre rt S σ T pool wp cell sc a m` at `stop`, every conjunct (`Statement/Bus/X64.lean`). -/
def productsPre (stop pre : String) : List Premise :=
  callHead stop pre 8 ++ [
  onStop stop s!"{pre}: Mapped m.dmem rdi productsBytes (= 96)" ["rdi"] fun s ↦ mappedAtB s (reg64 s "rdi") 96] ++
  needsAll pre [
    ("∀ t : Fin 3, LeavesAt m.dmem (rsi + leavesBytes t) (a.bufs t) (a.leaves t) ∧ LeavesOf (a.P t) a.D (a.leaves t)", "leavesAtB, leavesOfB"),
    ("∀ b ∈ a.taken, b ∈ σ.live", "liveBlocksB (stop.live)"),
    ("a.D = log2Ceil (a.leaves 0).values.length", "leavesAtB (the first tree's stored length)")] ++
  psPre pre "rdx" ++
  needsAll pre [
    ("RodataPre S productsRodata (a.regions m) m", "rodataPreB (productsRodata)"),
    ("VtablesAt m.dmem (gkrVtables ++ fillEqVtables)", "vtablesAtB"),
    ("PanicFree S (a.regions m ++ sc.regions T) m", "panicFreeB"),
    ("RodataSafe σ pool wp T m.dmem (tableRegions productsRodata ++ busShared ++ tlsIndexRegions [tls_index])", "rodataSafeB"),
    ("Regions σ m S rs (rs: a.regions m, IN_TASK's byte, the tls_index, the round constants)", "regionsB"),
    ("ScratchPre T sc rs", "scratchPreB"),
    ("∀ r ∈ sc.regions T, OffStack m S r.1 r.2", "offStackB per scratch region"),
    ("SharedApart σ S pool wp T cell sc (rs ++ tableRegions productsRodata) m", "sharedApartB")] ++
  tlsGroup stop pre

/-- **C8.05, the positive-depth products** (`PositiveDepthProducts`): `prove_products_with`'s entry. -/
def c805Products : Row where
  id := "C8.05"
  thm := "DeploymentDraft.C8_05.PositiveDepthProducts"
  stops := [entryStop productsCode]
  premises :=
    placedAt "Placed Bus.GkrProveProductsWith.code k" productsCode (symOf productsCode) "entry" ++ [
    model "rt S T pool wp cell sc" "the model's runtime, stack and pool: chosen"] ++
    needsAll "" [
      ("0 < a.D", "leavesAtB (a.D, the first tree's depth)"),
      ("(a.P 0).toList.Perm (a.P 1).toList (the push and the pull fingerprints are a permutation)", "leavesOfB on the two trees")] ++
    productsPre "entry" "ProductsPre rt S σ T pool wp cell sc a m"

/-- **C8.06, the sides loop** (`DecompositionLoop`): `prove_balance`'s entry `m₀`, and the loop's head (4805, the first arrival: side 0). -/
def c806Loop : Row where
  id := "C8.06"
  thm := "DeploymentDraft.C8_06.DecompositionLoop"
  stops := [entryStop leafCode, afterD "head" leafCode 4805 "entry"]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "rt S T pool wp sc σ a (m₀ is the entry's state)" "the model's: chosen; a read at the entry",
    contract "At2 k m₀ fsz (Out σ S pool wp T sc a m₀) (Hp σ m₀) (cD 0) (PDec rt S σ m₀ a 0) g st (st at the head, side 0: the cut's registers, frame words and regions, the invariant PDec)"]

/-- **C8.06:mle, the call of the evaluator at 5273** (`DecompositionMleCall`): the first arrival (side 0, job 0). -/
def c806Mle : Row where
  id := "C8.06:mle"
  thm := "DeploymentDraft.C8_06.DecompositionMleCall"
  stops := [entryStop leafCode, afterD "call" leafCode 5273 "entry"]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "s < 3, j: the side and the job of the arrival (the first arrival: s = 0, j = 0)" "the model: chosen; the later arrivals are nth > 1",
    model "rt S Sm T pool wp cell sc σ a" "the model's: chosen",
    contract "At2 k m₀ fsz (Out σ S pool wp T sc a m₀) (Hp σ m₀) (cJc s) (PJc rt S σ m₀ a s j) g st (st at the call: the cut's registers, frame words, regions, the invariant PJc)"]

/-- **C8.07, the suffix** (`BytecodeShareReturn`): the entry `m₀` and the loop's head at the fourth arrival (side 3). -/
def c807Share : Row where
  id := "C8.07"
  thm := "DeploymentDraft.C8_07.BytecodeShareReturn"
  stops := [entryStop leafCode, afterDn "head3" leafCode 4805 "entry" 4]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "rt S T pool wp sc σ a" "the model's: chosen",
    contract "At2 k m₀ fsz (Out σ S pool wp T sc a m₀) (Hp σ m₀) (cD 3) (PDec rt S σ m₀ a 3) g st (st at the head, side 3: the loop's completion)"]

/-- **C8.07:slot, the public-slot MLE** (`PublicSlotMleCall`): the entry `m₀` (for the bytecode's stack argument) and the cut at 5456. -/
def c807Slot : Row where
  id := "C8.07:slot"
  thm := "DeploymentDraft.C8_07.PublicSlotMleCall"
  stops := [entryStop leafCode, afterD "cut" leafCode 5456 "entry"]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "rt S T pool wp cell sc a ζ" "the model's: chosen; ζ is read at the cut (rbx, length at least r15)",
    regLt "cut" "slot = rdi" "rdi" 16,
    needs "(reg m .r15).toNat ≤ ζ.length" "esAtB at rbx gives ζ; its length is the frame's",
    needs "EsAt m.dmem (reg m .rbx) ζ" "esAtB",
    needs "KsAt m.dmem (off bc (8 * slot * n)) (publicCols a.L.bytecode.toArray slot).toList (bc = stackArg m₀ 4, n = bytecode.length >>> busBits)" "ksAtB at the bytecode's slot"]

/-- **C8.08, the table inputs** (`TableInputCall`): the state at 4857. -/
def c808Inputs : Row where
  id := "C8.08"
  thm := "DeploymentDraft.C8_08.TableInputCall"
  stops := [atD "site" proveCode 4857]
  premises := provePlaced "site" ++ [
    model "rt S T pool wp cell sc a taus" "the model's: chosen; taus are the six words below"] ++
    needsAll "" [
      ("BusProofAt m.dmem p b", "busProofAtB (the returned bus proof)"),
      ("PsPre σ (proveOodLoc.ps m) t m.dmem", "proverStateAtB")] ++ [
    poolReady "site" "PoolReady σ T pool wp cell sc m.dmem",
    needs "∀ c < a.cols.length, KsAt m.dmem (a.colBufs.getD c 0) (a.cols.getD c [])" "ksAtB per column"] ++
    (List.range 6).map fun j ↦
      frameRangeAt "site" s!"WordAt m.dmem (frameAt m (2008 + 8·{j})) 8 (taus.get {j}) (taus {j} decoded from the word)" (2008 + 8 * j) 8

/-- **C8.09, the rounds** (`RoundsToClaims`): `table_sumcheck::prove`'s entry (`TablePre`). -/
def c809Rounds : Row where
  id := "C8.09"
  thm := "DeploymentDraft.C8_09.RoundsToClaims"
  stops := [entryStop tableCode]
  premises :=
    placedAt "Placed Bus.TableSumcheckProve.code k" tableCode (symOf tableCode) "entry" ++ [
    model "rt S T pool wp cell sc" "the model's runtime, stack and pool: chosen"] ++
    callHead "entry" "TablePre" 8 ++ [
    mappedAt "entry" "TablePre" "rdi" 24,
    model "a.ts.length = 6 ∧ a.bufs.length = 6" "the six TableInputs at rsi: the ghost's lists have the length of the array"] ++
    needsAll "TablePre" [
      ("∀ i < 6, TableInputAt m.dmem (rsi + tableInputBytes i) (a.bufs i) (a.ts i)", "tableInputAtB"),
      ("∀ t ∈ a.ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length", "tableInputAtB (the inputs' words)"),
      ("(reg m .rcx).toNat = a.zeta.length ∧ EsAt m.dmem (reg m .rdx) a.zeta ∧ a.n ≤ a.zeta.length", "esAtB at rdx with the length rcx; n: the table's rounds")] ++
    psPre "TablePre" "r8" ++
    needsAll "TablePre" [
      ("RodataPre S tableRodata (a.regions m) m", "rodataPreB (tableRodata)"),
      ("VtablesAt m.dmem (tableVtables ++ fillEqVtables)", "vtablesAtB"),
      ("PanicFree S (a.regions m ++ sc.regions T) m", "panicFreeB"),
      ("RodataSafe σ pool wp T m.dmem (tableRegions tableRodata ++ busShared)", "rodataSafeB"),
      ("Regions σ m S (a.regions m)", "regionsB"),
      ("ScratchPre T sc (a.regions m)", "scratchPreB")]

/-- **C8.10:column, the evaluator's operands** (`OriginalColumnMleCall`): the state at 5287 (the first arrival: table 0, column 0). -/
def c810Column : Row where
  id := "C8.10:column"
  thm := "DeploymentDraft.C8_10.OriginalColumnMleCall"
  stops := [atD "call" tableCode 5287]
  premises :=
    placedAt "Placed Bus.TableSumcheckProve.code kt" tableCode (symOf tableCode) "call" ++ [
    model "t < 6, c < tab.cols.length (the first arrival: t = 0, c = 0)" "the model: chosen; later arrivals are nth > 1"] ++
    needsAll "ClaimMleArguments" [
      ("reg m .rsi = (a.bufs t).cols[c] (the original column's pointer)", "tableInputAtB (the input's column pointers)"),
      ("KsAt m.dmem (reg m .rsi) col", "ksAtB (the column's words)"),
      ("(reg m .rdx).toNat = col.length", "ksAtB (the length)"),
      ("EsAt m.dmem (reg m .rcx) (chi.take tab.tau) ∧ (reg m .r8).toNat = point.length", "esAtB (the rounds' point)")] ++ [
    onStop "call" "ClaimMleArguments: Mapped (rsi) (8 * rdx)" ["rsi", "rdx"] fun s ↦ mappedAtB s (reg64 s "rsi") (8 * regNat s "rdx"),
    onStop "call" "ClaimMleArguments: Mapped (rcx) (24 * r8)" ["rcx", "r8"] fun s ↦ mappedAtB s (reg64 s "rcx") (24 * regNat s "r8")]

/-- **C8.10, the return to the caller** (`TableReturnAtCaller`): the call at 5292 of `prove_execution` (`caller`) and `table_sumcheck::prove`'s entry (`m`). -/
def c810Return : Row where
  id := "C8.10"
  thm := "DeploymentDraft.C8_10.TableReturnAtCaller"
  stops := [atD "caller" proveCode 5292, { id := "entry", sym := some (symOf tableCode), directive := some 0, after := some "caller", sameThread := true }]
  premises :=
    placedAt "Placed Prove.CpuProveExecution.code k" proveCode (symOf proveCode) "caller" ++
    placedAt "Placed Bus.TableSumcheckProve.code kt" tableCode (symOf tableCode) "entry" ++ [
    model "rt S T pool wp cell sc a stack" "the model's: chosen"] ++
    callHead "entry" "TablePre" 8 ++
    needsAll "TablePre" [
      ("the rest of TablePre at the entry (see C8.09)", "tableInputAtB, esAtB, proverStateAtB, regionsB, …")] ++ [
    retIsAt "entry" "retOf m = Host.addrOf (k + 5293)" proveCode 5293,
    ⟨"rspOf m + 8 = rspOf caller", ["caller", "entry"], fun c ↦ c.at "caller" fun s ↦ c.at "entry" fun e ↦
      (verdictOf (decide (e.reg .rsp + 8#64 = s.reg .rsp)) s!"entry rsp {regNat e "rsp"}, caller rsp {regNat s "rsp"}", "")⟩,
    frameRangeAt "caller" "TableReturnAtCaller" 2192 224,
    needs "KsAt m.dmem (proveOodLoc.stack caller) stack" "ksAtB (the OOD packet's compressed stack at the caller)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
