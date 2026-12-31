module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# Wave 3 (C7, C8, C10): the pieces that the rows share

- the codes of the functions of the rows, and the stops at their directives: `atD`/`afterD` (W2Kit), `afterDn` (the `n`-th arrival), `atBlock` (a block of
  `recursive_prover_with_prepared_basis`), `callIdx` (the `n`-th direct call of a callee in a function);
- `Row.gid`: the recorder's ids for the stops of a row (`SYM@K`, `:N`, `=`, `<AFTER`), and the premises' stops renamed;
- `keyed p key`: a premise of `RowKit`/`W2Kit` with the key of a statement's premise as its name;
- the helpers that the rows written by hand use (`needsAll`, `buildPre`, `tableFillPre`, `fillStops`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64

@[expose] public section

/-- The premise `p` under the key `key` of the statement's premise that it checks. -/
def keyed (p : Premise) (key : String) : Premise := { p with name := key }

/-- A list of premises that all need a check: `(the conjunct, the check)`. -/
def needsAll (pre : String) (xs : List (String × String)) : List Premise :=
  xs.map fun (t, c) ↦ needs s!"{pre}: {t}" c

/-- The `n` bytes above RSP from `off` are mapped. -/
def frameRangeAt (stop pre : String) (off n : Nat) : Premise :=
  onStop stop s!"{pre}: Mapped m.dmem (frameAt m {off}) {n}" ["rsp"] fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 off) n

/-- `rsp + a + n ≤ 2^64`. -/
def rspTopAt (stop : String) (a : Nat) : Premise :=
  onStop stop s!"(rspOf m).toNat + {a} ≤ 2 ^ 64" ["rsp"] fun s ↦ decide (regNat s "rsp" + a ≤ 2 ^ 64)

/-- `UsizeAt` at `a`: the ghost is the word that the record has there. -/
def usizeRead (key stop : String) (a : Stop → BitVec 64) : Premise :=
  atStop stop key (fun s ↦ usizeAtB s (a s) (wordVal s (a s) 8)) (fun s ↦ s!"the word at {(a s).toNat}") "the ghost := the word read there"

/-- `VecAt` at `a`: the buffer and the length are the words that the record has there. -/
def vecRead (key stop : String) (a : Stop → BitVec 64) : Premise :=
  atStop stop key (fun s ↦ vecAtB s (a s) (vecPtr s (a s)) (wordVal s ((a s) + 16#64) 8)) (fun s ↦ s!"the vector at {(a s).toNat}") "the buffer and the length := the words read there"

/-- `Mapped` of `n` bytes at `a`. -/
def mappedRead (key stop : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  atStop stop key (fun s ↦ mappedAtB s (a s) n) (fun s ↦ s!"{n} bytes at {(a s).toNat}")

/-- `ProverStateAt` at `a`: the ghosts are read off the memory (`psOf`). -/
def psRead (key stop : String) (a : Stop → BitVec 64) : Premise :=
  { name := key, stops := [stop], check := fun c ↦ c.at stop fun s ↦ (verdictOf (proverStateAtB c.rcd s (a s)) s!"the ProverState at {(a s).toNat}", "the sponge, the proof and the openings := read off the memory") }

/-- `RcAt m.dmem`. -/
def rcRead (key stop : String) : Premise :=
  atHost stop key (fun h s ↦ letI : Host := h; rcAtB s) (fun _ _ ↦ "the round constants")

/-- The recorder's ids for a row's local stop ids (`FORMAT.md`): `SYM@K`, then `:N` (an arrival other than the first), `=` (the same
thread as `AFTER`), then `<AFTER`; the premises' stops are renamed. -/
def Row.gid (r : Row) : Row :=
  let step := fun (acc : List StopReq × List (String × String)) (q : StopReq) ↦
    let base := match q.sym, q.directive with
      | some s, some d => s!"{s}@{d}"
      | some s, none => s
      | none, _ => q.id
    let after := q.after.map fun a ↦ (acc.2.lookup a).getD a
    let g := base ++ (if q.nth != 1 then s!":{q.nth}" else "") ++ (if q.after.isSome && q.sameThread then "=" else "") ++
      (match after with | some a => "<" ++ a | none => "")
    ({ q with id := g, after } :: acc.1, (q.id, g) :: acc.2)
  let (rev, ids) := r.stops.foldl step ([], [])
  { r with stops := rev.reverse, premises := r.premises.map (Premise.rename fun x ↦ (ids.lookup x).getD x) }

/-- The `n`-th arrival at directive `d` of `F` after the stop `prev`, on its thread. -/
def afterDn (id : String) (F : List Directive) (d : Nat) (prev : String) (n : Nat) : StopReq :=
  { afterD id F d prev with nth := n }

/-- The index of the label `l` in `F` (the directive that the recorder counts). -/
def labelIdx (F : List Directive) (l : String) : Nat := (F.findIdx? (· == .label l)).getD F.length

/-- The directive of the `n`-th direct call of `callee` in `code`. -/
def callIdx (code : List Directive) (callee : String) (n : Nat) : Nat :=
  ((code.zipIdx.filterMap fun
    | (.instr (.regular _ _ (.call (.rel (.sub (.label name) .after_current_instruction)))), i) =>
        if name == callee then some i else none
    | _ => none)[n]?).getD code.length

abbrev proveCode : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code
abbrev layoutOfCode : List Directive := ProverX64V3Clmul.Witness.LayoutLayoutOf.code
abbrev leafCode : List Directive := ProverX64V3Clmul.Bus.LeafProveBalance.code
abbrev leaveGroupsCode : List Directive := ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code
abbrev productsCode : List Directive := ProverX64V3Clmul.Bus.GkrProveProductsWith.code
abbrev tableCode : List Directive := ProverX64V3Clmul.Bus.TableSumcheckProve.code
abbrev pcsOpenCode : List Directive := ProverX64V3Clmul.Whir.PcsOpen.code
abbrev openCode : List Directive := ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code
abbrev recCode : List Directive := ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
abbrev ligeroCode : List Directive := ProverX64V3Clmul.Whir.LigeroWitnessOpen.code
abbrev foldLsbCode : List Directive := ProverX64V3Clmul.Whir.WhirFoldLsb.code

def grindSym : String :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind"
def ligeroOpenSym : String := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whirNtB2_13LigeroWitness4open"
def queryPowersSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers"
def pcsOpenSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3pcs4open"
def balanceSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf13prove_balance"
def tableProveSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5prove"

/-- The label of block `n` of `recursive_prover_with_prepared_basis`. -/
def recBlock (n : Nat) : String := s!".LWhirRecursiveProverWithPreparedBasis_{n}"

/-- The stop at block `n` of `recursive_prover_with_prepared_basis`. -/
def atBlock (id : String) (n : Nat) : StopReq := atD id recCode (labelIdx recCode (recBlock n))

/-- A word of the frame, as a number. -/
def frameWordAt (s : Stop) (o : Nat) : Nat := wordVal s (reg64 s "rsp" + BitVec.ofNat 64 o) 8

/-- The `fill` function of the table `t` of `[XOR, MUL, SET, DEREF, JUMP, KECCAK]`. -/
def fillSym (t : Nat) : String :=
  match ProverAsm.Statement.Build.X64.tableVtables[t]? with
  | some v => v.fill
  | none => ""

/-- `HoleUnmapped m.dmem`: no byte of `2^62 .. 2^63` is mapped (`holeB`, State.lean). -/
def holeP (stop pre : String) : Premise :=
  onStop stop s!"{pre}: HoleUnmapped m.dmem" [] holeB

/-- The premise that every row on `prove_execution` has: the code placed, and its bytes in the memory at the stop. -/
def provePlaced (stop : String) : List Premise :=
  placedAt "Placed Prove.CpuProveExecution.code k" proveCode (symOf proveCode) stop

/-- `BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m` at the stop `stop`, conjunct by conjunct (`Contract/Layout/Build.lean`). -/
def buildPre (stop pre : String) : List Premise := [
  dfAt stop pre,
  rspModAt stop pre 16 0,
  needs s!"{pre}: FragmentFrame σ pool wp cell T sc S loc.frameBytes (the frame, the taken blocks, the reads) m (the tls_index regions)" "fragmentFrameB",
  rtPreAt stop pre,
  poolReady stop pre,
  needs s!"{pre}: loc.liveIn m (the live registers and slots of the build's start)" "liveInB (proveBuildLoc.liveIn)",
  needs s!"{pre}: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16" "tlsIndexB",
  needs s!"{pre}: WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8) 8 0" "tlsIndexB",
  needs s!"{pre}: WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0" "wordAtB at fs_base + dtpoff(IN_TASK)",
  needs s!"{pre}: a.At loc m m.dmem (the execution, the program, the steps, the layout)" "buildArgsAtB (execAtB, progAtB, blocksAtB, layout words)",
  contract s!"{pre}: ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At loc m d (the arguments are read from their bytes alone)",
  needs s!"{pre}: ∀ p, a.inputs p → ¬ σ.own p, off the stack, apart from the frame's non-layout bytes, ¬ PoolLate, ¬ scratch, GotApart, off ro, ≠ IN_TASK"
    "notOwnedB, offStackRangeB, gotApartB per input byte (a.inputs: the argument's regions)",
  needs s!"{pre}: ∀ b ∈ a.taken ++ tbs, b ∈ σ.live" "liveBlocksB (stop.live)",
  needs s!"{pre}: RegionsRo σ m S rw rot" "regionsRoB",
  needs s!"{pre}: RegionsApart [(rsp, loc.frameBytes)] rs" "regionsApartB (Check.lean) on the decoded regions",
  needs s!"{pre}: ScratchPre T sc (rs ++ [(gPowTablesLabel, 56)] ++ gPowBlocks m.dmem)" "scratchPreB",
  needs s!"{pre}: TablesAt m S (ts ++ keccakFTables), RcAt m.dmem" "tablesAtB (Kinds.lean) with the host's ts; rcAtB",
  needs s!"{pre}: WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord, aligned to 16" "wordAtB at the host's gPowersConst",
  needs s!"{pre}: VtablesAt m.dmem buildJobVtables, TableVtablesAt m.dmem, VtablesAt m.dmem tableFillVtables, GPowInitVtableAt m.dmem" "vtablesAtB",
  needs s!"{pre}: GPowTablesAt σ m.dmem, OffStack m S (addrOf gPowTablesLabel) 56" "gPowTablesAtB, offStackB",
  needs s!"{pre}: RegionsApart [(gPowTablesLabel, 56)] ((rsp, frameBytes) :: rs)" "regionsApartB",
  needs s!"{pre}: PanicFree S (rd ++ sc.regions T) m" "panicFreeB",
  needs s!"{pre}: RodataSafe σ pool wp T m.dmem ro" "rodataSafeB",
  needs s!"{pre}: a.layout.placements.length = nColumnsRs, columns 91..115 unplaced" "buildArgsAtB (the layout's words)",
  needs s!"{pre}: ∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2; RegionsApart (gPowBlocks) (frame :: rs ++ gPowTables)" "offStackB, regionsApartB",
  needs s!"{pre}: GotApart (addrOf gPowTablesLabel) 56" "gotApartB at the host's label",
  needs s!"{pre}: ShiftsFit a.layout, TableVars a.layout, CarveOk a.layout" "shiftsFitB, tableVarsB, carveOkB (the layout's placements)",
  needs s!"{pre}: BytecodeWindowFits a, CountsBelowSpan a, BytecodeCountsBelow a, RowsFitTaus a" "bytecodeWindowFitsB, countsBelowSpanB, rowsFitTausB",
  needs s!"{pre}: FillRodataPlaced" "tablesAtB on the fill's tables",
  needs s!"{pre}: BlocksOffPool σ pool wp T sc.tbs m.dmem (gPowBlocks m.dmem), BlocksOffPool … tbs" "blocksOffPoolB",
  needs s!"{pre}: Mapped m.dmem pb.1 pb.2, NoWrap pb.1 pb.2, pb's bytes are inputs and off the frame (pb: the layout's placements' vector)" "mappedAtB, noWrapB at the layout's placements' buffer (vecBlock)"]

/-- The stops of the table-fill calls of the tables `ts`: the build's start, then for each `t` the call at 2112 (the arrival `t + 1`) and the
callee's entry. -/
def fillStops (ts : List Nat) : List StopReq :=
  atD "build" proveCode 118 :: ts.flatMap fun t ↦ [
    afterDn s!"site{t}" proveCode 2112 "build" (t + 1),
    { id := s!"entry{t}", sym := some (fillSym t), after := some s!"site{t}", sameThread := true }]

/-- `TableFillPre …` at the callee's entry `stop`, conjunct by conjunct. The text has it as the fragment's CONCLUSION (it is the `pre e` of the post), so each
premise is a check of the conclusion on the record. -/
def tableFillPre (stop pre : String) : List Premise :=
  callHead stop pre 8 ++ [
  needs s!"{pre}: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16, WordAt (… + 8) 8 0" "tlsIndexB",
  needs s!"{pre}: WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0" "wordAtB at fs_base + dtpoff(IN_TASK)",
  needs s!"{pre}: SelfAt m.dmem rdi kind (the receiver's kind byte)" "selfAtB (the table's receiver)",
  needs s!"{pre}: rcx = kind.nCommittedColumns, a.windows.length = nCommittedColumns, each window's length is 0 or a.height" "windowsAtB (the windows' words)",
  needs s!"{pre}: FillCtxAt m.dmem rsi kind a, WindowsAt m.dmem rdx a.windows" "fillCtxAtB, windowsAtB",
  contract s!"{pre}: ∀ d, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d … ∧ WindowsAt d … (stable)",
  needs s!"{pre}: ∀ p, a.reads p → ¬ σ.own p, off the stack, off the workspace, off the dispatch's reads, off the scratch, GotApart, ≠ IN_TASK, off g_pow's, off the g_pow blocks"
    "notOwnedB, offStackRangeB, gotApartB per read byte (a.reads: the windows' and the context's regions)",
  needs s!"{pre}: the rest of TableFillPre (read-only data, vtables, panic-freedom, regions, scratches)" "rodataPreB, vtablesAtB, panicFreeB, regionsB, scratchPreB, sharedApartB"]

/-- A table-fill row for the tables `ts`: the hypotheses of the text on the state at the call (`site`), and the conclusion's `TableFillPre` at the
callee's entry. `tdesc` is the text's constraint on `t`. -/
def fillRow (id thm tdesc : String) (ts : List Nat) : Row where
  id := id
  thm := thm
  work := [id]
  stops := fillStops ts
  premises := provePlaced "build" ++ [
    model "Sf + 8 ≤ S" "the model's stacks: chosen",
    model tdesc "t is the table of the arrival: the call at 2112 is the loop's one call, t its counter; the arrival t + 1 after the build"] ++
    buildPre "build" "BuildPre" ++
    needsAll "(the state at the call)" [
      ("Link4 a M", "link4B (the executed model's memory)"),
      ("X4 a M g st.data", "x4B (the S4 cut's ghosts)"),
      ("At2 k m₀ 8 (OutF …) (fun _ _ => False) (cPd t) (PPd (RunG …) …) g st (the loop's state at the call)", "at2B (the cut's registers, frame words, regions)")] ++
    ts.flatMap fun t ↦
      tableFillPre s!"entry{t}" s!"[conclusion] t = {t}, TableFillPre (the fill's entry)" ++ [
      retIsAt s!"entry{t}" s!"[conclusion] t = {t}" proveCode 2113]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
