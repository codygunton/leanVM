module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.BuildState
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
# C7, C8 and C10 on a record: the pieces that the rows share

- the codes of the functions of the rows, and the stops at their directives: `atD`/`afterD` (W2Kit), `afterDn` (the `n`-th arrival), `atBlock` (a block of
  `recursive_prover_with_prepared_basis`), `callIdx` (the `n`-th direct call of a callee in a function);
- `Row.gid`: the recorder's ids for the stops of a row (`SYM@K`, `:N`, `=`, `<AFTER`), and the premises' stops renamed;
- `keyed p key`: a premise of `RowKit`/`W2Kit` with the key of a statement's premise as its name;
- `holeP`: the hole unmapped.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64

@[expose] public section

/-- The premise `p` under the key `key` of the statement's premise that it checks. -/
def keyed (p : Premise) (key : String) : Premise := { p with name := key }

/-- The `n` bytes above RSP from `off` are mapped. -/
def frameRangeAt (stop pre : String) (off n : Nat) : Premise :=
  onStop stop s!"{pre}: Mapped m.dmem (frameAt m {off}) {n}" ["rsp"] fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 off) n

/-- `rsp + a + n ≤ 2^64`. -/
def rspTopAt (stop : String) (a : Nat) : Premise :=
  onStop stop s!"(rspOf m).toNat + {a} ≤ 2 ^ 64" ["rsp"] fun s ↦ decide (regNat s "rsp" + a ≤ 2 ^ 64)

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

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
