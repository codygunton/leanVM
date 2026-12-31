module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.Regions

/-!
# The kit of the open Wave 2 rows (lane A: C3, C4, C7, C8, C10)

The two patterns of `Rows/Plain.lean`, for statements that start at a directive inside a function or at a call site:

- `atD id F d`: the stop `id` at directive `d` of the function `F` (the first arrival); `afterD id F d prev`: the first arrival at
  directive `d` of `F` after the stop `prev`, on the same thread; `atLabel id label`: a local label of a function (the recorder
  looks `label` up in `image.json`'s labels).
- `callHead`: the first four conjuncts every call's precondition has: `df`, the alignment of RSP, `RtPre` (but the runtime's
  invariant) and `PoolReady`.
- `tlsGroup`, `rodataGroup`: the conjuncts that `TableFillPre`, `TablePre`, `BalancePre`, `ProductsPre`, `MleEvalParPre`, `RowsPre`
  share: the `tls_index` and `IN_TASK` words; the read-only data, vtables, panic-freedom, shared-apartness and region facts.
- `retIsAt stop pre F d`: the return address at RSP is the address of directive `k + d`, `k` the directive where `F` is placed.
- `frameMappedAt`: the frame words (offsets from RSP) that `frameWord` reads are mapped.

Every premise that needs a check that is not in `Check.lean` is `needs <check>`; the checks are listed in each file's docstring.
Each row lists its CONTRACTS (`contract ...`): premises over all states that no run decides, to be read for "true for every state of
the precondition" before the row is ready to prove.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- The stop `id` at directive `d` of `F`. -/
def atD (id : String) (F : List Directive) (d : Nat) : StopReq := { id, sym := some (symOf F), directive := some d }

/-- The first arrival at directive `d` of `F` after the stop `prev`, on its thread. -/
def afterD (id : String) (F : List Directive) (d : Nat) (prev : String) : StopReq :=
  { id, sym := some (symOf F), directive := some d, after := some prev, sameThread := true }

/-- The stop at a local label (the recorder resolves it in `image.json`'s labels). -/
def atLabel (id label : String) (prev : Option String := none) : StopReq :=
  { id, sym := some label, directive := some 0, after := prev, sameThread := prev.isSome }

/-- `PoolReady σ T pool wp cell sc m.dmem`. -/
def poolReady (_stop pre : String) : Premise :=
  needs s!"{pre}: PoolReady σ T pool wp cell sc m.dmem"
    "poolReadyB (POOL's and TOPOLOGY's words, the workers' cells and scratch lines; T, pool, wp, cell, sc read from the record's threads and image.json's dtpoff)"

/-- The head every call's precondition has: `df`, RSP modulo 16, `RtPre`, `PoolReady`. -/
def callHead (stop pre : String) (r : Nat) : List Premise :=
  [dfAt stop pre, rspModAt stop pre 16 r, rtPreAt stop pre, poolReady stop pre]

/-- The head without the pool. -/
def callHeadNoPool (stop pre : String) (r : Nat) : List Premise :=
  [dfAt stop pre, rspModAt stop pre 16 r, rtPreAt stop pre]

/-- The `tls_index` of `IN_TASK@TLSLD` mapped with its offset word `0`, and `IN_TASK` clear. -/
def tlsGroup (_stop pre : String) : List Premise := [
  needs s!"{pre}: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16" "tlsIndexB (the host's label)",
  needs s!"{pre}: WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8) 8 0" "tlsIndexB (the host's label)",
  needs s!"{pre}: WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 (IN_TASK clear)" "wordAtB at fs_base + dtpoff(IN_TASK)"]

/-- The region facts of a call's precondition on the read-only data `ro` and the regions `rs`. -/
def rodataGroup (_stop pre ro rs : String) : List Premise := [
  needs s!"{pre}: RodataPre S {ro} {rs} m" "rodataPreB (tablesAtB on each table, apart from rs, off the stack, none of the runtime's)",
  needs s!"{pre}: VtablesAt m.dmem (the site's vtables)" "vtablesAtB (each vtable slot holds its function's address)",
  needs s!"{pre}: RodataSafe σ pool wp T m.dmem {ro}" "rodataSafeB (σ and the pool from the record)",
  needs s!"{pre}: Regions σ m S {rs}" "regionsB (Regions.lean) on the decoded regions",
  needs s!"{pre}: ScratchPre T sc {rs}" "scratchPreB (the workers' lines apart from rs)",
  needs s!"{pre}: PanicFree S ({rs} ++ sc.regions T) m" "panicFreeB (the panic counter's address apart)",
  needs s!"{pre}: SharedApart σ S pool wp T cell sc {rs} m" "sharedApartB (the pool's shared reads apart from rs)"]

/-- The frame words at the offsets `os` from RSP are mapped (so `frameWord` reads data). -/
def frameMappedAt (stop pre : String) (os : List Nat) : Premise :=
  onStop stop s!"{pre}: the frame words at rsp + {os} are mapped" ["rsp"] fun s ↦
    os.all fun o ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 o) 8

/-- The return address at RSP is the address of directive `k + d`, `k` where `F` is placed. -/
def retIsAt (stop pre : String) (F : List Directive) (d : Nat) : Premise :=
  atHost stop s!"{pre}: retOf m = Host.addrOf (k + {d})"
    (fun h s ↦ letI : Host := h
      match @placeOf h F with
      | some k => wordAtB s (s.reg .rsp) 8 (Host.addrOf (k + d)).toBitVec.toNat
      | none => false)
    (fun _ s ↦ s!"rsp = {regNat s "rsp"}")

/-- A register is below a bound. -/
def regLt (stop pre r : String) (n : Nat) : Premise :=
  onStop stop s!"{pre}: {r} < {n}" [r] fun s ↦ decide (regNat s r < n)

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
