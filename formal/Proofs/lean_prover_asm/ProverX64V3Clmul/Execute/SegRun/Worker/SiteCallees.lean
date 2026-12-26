module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Handlers
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Execute.FormatSites
public import ProverX64V3Clmul.Execute.PlaceValue.Spec
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Closure20
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.Execute.SegDrop.OutDrop
public import ProverAsm.Runtime.Mono

/-!
# `SegWalkCallees`' producers from the runtime's contracts: errors, `KECCAK`'s placement, the row set's drop

NOT A CLOSED WORKER LINK. Each theorem produces one field of `SegWalkCallees rt S` (the walk's callee
bundle, `Worker.Callees.walk`) from the allocator's `Contracts rt S0 tb cell off` at `S0 ≤ S` and the
machine proof of the callee that exists. Owner: ProofC12Alloc (WorkerSite-2); consumer: whoever builds
`SegWalkCallees` at the worker's budget (the worker line's composition). Each hypothesis that stays is
named by its producer:

* `FmtPlaced` (the code of `format!`, for `SegWalkCallees.errNewFormat`): the host's placement, as below.
* `Placed ... k` of the callee's code: the host's placement (`Placed`), from the linked image.
* `DfKept`: the direction flag kept by every step (`Elf.X64.Frame`).

Fields with NO machine proof in the tree, so no producer here: `cacheInsert`, `link`, `spread`, `readK`,
`popFail`, `keccakInput`, `pop`, `over`, `inv` (`Field.Inv`). The growing `Vec`s are `SiteGrow.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker.SiteCallees

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk

public section

variable [Host] {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`SegWalkCallees.errNewFormat`** at `S - 144`: `format_inner`'s contract from its proof. -/
theorem errNewFormat_of_contracts (hf : ProverAsm.Runtime.X64.Fmt.FmtPlaced) (hc : Contracts rt S0 tb cell off)
    (hS : S0 + 544 ≤ S) (hS' : 560 ≤ S) : SiteFormatSpec rt (S - 144) :=
  siteFormat_of_contracts hf hc (by omega) (by omega)

/-- **`ExecError::new` at the budget `S`**, from the runtime's contracts at `S0` and the placed code, its own and
`format!`'s: its 144 bytes, and 400 for `format_inner`. Serves `SegWalkCallees.errNew*` (`ExecErrorNewSpec rt S`) and
`shuntNextErrNew` (`ExecErrorNewSpec rt (S' - 224)`, take `S := S' - 224`). -/
theorem execErrorNew_of_contracts {k : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k) (hf : ProverAsm.Runtime.X64.Fmt.FmtPlaced)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 544 ≤ S) (hS' : 560 ≤ S) : ExecErrorNewSpec rt S := by
  have hfmt := errNewFormat_of_contracts hf hc hS hS'
  obtain ⟨-, -, hcpy, -, -, -, hmal, -⟩ := hc
  have h := ProverX64V3Clmul.Execute.ErrNew.execErrorNew_spec hp (S' := S - 144)
    (hmal.up (by omega)) (hcpy.up (by omega)) hfmt
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- **`SegWalkCallees.errNewMalloc` and `errNewMemcpy`** at `S - 144`. -/
theorem errNew_fields_of_contracts (hc : Contracts rt S0 tb cell off) (hS : S0 + 144 ≤ S) :
    MallocSpec rt (S - 144) ∧ MemcpySpec (S - 144) := by
  obtain ⟨-, -, hcpy, -, -, -, hmal, -⟩ := hc
  exact ⟨hmal.up (by omega), hcpy.up (by omega)⟩

/-- **`{closure#20}` (`KeccakFaultSpec rt S`)** from `ExecError::new`'s at `S - 80`. -/
theorem keccakFault_of_errNew {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemClosure20.code k)
    (he : ExecErrorNewSpec rt (S - 80)) (hS : 80 ≤ S) : KeccakFaultSpec rt S := by
  have h := ProverX64V3Clmul.Execute.WalkMem.Closure20.keccakFault_spec hp he
  rwa [Nat.sub_add_cancel hS] at h

/-- **`SegWalkCallees.placeValue`** (`isa::keccak::place_value`, frame `192`) from the allocator's `malloc`,
`memcpy` and `free` at `S0 ≤ S - 192`. -/
theorem placeValue_of_contracts {k : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) (hc : Contracts rt S0 tb cell off)
    (hS : S0 + 192 ≤ S) : PlaceValueSpec rt S := by
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, -, -, hfree, -⟩ := hc
  have h := ProverX64V3Clmul.Execute.PlaceValue.placeValue_spec hp (S := S - 192)
    (hmal.up (by omega)) (hcpy.up (by omega)) (hfree.up (by omega))
  have e : S - 192 + ProverX64V3Clmul.Execute.PlaceValue.fsz = S := by
    have : ProverX64V3Clmul.Execute.PlaceValue.fsz = 192 := rfl
    omega
  rwa [e] at h

/-- **`SegWalkCallees.rowSetDrop`** (`drop_glue::<RowSet>`, the hole left alone) from the allocator's
`free` at `S0`, `S0 + 48 ≤ S`. -/
theorem rowSetDrop_of_contracts {k : Nat} (hp : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode k)
    (hdk : DfKept) (hc : Contracts rt S0 tb cell off) (hS : S0 + 48 ≤ S) :
    ProverX64V3Clmul.Execute.WalkMem.Glue.RowSetDropSpecH rt S := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩ := hc
  exact ProverX64V3Clmul.DropGlue.RowSet.rowSetDropH_spec hp hdk hfree hS

/-- **`drop_glue::<Out>`** (`OutDropSpec`, the worker's `Callees.drop` and the merge's) at the worker's kit, for
any shared reads and entries, from the allocator's `free` at `S0`, `S0 + 80 ≤ S`. -/
theorem outDrop_of_contracts {k ks kr : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code k)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    OutDropSpec (Kit.workerKit reads E) rt S := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩ := hc
  exact ProverX64V3Clmul.Execute.SegDrop.outDrop_placed hp hps hpr hdk hfree hS reads E

/-- **`SegWalkCallees.free`** at the worker's budget. -/
theorem free_of_contracts (hc : Contracts rt S0 tb cell off) (hS : S0 ≤ S) : FreeSpec rt S := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩ := hc
  exact hfree.up hS

end

end ProverX64V3Clmul.Execute.SegRun.Worker.SiteCallees
