module

public import ProverAsm.Runtime.Holed
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Field.Inv
public import ProverX64V3Clmul.Hints.Closure
public import ProverX64V3Clmul.Hints.Dlog.Spec
public import ProverX64V3Clmul.Hints.Extend.OfContracts
public import ProverX64V3Clmul.Hints.Find.Spec
public import ProverX64V3Clmul.Hints.IndexNew
public import ProverX64V3Clmul.Hints.Init
public import ProverX64V3Clmul.Hints.LogMiss.Spec
public import ProverX64V3Clmul.Hints.New
public import ProverX64V3Clmul.Hints.Placed
import ProverAsm.Heavy

/-!
# The g-power table's functions from the allocator's contracts and the placed code

`HeapCalls rt S0`: the contracts of the C library and of `Once::call` that the functions take. They hold at
`rt.holed H` if they do at `rt` (`HeapCalls.holed`), and `RuntimeContracts` gives them (`HeapCalls.of_contracts`).
From them and `HintsPlaced`, each function at every budget `S` that is large enough:

| Function | `S` |
|---|---|
| `Index::insert` | `S0` |
| `GPow::extend` (and `extend_stop`, its assertion) | `S0 + 128` |
| `GPow::new` | `S0 + 240` |
| `bounded_dlog` | `S0 + 3088` |
| `GPow::find` | `S0 + 3136` |
| `GPow::log_miss` | `S0 + 3216` |

Each `S` is the contract's own argument, the stack below the function's frame; the least `S0` that `insert`'s frame
asks for is `32`.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **What the executor's functions take of the C library and std**, with `S0` bytes of stack each. -/
structure HeapCalls [Host] (rt : Runtime) (S0 : Nat) : Prop where
  malloc : MallocSpec rt S0
  calloc : CallocSpec rt S0
  realloc : ReallocSpec rt S0
  free : FreeSpec rt S0
  memcpy : MemcpySpec S0
  once : ∀ S, OnceCallSpec rt S

end

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

theorem HeapCalls.holed (h : HeapCalls rt S0) {H : BitVec 64 → Prop} (hI : ∀ p, H p → InHole p) :
    HeapCalls (rt.holed H) S0 :=
  ⟨h.malloc.holed hI, h.calloc.holed hI, h.realloc.holed hI, h.free.holed hI, h.memcpy,
    fun S ↦ (h.once S).holed⟩

theorem HeapCalls.of_contracts {Sw off : Nat} {tb cell : BitVec 64} (h : RuntimeContracts rt S0 Sw tb cell off) :
    HeapCalls rt S0 := by
  obtain ⟨⟨hcpy, -, -, -, hmal, hcal, hre, -, hfree, -⟩, -, honce⟩ := h
  exact ⟨hmal, hcal, hre, hfree, hcpy, honce⟩

section
variable (hp : HintsPlaced) (hc : HeapCalls rt S0)
include hp hc

/-- **`Index::insert`**. -/
theorem insert_of_calls (hS : S0 ≤ S) : InsertSpec rt S :=
  let ⟨_, h⟩ := hp.insert
  Insert.insert_spec h (hc.malloc.up hS) (hc.calloc.up hS) (hc.free.up hS)

/-- **`Index::insert`** in a table of fewer than `2 ^ 58` slots, which stops only on an allocation failure. -/
theorem insert_alloc_of_calls (hS : S0 ≤ S) : InsertAllocSpec rt S :=
  let ⟨_, h⟩ := hp.insert
  Insert.insert_alloc_spec h (hc.malloc.up hS) (hc.calloc.up hS) (hc.free.up hS)

variable (hdk : DfKept) (h32 : 32 ≤ S0)
include hdk h32

/-- **`GPow::extend`**. -/
theorem extend_of_calls (hS : S0 + 128 ≤ S) : ExtendSpec rt S := by
  obtain ⟨Si, rfl⟩ : ∃ Si, S = Si + insertFrame := ⟨S - 80, by show S = S - 80 + 80; omega⟩
  have hS' : S0 + 128 ≤ Si + 80 := hS
  obtain ⟨_, h⟩ := hp.extend
  obtain ⟨_, hg⟩ := hp.growOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  exact extend_spec h hdk (show 80 ≤ Si by omega) (insert_of_calls hp hc (by omega))
    (ProverAsm.Runtime.X64.FinishGrowPcsSmall.growOne_spec hg hf hc.malloc hc.realloc hS)

/-- **`GPow::new`**. -/
theorem gpowNew_of_calls (hS : S0 + 240 ≤ S) : GPowNewSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + extendFrame := ⟨S - 112, by show S = S - 112 + 112; omega⟩
  have hS' : S0 + 240 ≤ T + 112 := hS
  have hx : S0 ≤ T + extendFrame := by show S0 ≤ T + 112; omega
  obtain ⟨_, h⟩ := hp.gpowNew
  obtain ⟨_, hi⟩ := hp.indexNew
  exact gpow_new_spec h hdk (by omega) (hc.malloc.up hx)
    (IndexNewProof.index_new_spec hi hdk (hc.malloc.up (by omega)) (hc.calloc.up (by omega)))
    (insert_alloc_of_calls hp hc (by omega)) (extend_of_calls hp hc hdk h32 (by omega)) (hc.memcpy.up hx)

/-- **`GPow::new` within the first stride**, which stops only on an allocation failure. -/
theorem gpowNewAlloc_of_calls (hS : S0 + 240 ≤ S) : GPowNewAllocSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + extendFrame := ⟨S - 112, by show S = S - 112 + 112; omega⟩
  have hS' : S0 + 240 ≤ T + 112 := hS
  have hx : S0 ≤ T + extendFrame := by show S0 ≤ T + 112; omega
  obtain ⟨_, h⟩ := hp.gpowNew
  obtain ⟨_, hi⟩ := hp.indexNew
  exact gpow_new_alloc_spec h hdk (by omega) (hc.malloc.up hx)
    (IndexNewProof.index_new_spec hi hdk (hc.malloc.up (by omega)) (hc.calloc.up (by omega)))
    (insert_alloc_of_calls hp hc (by omega)) (hc.memcpy.up hx)

/-- **`bounded_dlog`**: `TABLE`'s closure, `Once::call`, `OnceLock::initialize`, each above the next. -/
theorem dlog_of_calls (hS : S0 + 3088 ≤ S) : DlogSpec rt S := by
  obtain ⟨U, rfl⟩ : ∃ U, S = U + 1312 + closureFrame + onceFrame + initFrame :=
    ⟨S - 2848, by show S = S - 2848 + 1312 + 1376 + 112 + 48; omega⟩
  have hU : S0 + 3088 ≤ U + 1312 + 1376 + 112 + 48 := hS
  obtain ⟨_, h⟩ := hp.dlog
  obtain ⟨_, hi⟩ := hp.tableInit
  obtain ⟨_, hcl⟩ := hp.tableClosure
  obtain ⟨_, hv⟩ := hp.inv
  obtain ⟨_, hf⟩ := hp.frobenius
  exact DlogProof.dlog_spec h hdk (Init.table_init_spec hi hdk (hc.once _)
    (closure_spec hcl hdk (gpowNew_of_calls hp hc hdk h32 (by omega)) (insert_of_calls hp hc (by omega))
      (hc.memcpy.up (by omega)) (ProverX64V3Clmul.Field.Inv.inv_spec hv hf)))

/-- **`GPow::find`**. -/
theorem find_of_calls (hS : S0 + 3136 ≤ S) : FindSpec rt S := by
  obtain ⟨Sd, rfl⟩ : ∃ Sd, S = Sd + dlogFrame := ⟨S - 48, by show S = S - 48 + 48; omega⟩
  have hS' : S0 + 3136 ≤ Sd + 48 := hS
  obtain ⟨_, h⟩ := hp.find
  exact FindProof.find_spec h hdk (dlog_of_calls hp hc hdk h32 (by omega))

/-- **`GPow::log_miss`**. -/
theorem logMiss_of_calls (hS : S0 + 3216 ≤ S) : LogMissSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + extendFrame := ⟨S - 112, by show S = S - 112 + 112; omega⟩
  have hS' : S0 + 3216 ≤ T + 112 := hS
  obtain ⟨_, h⟩ := hp.logMiss
  exact LogMissProof.log_miss_spec h hdk (by omega) (find_of_calls hp hc hdk h32 (by omega))
    (extend_of_calls hp hc hdk h32 (by omega)) (insert_of_calls hp hc (by omega))

end

/-- **`GPow::extend` with `upto` at or past `MAX_INDEX`**: its assertion stops the run. -/
theorem extend_stop {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.GPowExtend.code k) (hdk : DfKept)
    (hS : 160 ≤ S) (σ : RtState) (h : GPowHdr) (t : ProverAsm.Model.Hints.GPow) :
    SpecOrStop (Kraken.label! gpowExtendLabel) (fun m ↦ GPowPre rt (S + extendFrame) σ h t m ∧
      ProverAsm.Model.Hints.maxIndex ≤ (reg m .rsi).toNat) (fun _ _ ↦ False) := by
  obtain ⟨Si, rfl⟩ : ∃ Si, S = Si + insertFrame := ⟨S - 80, by show S = S - 80 + 80; omega⟩
  have hS' : 160 ≤ Si + 80 := hS
  intro m ⟨hpre, hmax⟩
  let c : ExtendProof.Call := ⟨rt, Si + insertFrame, Si, σ, h, t, m, AtStop⟩
  have C : ExtendProof.Ctx c := ⟨hpre, rfl, by show 80 ≤ Si; omega⟩
  rw [show gpowExtendLabel = ProverX64V3Clmul.Execute.GPowExtend.entryLabel from rfl,
    hp.label ProverX64V3Clmul.Execute.GPowExtend.entry_at, ExtendProof.entry_eq]
  exact (ExtendProof.entry_stop hp hdk C (st := ⟨m, _⟩) rfl rfl hmax).mono fun _ h ↦ .inr h

end

#guard_axioms gpowNew_of_calls
#guard_axioms gpowNewAlloc_of_calls
#guard_axioms dlog_of_calls
#guard_axioms logMiss_of_calls
#guard_axioms extend_stop

end ProverX64V3Clmul.Hints
