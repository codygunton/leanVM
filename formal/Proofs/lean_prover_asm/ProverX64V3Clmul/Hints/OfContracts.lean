module

public import ProverX64V3Clmul.Execute.Holed
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Hints.DlogAll
public import ProverX64V3Clmul.Hints.DlogUp
public import ProverX64V3Clmul.Hints.Find.Spec
public import ProverX64V3Clmul.Hints.LogMiss.Spec
public import ProverX64V3Clmul.Hints.Placed
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The g-power table's functions from the allocator's contracts and the placed code

`HeapCalls rt S0 So`: the contracts that the functions take: the C library's, with `S0` bytes of stack each, and `Once::call`'s at one depth `So`, which
has room for the closure that builds `TABLE`. They hold at `rt.holed H` if they do at `rt` (`HeapCalls.holed`), and `RuntimeContracts` gives them
(`HeapCalls.of_contracts`). No function here calls `posix_memalign`, `log10`, `__cxa_thread_atexit_impl` or `drain`.
From them and `HintsPlaced`, each function at every budget `S` that is large enough:

| Function | `S` |
|---|---|
| `Index::insert` | `S0` |
| `GPow::extend` | `S0 + 128` |
| `bounded_dlog` | `So + 160` |
| `GPow::find` | `So + 208` |
| `GPow::log_miss` | `So + 288` |

Each `S` is the contract's own argument, the stack below the function's frame; `So` is at least
`S0 + 2960`.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **What the executor's functions take of the C library**, with `S0` bytes of stack each, **and of std's `Once::call`**, with `So` bytes for its closure. -/
structure HeapCalls [Host] (rt : Runtime) (S0 So : Nat) : Prop where
  budget : rt.budget = S0
  malloc : MallocSpec rt S0
  calloc : CallocSpec rt S0
  realloc : ReallocSpec rt S0
  free : FreeSpec rt S0
  memcpy : MemcpySpec rt S0
  memmove : MemmoveSpec rt S0
  memset : MemsetSpec rt S0
  room : S0 + 2960 ≤ So
  once : OnceCallSpec rt So

end

public section

variable [Host] {rt : Runtime} {S0 So S : Nat}

theorem HeapCalls.holed (h : HeapCalls rt S0 So) {H : BitVec 64 → Prop} (hI : ∀ p, H p → InHole p) :
    HeapCalls (rt.holed H) S0 So :=
  ⟨h.budget, h.malloc.holed hI, h.calloc.holed hI, h.realloc.holed hI, h.free.holed hI, h.memcpy.holed,
    h.memmove.holed, h.memset.holed, h.room, h.once.holed⟩

theorem HeapCalls.of_contracts {Sw off : Nat} {tb cell : BitVec 64} (h : RuntimeContracts rt S0 Sw tb cell off)
    (hb : rt.budget = S0) :
    HeapCalls rt S0 (S0 + 2960) := by
  obtain ⟨⟨-, -, hcpy, hmv, hms, -, hmal, hcal, hre, -, hfree, -⟩, -, honce⟩ := h
  exact ⟨hb, hmal, hcal, hre, hfree, hcpy, hmv, hms, Nat.le_refl _, honce _⟩

/-- The program's own run is one that the functions' proofs take, and it writes every live block. -/
theorem HeapCalls.ok (h : HeapCalls rt S0 So) : (seqCfg rt).OkW := .seq <| by
  have hb := h.budget
  exact seq_ok (fun S hS ↦ h.malloc.up (by omega)) (fun S hS ↦ h.calloc.up (by omega))
    (fun S hS ↦ h.realloc.up (by omega)) (fun S hS ↦ h.free.up (by omega))
    (fun S hS ↦ h.memcpy.up (by omega)) (fun S hS ↦ h.memmove.up (by omega))
    fun S hS ↦ h.memset.up (by omega)

section
variable (hp : HintsPlaced) (hc : HeapCalls rt S0 So)
include hp hc

/-- **`Index::insert`** in a table of fewer than `2 ^ 58` slots, which stops only on an allocation failure. -/
theorem insert_alloc_of_calls (hS : S0 ≤ S) : InsertAllocSpec rt S :=
  let ⟨_, h⟩ := hp.insert
  Insert.insert_alloc_spec hc.ok h (hc.budget.le.trans hS)

/-- **`GPow::extend`** below `MAX_INDEX`, which stops only on an allocation failure. -/
theorem extend_alloc_of_calls (hS : S0 + 128 ≤ S) (h160 : 160 ≤ S) : ExtendAbort rt S := by
  obtain ⟨Si, rfl⟩ : ∃ Si, S = Si + insertFrame := ⟨S - 80, by show S = S - 80 + 80; omega⟩
  have hS' : S0 + 128 ≤ Si + 80 := hS
  have h160' : 160 ≤ Si + 80 := h160
  obtain ⟨_, h⟩ := hp.extend
  obtain ⟨_, hg⟩ := hp.growOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  exact extend_alloc_spec hc.ok h (hc.budget.le.trans (by omega)) (show 80 ≤ Si by omega)
    (insert_alloc_of_calls hp hc (by omega)) fun σ v m hm ↦
      GrowProof.grow_one_spec hc.ok hg hf hc.budget.le hS σ v m ⟨hm, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩ fun _ _ ↦ trivial

/-- **`bounded_dlog`**: `TABLE`'s closure, `Once::call`, `OnceLock::initialize`, each above the next. -/
theorem dlog_of_calls (hS : So + 160 ≤ S) : DlogSpec rt S := by
  have hb := hc.budget
  have hr := hc.room
  obtain ⟨U, rfl⟩ : ∃ U, So = U + closureFrame := ⟨So - 1376, by show So = So - 1376 + 1376; omega⟩
  have hr' : S0 + 2960 ≤ U + 1376 := hr
  have h := dlog_spec_all hp.toDlogPlaced hc.ok.toOk (by omega) hc.once
  exact h.up (by show U + 1376 + 112 + 48 ≤ S; have : U + 1376 + 160 ≤ S := hS; omega)

/-- **`GPow::find`**. -/
theorem find_of_calls (hS : So + 208 ≤ S) : FindSpec rt S := by
  obtain ⟨Sd, rfl⟩ : ∃ Sd, S = Sd + dlogFrame := ⟨S - 48, by show S = S - 48 + 48; omega⟩
  have hS' : So + 208 ≤ Sd + 48 := hS
  obtain ⟨_, h⟩ := hp.find
  exact FindProof.find_spec h hc.ok.toOk (dlog_of_calls hp hc (by omega))

/-- **`GPow::log_miss`**. -/
theorem logMiss_of_calls (hS : So + 288 ≤ S) : LogMissSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + extendFrame := ⟨S - 112, by show S = S - 112 + 112; omega⟩
  have hS' : So + 288 ≤ T + 112 := hS
  have hr := hc.room
  obtain ⟨_, h⟩ := hp.logMiss
  exact LogMissProof.log_miss_spec h (by omega) (find_of_calls hp hc (by omega))
    (extend_alloc_of_calls hp hc (by omega) (by omega)) (insert_alloc_of_calls hp hc (by omega))

end

end

#guard_axioms extend_alloc_of_calls
#guard_axioms dlog_of_calls
#guard_axioms logMiss_of_calls

end ProverX64V3Clmul.Hints
