module

public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverX64V3Clmul.Execute.KeccakInput.Spec
public import ProverX64V3Clmul.Execute.PlaceValue.Spec
public import ProverX64V3Clmul.Execute.PopFail.Spec
public import ProverX64V3Clmul.Execute.WalkMem.MemOfCalls
public import ProverX64V3Clmul.Execute.WalkMem.OfContracts
public import ProverX64V3Clmul.Execute.WalkMem.OfContractsMem
public import ProverX64V3Clmul.Execute.WalkMem.Placed
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.Hints.OfContracts
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import all ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Extend
import ProverAsm.Heavy

/-!
# `walk::<Mem>` from the runtime's contracts and the placed code

`walkMemCallees_of_calls`: every field of `WalkMemCallees` at the budget `S`, with `So + 384 ≤ S`, from the
C library's contracts at `S0` and `Once::call`'s at `So` (`HeapCalls`), `WalkMemPlaced` and `isa::place_value`'s contract.
**`walkMem_of_calls`**: `WalkMemSpecIn` from the least premises: seven functions of the C library, and `Once::call` at one depth, for the first call of
`bounded_dlog`. The walk does not call `posix_memalign`, `log10`, `__cxa_thread_atexit_impl` or `drain`. `walkMem_of_contracts`: from `RuntimeContracts`.
The largest budget is `heap_base::<Mem>`'s: `GPow::log_miss`'s `So + 288` and `96` for the two frames.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (HeapCalls)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

public section

variable [Host] {rt : Runtime} {S0 So S : Nat}

/-- **Every callee of `walk::<Mem>` meets its contract**, given `isa::place_value`'s. -/
theorem walkMemCallees_of_calls (hp : WalkMemPlaced) (hc : HeapCalls rt S0 So) (hdk : DfKept)
    (hSo : So + 384 ≤ S) (hPv : SegWalk.PlaceValueSpec rt S) : WalkMemCallees rt S := by
  have hS : S0 + 3344 ≤ S := by have := hc.room; omega
  have hl : LibSpecs rt S0 := ⟨hc.malloc, hc.calloc, hc.realloc, hc.free, hc.memcpy, hc.memmove, hc.memset⟩
  obtain ⟨_, hhb⟩ := hp.heapBase
  obtain ⟨_, hkf⟩ := hp.keccakFault
  obtain ⟨_, hsn⟩ := hp.shuntNext
  obtain ⟨_, hpo⟩ := hp.pop
  obtain ⟨_, hrs⟩ := hp.rowSetDrop
  obtain ⟨_, hdg⟩ := hp.drowVecGrowOne
  obtain ⟨_, hlg⟩ := hp.lanesGrowOne
  obtain ⟨_, hug⟩ := hp.u32GrowOne
  obtain ⟨_, hur⟩ := hp.u32Reserve
  obtain ⟨_, hfg⟩ := hp.finishGrow
  obtain ⟨_, hin⟩ := hp.hints.insert
  obtain ⟨_, hiv⟩ := hp.hints.inv
  obtain ⟨_, hfr⟩ := hp.hints.frobenius
  obtain ⟨_, hki⟩ := hp.keccakInput
  have err : ∀ n ≤ 432, ExecErrorNewAllocSpec rt (S - n) := fun n hn ↦
    execErrorNew_of_lib hp.mem hl (by omega)
  obtain ⟨g1, g2, g3⟩ := growFields_of_contracts hdg hlg hur hfg hc.malloc hc.realloc (S := S) (by omega)
  exact
    { execErrorNew := err 0 (by omega)
      memGrow := memGrow_of_lib hp.mem hl (by omega)
      memLink := memLink_of_lib hp.mem hl (by omega)
      memNote := memNote_of_contracts hin hc.ok hc.budget.le (by omega) (by omega)
      readsGrowOne := readsGrowOne_of_contracts hug hfg hc.malloc hc.realloc (by omega)
      drowVecGrowOne := g1
      malloc := hc.malloc.up (by omega)
      free := hc.free.up (by omega)
      rowSetDrop := ProverX64V3Clmul.DropGlue.RowSet.rowSetDrop_spec hrs hdk hc.free (by omega)
      memConflict := (memConflict_of_lib hp.mem hl (by omega)).wide
      memSpread := (memSpread_of_lib hp.mem hl (by omega)).spread
      extend := ⟨S - 112, by show S - 112 + 112 = S; omega,
        Hints.extend_alloc_of_calls hp.hints hc (by omega) (by omega)⟩
      logMiss := ⟨S - 48, by show S - 48 + 48 = S; omega, Hints.logMiss_of_calls hp.hints hc hdk (by omega)⟩
      dlog := ⟨S - 48, by show S - 48 + 48 = S; omega, Hints.dlog_of_calls hp.hints hc (by omega)⟩
      heapBase := ⟨_, S - 96, hhb, by unfold HeapBase.budget HeapBase.hbFrame; show S - 96 + 48 + 48 = S; omega,
        Hints.logMiss_of_calls hp.hints hc hdk (by omega)⟩
      inv := Field.Inv.inv_spec hiv hfr
      invStack := Nat.le_trans (by decide : Field.Inv.invStack ≤ 3344) (by omega)
      pop := Pop.pop_spec hpo
      popFail := by
        have h := PopFail.popFailHole_spec hpo hc.ok.toOk (ProverAsm.Runtime.X64.Fmt.formatInner_spec (S := S - 304) hp.format hc.malloc
          hc.realloc hc.memcpy (by omega) (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at h
      popStack := Nat.le_trans (by decide : Pop.popFrame ≤ 3344) (by omega)
      keccakInput := KeccakInput.keccakInput_spec hki (by omega)
      placeValue := hPv
      keccakFault := ⟨_, S - 80, hkf, by omega, err 80 (by omega)⟩
      shuntNext := ⟨_, S - 224, hsn, by omega, err 224 (by omega)⟩
      lanesGrowOne := g2
      u32Reserve := g3 }

/-- **`walk::<Mem>` meets its contract** from the contracts of the functions that it calls (`L`, and `once` for the closure that builds `bounded_dlog`'s
table), the placed code, the direction flag kept by every step (`DfKept`) and the alignment of the pool `.LCPI195_0`, which `isa::place_value` reads with
`vmovdqa`. -/
theorem walkMem_of_calls {K : MemWalkKit} (hp : WalkMemPlaced) (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k)
    (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (L : LibSpecs rt S0) (once : OnceCallSpec rt So) (hdk : DfKept) (hSo : S0 + 2960 ≤ So) (hS : So + 384 ≤ S) :
    WalkMemSpecIn K rt S := by
  -- `WalkMemSpecIn` does not read the budget: the proof is at the runtime whose budget is `S0`.
  have hc : HeapCalls (rt.withBudget S0) S0 So := ⟨rfl, L.malloc, L.calloc, L.realloc, L.free, L.memcpy, L.memmove, L.memset, hSo, once⟩
  obtain ⟨_, h⟩ := hp.walk
  obtain ⟨_, hv⟩ := hpv
  have hw : WalkMemSpecIn K (rt.withBudget S0) S := walk_mem_spec' h fun H hH ↦
    walkMemCallees_of_calls hp (hc.holed hH) hdk hS (by
      have hle : ((rt.withBudget S0).holed H).budget ≤ S - 192 := show S0 ≤ S - 192 by omega
      have := PlaceValue.placeValue_of_align hal hv (hc.holed hH).ok.toOk hle
      rwa [show S - 192 + PlaceValue.fsz = S from Nat.sub_add_cancel (by omega)] at this)
  exact fun σ plan prog x es stop bl tb hin m hm ↦ hw σ plan prog x es stop bl tb hin m { hm with }

/-- **From the runtime's contracts.** -/
theorem walkMem_of_contracts {K : MemWalkKit} {Sw off : Nat} {tb cell : BitVec 64} (hp : WalkMemPlaced)
    (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (hc : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hS : S0 + 3344 ≤ S) : WalkMemSpecIn K rt S := by
  have h := HeapCalls.of_contracts hc.withBudget rfl
  exact walkMem_of_calls hp hpv hal ⟨h.malloc, h.calloc, h.realloc, h.free, h.memcpy, h.memmove, h.memset⟩ h.once hdk (Nat.le_refl _) (by omega)

end

#guard_axioms walkMemCallees_of_calls
#guard_axioms walkMem_of_calls
#guard_axioms walkMem_of_contracts

end ProverX64V3Clmul.Execute.WalkMem
