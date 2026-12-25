module

public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Execute.FormatOf
public import ProverX64V3Clmul.Execute.Links.OfContracts
public import ProverX64V3Clmul.Execute.PlaceValue.Spec
public import ProverX64V3Clmul.Execute.WalkMem.OfContracts
public import ProverX64V3Clmul.Execute.WalkMem.OfContractsMem
public import ProverX64V3Clmul.Execute.WalkMem.Placed
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.Hints.OfContracts
import all ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Extend
import ProverAsm.Heavy

/-!
# `walk::<Mem>` from the runtime's contracts and the placed code

`walkMemCallees_of_calls`: every field of `WalkMemCallees` at the budget `S`, with `S0 + 3312 ≤ S`, from the
C library's contracts at `S0` (`HeapCalls`), `WalkMemPlaced` and the two callees with no proof yet (`WalkMemOpen`):
the links' `reserve_rehash`, which `Mem::link` calls, and `isa::keccak_input`. **`walkMem_of_contracts`**:
`WalkMemSpec`, where `OpenHandlers`, the failing pops of the witness hints, stays too. The largest budget is
`heap_base::<Mem>`'s: `GPow::log_miss`'s `S0 + 3216` and `96` for the two frames.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (HeapCalls)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)

@[expose] public section

/-- **`walk::<Mem>`'s callees with no proof yet**, as contracts at its budget `S`; `reserve_rehash` is below
`Mem::link`'s 64 bytes. The segments' walk takes both too. -/
structure WalkMemOpen [Host] (rt : Runtime) (S : Nat) : Prop where
  linksRehash : Links.LinksRehashKept rt (S - 64)
  keccakInput : SegWalk.KeccakInputSpec rt S

end

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`ExecError::new`**, `format_inner` and its callees included. -/
theorem execErrorNew_of_calls (hp : WalkMemPlaced) (hc : HeapCalls rt S0) (h32 : 32 ≤ S0) (hS : S0 + 544 ≤ S) :
    ExecErrorNewSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + 144 := ⟨S - 144, by omega⟩
  obtain ⟨_, h⟩ := hp.errNew
  exact ErrNew.execErrorNew_spec h (hc.malloc.up (by omega)) (hc.memcpy.up (by omega))
    (siteFormatSpec_of_inner (ProverAsm.Runtime.X64.Fmt.formatInner_spec hp.fmt hc.malloc hc.realloc hc.memcpy
      (Nat.le_refl _) (by omega)) (by omega))

/-- **Every callee of `walk::<Mem>` meets its contract**, given the two with no proof yet. -/
theorem walkMemCallees_of_calls (hp : WalkMemPlaced) (hc : HeapCalls rt S0) (hdk : DfKept) (h32 : 32 ≤ S0)
    (hS : S0 + 3312 ≤ S) (hO : WalkMemOpen rt S) : WalkMemCallees rt S := by
  have herr : ∀ n, n ≤ 432 → ExecErrorNewSpec rt (S - n) := fun n hn ↦
    execErrorNew_of_calls hp hc h32 (by omega)
  obtain ⟨_, hml⟩ := hp.memLink
  obtain ⟨_, hcf⟩ := hp.conflict
  obtain ⟨_, hsp⟩ := hp.spread
  obtain ⟨_, hhb⟩ := hp.heapBase
  obtain ⟨_, hkf⟩ := hp.keccakFault
  obtain ⟨_, hsn⟩ := hp.shuntNext
  obtain ⟨_, hpv⟩ := hp.placeValue
  obtain ⟨_, hpo⟩ := hp.pop
  obtain ⟨_, hrs⟩ := hp.rowSetDrop
  obtain ⟨_, hgr⟩ := hp.memGrow
  obtain ⟨_, hcg⟩ := hp.cellGrowOne
  obtain ⟨_, hdg⟩ := hp.drowVecGrowOne
  obtain ⟨_, hlg⟩ := hp.lanesGrowOne
  obtain ⟨_, hug⟩ := hp.u32GrowOne
  obtain ⟨_, hur⟩ := hp.u32Reserve
  obtain ⟨_, hfg⟩ := hp.finishGrow
  obtain ⟨_, hin⟩ := hp.hints.insert
  obtain ⟨_, hex⟩ := hp.hints.extend
  obtain ⟨_, hiv⟩ := hp.hints.inv
  obtain ⟨_, hfr⟩ := hp.hints.frobenius
  obtain ⟨g1, g2, g3⟩ := growFields_of_contracts hdg hlg hur hfg hc.malloc hc.realloc (S := S) (by omega)
  have grow : ∀ n, n ≤ 352 → MemGrowSpec rt (S - n) := fun n hn ↦
    memGrow_of_contracts hgr hcg hfg hc.malloc hc.calloc hc.realloc (by omega)
  have hPV : SegWalk.PlaceValueSpec rt S := by
    obtain ⟨T, rfl⟩ : ∃ T, S = T + PlaceValue.fsz := ⟨S - 192, by show S = S - 192 + 192; omega⟩
    have hT : S0 + 3312 ≤ T + 192 := hS
    exact PlaceValue.placeValue_spec hpv (hc.malloc.up (by omega)) (hc.memcpy.up (by omega))
      (hc.free.up (by omega))
  have hLink : MemLinkSpec rt S := by
    have h := Links.memLink_of_contracts hml hgr hcg hug hfg hc.malloc hc.calloc hc.realloc hO.linksRehash (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  exact
    { execErrorNew := herr 0 (by omega)
      memGrow := grow 0 (by omega)
      memLink := hLink
      memNote := memNote_of_contracts hin hc.malloc hc.calloc hc.free (by omega) (by omega)
      readsGrowOne := readsGrowOne_of_contracts hug hfg hc.malloc hc.realloc (by omega)
      drowVecGrowOne := g1
      malloc := hc.malloc.up (by omega)
      free := hc.free.up (by omega)
      rowSetDrop := ProverX64V3Clmul.DropGlue.RowSet.rowSetDrop_spec hrs hdk hc.free (by omega)
      conflict := ⟨_, S - 80, hcf, by omega, herr 80 (by omega)⟩
      spread := spreadField_of_contracts hsp hug hfg hc.malloc hc.realloc hc.free (by omega)
        (grow 352 (by omega)) (herr 432 (by omega))
      extend := ⟨S - 112, by show S - 112 + 112 = S; omega,
        Hints.extend_of_calls hp.hints hc hdk h32 (by omega),
        fun σ h t ↦ Hints.extend_stop (S := S - 112) hex hdk (by omega) σ h t⟩
      logMiss := ⟨S - 48, by show S - 48 + 48 = S; omega, Hints.logMiss_of_calls hp.hints hc hdk h32 (by omega)⟩
      dlog := ⟨S - 48, by show S - 48 + 48 = S; omega, Hints.dlog_of_calls hp.hints hc hdk h32 (by omega)⟩
      heapBase := ⟨_, S - 96, hhb, by unfold HeapBase.budget HeapBase.hbFrame; show S - 96 + 48 + 48 = S; omega,
        Hints.logMiss_of_calls hp.hints hc hdk h32 (by omega)⟩
      inv := Field.Inv.inv_spec hiv hfr
      invStack := Nat.le_trans (by decide : Field.Inv.invStack ≤ 3312) (by omega)
      pop := Pop.pop_spec hpo
      popStack := Nat.le_trans (by decide : Pop.popFrame ≤ 3312) (by omega)
      keccakInput := hO.keccakInput
      placeValue := hPV
      keccakFault := ⟨_, S - 80, hkf, by omega, herr 80 (by omega)⟩
      shuntNext := ⟨_, S - 224, hsn, by omega, herr 224 (by omega)⟩
      lanesGrowOne := g2
      u32Reserve := g3 }

/-- **`walk::<Mem>` meets its contract** from the runtime's contracts and the placed code. What is not proved yet
stays, at the runtimes that also own some bytes `H` of the hole: `WalkMemOpen` and `OpenHandlers`. -/
theorem walkMem_of_contracts {K : MemWalkKit} {Sw off : Nat} {tb cell : BitVec 64} (hp : WalkMemPlaced)
    (hc : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (h32 : 32 ≤ S0) (hS : S0 + 3312 ≤ S)
    (hO : ∀ H, (∀ p, H p → InHole p) → WalkMemOpen (rt.holed H) S)
    (hU : ∀ H, (∀ p, H p → InHole p) → OpenHandlers K (rt.holed H) S) : WalkMemSpec K rt S :=
  let ⟨_, h⟩ := hp.walk
  walk_mem_spec' h (fun H hH ↦
    walkMemCallees_of_calls hp ((HeapCalls.of_contracts hc).holed hH) hdk h32 hS (hO H hH)) hU

end

#guard_axioms execErrorNew_of_calls
#guard_axioms walkMemCallees_of_calls
#guard_axioms walkMem_of_contracts

end ProverX64V3Clmul.Execute.WalkMem
