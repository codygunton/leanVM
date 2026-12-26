module

public import ProverX64V3Clmul.Execute.Links.OfContracts
public import ProverX64V3Clmul.Execute.SegRun.Worker.SiteCallees
public import ProverX64V3Clmul.Execute.SegRun.Worker.SiteGrow
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ShuntNextHole
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Execute.SegWalk.Placed
public import ProverX64V3Clmul.Hints.OfContracts
import ProverAsm.Heavy

/-!
# `walk::<Segment>` from the runtime's contracts and the placed code

`segWalkCallees_of_contracts`: every field of `SegWalkCallees` at the budget `S`, with `S0 + 3296 ≤ S`, from the
runtime's contracts at `S0`, `SegWalkPlaced` and the callees with no proof yet (`SegWalkOpen`).
**`segWalk_of_contracts`**: `SegWalkSpec` at the worker's kit, with the walk's own `2792 + 8` bytes above:
`S0 + 6096 ≤ S`. The kit's laws are proved (`heapLaws`, `sharedLaws_workerKit`, `planLenLaw_workerKit`).

| Callee | Stack above `S0` |
|---|---|
| `heap_base::<Segment>` | 3296: its frame 80, `GPow::find`'s 80, then `bounded_dlog` 3136 |
| `GPow::find` | 3216 |
| `bounded_dlog` | 3136 |
| `GenericShunt::next` | 768: 224, then `ExecError::new` |
| `{closure#20}` | 624: 80, then `ExecError::new` |
| `ExecError::new` | 544: 144, then `format_inner` 400 |
| `{closure#17}` | 224: 96, then `RawVec<(u8, u32)>::grow_one` 128 |
| `Segment::link` | 192: 64, then `RawVec<u32>::grow_one` 128 |
| `place_value` | 192 |
| `Vec<Vec<Krow>>::push_mut` | 160 |
| the other growing `Vec`s | 128 |
| `drop_glue::<RowSet>` | 48 |
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (HeapCalls findFrame dlogFrame)
open ProverX64V3Clmul.Execute.SegRun (SegWalkSpec)
open ProverX64V3Clmul.Execute.SegRun.Worker.SiteCallees ProverX64V3Clmul.Execute.SegRun.Worker.SiteGrow
open ProverX64V3Clmul.Execute.SegWalk.Kit (workerKit loopKit)
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

/-- **`walk::<Segment>`'s callees with no proof yet.** `over` and the cache's insert are also `heap_base`'s, 80 bytes
lower; `over` is `link`'s, 64 lower, and `{closure#17}`'s, 96. `linksRehash`: the links' `reserve_rehash`, which
`link` calls. Owners: `over` and `linksRehash` RehashLinks; none for the cache's insert, `spread`, `keccakInput`
(`walk::<Mem>` takes it too) and `Stream::pop`'s failing path. -/
structure SegWalkOpen [Host] (rt : Runtime) (S : Nat) : Prop where
  over : ∀ T, S ≤ T + 96 → OverSpec rt T
  cacheInsert : ∀ T, S ≤ T + 80 → CacheInsertSpec rt T
  spread : SpreadSpec rt S
  linksRehash : Links.LinksRehashKept rt (S - 64)
  keccakInput : KeccakInputSpec rt S
  popFailHole : PopFailHoleOk rt S

end

public section

/-- **The worker's kit's law of the program's length**, which its shared data states (`SharedAt`): two layouts of the
plan in one memory have the program at one address. -/
theorem planLenLaw_workerKit [Kraken.Labels] (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    Jump.PlanLenLaw (workerKit reads E) loopKit := by
  intro d pl ga plan g ph hS hP
  obtain ⟨⟨ph', hs, hsz, hap⟩, -⟩ := hS
  have e : ph.program = ph'.program := BitVec.eq_of_toNat_eq (wordAt_val_eq hP.program hs.now.1.program)
  exact ⟨hsz, e ▸ hap⟩

variable [Host] {rt : Runtime} {S0 S Sw off : Nat} {tb cell : BitVec 64}

/-- **`ExecError::new`** from the calls' contracts, which hold at `rt.holed H` too. -/
theorem execErrorNew_of_calls (hp : SegWalkPlaced) (hc : HeapCalls rt S0) (hS : S0 + 544 ≤ S) (hS' : 560 ≤ S) :
    ExecErrorNewSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + 144 := ⟨S - 144, by omega⟩
  obtain ⟨_, h⟩ := hp.errNew
  exact ErrNew.execErrorNew_spec h (hc.malloc.up (by omega)) (hc.memcpy.up (by omega))
    (siteFormatSpec_of_inner (ProverAsm.Runtime.X64.Fmt.formatInner_spec hp.fmt hc.malloc hc.realloc hc.memcpy
      (S := T) (by omega) (by omega)) (Nat.le_refl _))

/-- **Every callee of `walk::<Segment>` meets its contract**, given those with no proof yet. -/
theorem segWalkCallees_of_contracts (hp : SegWalkPlaced) (hc : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept)
    (h32 : 32 ≤ S0) (hS : S0 + 3296 ≤ S) (hO : SegWalkOpen rt S) : SegWalkCallees rt S := by
  have hh := HeapCalls.of_contracts hc
  have herr : ∀ n, n ≤ 224 → ExecErrorNewSpec rt (S - n) := fun n hn ↦
    execErrorNew_of_calls hp hh (by omega) (by omega)
  obtain ⟨_, hhb⟩ := hp.heapBase
  obtain ⟨_, hkf⟩ := hp.keccakFault
  obtain ⟨_, hsn⟩ := hp.shuntNext
  obtain ⟨_, hpv⟩ := hp.placeValue
  obtain ⟨_, hlk⟩ := hp.link
  obtain ⟨_, hrk⟩ := hp.readK
  obtain ⟨_, hug⟩ := hp.u32GrowOne
  obtain ⟨_, hpo⟩ := hp.pop
  obtain ⟨_, hrs⟩ := hp.rowSetDrop
  obtain ⟨_, hev⟩ := hp.eventGrowOne
  obtain ⟨_, hpe⟩ := hp.pendGrowOne
  obtain ⟨_, hfx⟩ := hp.fixupGrowOne
  obtain ⟨_, hdg⟩ := hp.drowVecGrowOne
  obtain ⟨_, hlg⟩ := hp.lanesGrowOne
  obtain ⟨_, hur⟩ := hp.u32Reserve
  obtain ⟨_, hkp⟩ := hp.krowPushMut
  obtain ⟨_, hfg⟩ := hp.finishGrow
  obtain ⟨_, hiv⟩ := hp.hints.inv
  obtain ⟨_, hfr⟩ := hp.hints.frobenius
  obtain ⟨g1, g2, g3, g4⟩ := growFields_of_contracts hev hlg hur hkp hdg hfg hc.1 (S := S) (by omega)
  obtain ⟨e1, e2⟩ := errNew_fields_of_contracts hc.1 (S := S) (by omega)
  have hLink : LinkSpec rt S := by
    have h := Links.segmentLink_of_contracts hlk hug hfg hh.malloc hh.realloc (hO.over (S - 64) (by omega))
      hO.linksRehash (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hReadK : ReadKSpec rt S := by
    have h := ReadK.readK_of_contracts hrk hpe hfg hc.1 (hO.over (S - 96) (by omega)) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hnx : Keccak.ShuntNextHoleSpec rt S := by
    have h := Keccak.shuntNextHole_spec hsn (rt := rt) (S := S - 224) fun _ hH ↦
      execErrorNew_of_calls hp (hh.holed hH) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  exact
    { toCallees := rowCallees_of_contracts hpe hfx hdg hfg hc.1 (by omega) (hO.over S (by omega))
      inv := Field.Inv.inv_spec hiv hfr
      invStack := Nat.le_trans (by decide : Field.Inv.invStack ≤ 3296) (by omega)
      spread := hO.spread
      event := g1
      cacheInsert := hO.cacheInsert S (by omega)
      find := ⟨S - 80, by show S - 80 + 80 = S; omega, Hints.find_of_calls hp.hints hh hdk h32 (by omega)⟩
      heapBase := ⟨_, S - 160, hhb, by show S - 160 + 80 + 80 = S; omega,
        hO.over _ (by show S ≤ S - 160 + 80 + 80; omega),
        ProverAsm.Runtime.X64.OfContracts.eventGrowOne_of_contracts hev hfg hc.1
          (by show S0 + 128 ≤ S - 160 + 80; omega),
        Hints.find_of_calls hp.hints hh hdk h32 (by omega),
        hO.cacheInsert _ (by show S ≤ S - 160 + 80 + 80; omega)⟩
      dlog := ⟨S - 48, by show S - 48 + 48 = S; omega, Hints.dlog_of_calls hp.hints hh hdk h32 (by omega)⟩
      readK := hReadK
      link := hLink
      rowSetDrop := rowSetDrop_of_contracts hrs hdk hc.1 (by omega)
      free := free_of_contracts hc.1 (by omega)
      pop := Pop.pop_spec hpo
      popStack := Nat.le_trans (by decide : Pop.popFrame + 8 ≤ 3296) (by omega)
      popFail := fun σ st e len rd f h m P ↦ (hO.popFailHole σ st e len rd f h m P).mono fun _ hs ↦
        hs.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.1⟩
      popFailHole := hO.popFailHole
      errNewCode := hp.errNew
      errNewStack := by omega
      errNewMalloc := e1
      errNewMemcpy := e2
      errNewFormat := errNewFormat_of_contracts hp.fmt hc.1 (by omega) (by omega)
      keccakInput := hO.keccakInput
      keccakFault := keccakFault_of_errNew hkf (herr 80 (by omega)) (by omega)
      placeValue := placeValue_of_contracts hpv hc.1 (by omega)
      shuntNextCode := hp.shuntNext
      shuntNextStack := by omega
      shuntNextErrNew := herr 224 (by omega)
      lanesGrowOne := g2
      u32Reserve := g3
      krowPushMut := g4
      shuntNextHole := hnx }

/-- **`walk::<Segment>` meets its contract** at the worker's kit, from the runtime's contracts and the placed code,
given its callees with no proof yet. -/
theorem segWalk_of_contracts {reads : BitVec 64 → Prop}
    {E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} (hp : SegWalkPlaced)
    (hc : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (h32 : 32 ≤ S0) (hS : S0 + 6096 ≤ S)
    (hO : SegWalkOpen rt (S - (walkFrame + 8))) : SegWalkSpec (workerKit reads E) rt S :=
  let ⟨_, h⟩ := hp.walk
  walk_seg_spec h (segWalkCallees_of_contracts hp hc hdk h32 (by show S0 + 3296 ≤ S - (2792 + 8); omega) hO)
    (Kit.heapLaws reads E) (Kit.sharedLaws_workerKit reads E) (planLenLaw_workerKit reads E)

end

#guard_axioms planLenLaw_workerKit
#guard_axioms segWalkCallees_of_contracts
#guard_axioms segWalk_of_contracts

end ProverX64V3Clmul.Execute.SegWalk
