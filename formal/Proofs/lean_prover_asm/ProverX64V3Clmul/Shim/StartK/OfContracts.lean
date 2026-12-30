module

public import ProverAsm.Model.SipHash
public import ProverX64V3Clmul.Shim.StartK.CalleesDef
public import ProverX64V3Clmul.Shim.StartK.Placed
public import ProverX64V3Clmul.Shim.ProgramNew.OfContracts
import ProverX64V3Clmul.Shim.StartK.DecodeHintOf
import ProverX64V3Clmul.Shim.Callees.VecWith
import ProverX64V3Clmul.Shim.Start.Insert.Spec
import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Spec
import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Spec
import ProverX64V3Clmul.Shim.Start.Callees.HintsRehash
import ProverX64V3Clmul.Shim.Start.Callees.HoleForms
import ProverX64V3Clmul.Shim.Start.Callees.RHintVecDrop
import ProverX64V3Clmul.Shim.Start.Callees.WitnessVecDrop
import ProverAsm.Heavy

/-!
# `start`'s callees from the runtime's contracts

- `programNew_of_contracts`: `Program::new`'s contract with `TABLES`' history (`ProgramNewAllocSpec`), from the placed
  code (`StartPlaced`), `RuntimeContracts rt S0 Sw tb cell off`, `DfKept` and `TABLES` not at address `0`.
- `startCalleesCore_of_contracts`: every field of `StartCalleesCore` from the same premises.
- `startCallees_of_contracts`: every field of `StartCallees` from the same premises and `RandomStateSpec`.

The callees' stack `S` is at least `S0 + 10608`. `Program::new` sets this bound: its frame's `544` bytes, then the frames
of `driftsort_main`'s deepest path (`driftsortBcFrames`, `9920`) and `memcpy`'s `144` above `S0`. Every other callee
needs at most `S0 + 240`.

**Open**, premises of `startCallees_of_contracts` that no theorem here gives:

- `RandomStateSpec rt S SM tb`, the contract of `RandomState::new`'s keys. It rests on the contract of
  `hashmap_random_keys`.
- `StartPlaced`: `startPlaced_of_list` (`Shim/StartK/PlacedOfList.lean`) gives it from `ListPlaced`.
- `RuntimeContracts`, `DfKept`, and that `TABLES` is not at address `0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start
open ProverAsm.Runtime.X64.GrowOneCopies (fg_specAl_pin)

public section

variable [Host] {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`Program::new`'s contract**, its stops only failed allocations, from the placed code and the runtime's
contracts. -/
theorem programNew_of_contracts (hp : StartPlaced) (hdk : DfKept) (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S) :
    ProgramNew.ProgramNewAllocSpec rt S := by
  obtain ⟨k, hpn⟩ := hp.programNew
  obtain ⟨kg, hpg⟩ := hp.gPow
  obtain ⟨kc, hpc⟩ := hp.clmul
  obtain ⟨ku, hpu⟩ := hp.growOne2
  obtain ⟨kf, hpf⟩ := hp.finishGrow2
  obtain ⟨kd, hpd⟩ := hp.driftsort
  obtain ⟨km, hpm⟩ := hp.median3
  obtain ⟨ks, hps⟩ := hp.driftSort
  obtain ⟨kq, hpq⟩ := hp.quicksort
  obtain ⟨ka, hpa⟩ := hp.rustAlloc
  obtain ⟨kI, hpI⟩ := hp.onceShim
  obtain ⟨kC, hpC⟩ := hp.onceClosure
  obtain ⟨kF, hpF⟩ := hp.fromIter
  obtain ⟨kr, hpr⟩ := hp.reserveIsa
  obtain ⟨kG, hpG⟩ := hp.finishGrowIsa
  obtain ⟨kD, hpD⟩ := hp.compiledDrop
  obtain ⟨kh, hph⟩ := hp.keccakHash
  obtain ⟨kp, hpp⟩ := hp.keccakF
  have hf : ProgramNew.fsz = 544 := rfl
  have hg : ProgramNew.GPow.fsz = 16 := rfl
  have hd : ProgramNew.driftsortBcFrames = 9920 := rfl
  exact (ProgramNew.program_new_to_of_contracts (Sc := S - 544) (Sd := S - 544) (Sg := S - 560)
    hpn hpg hpc hpu hpf hpd hpm hps hpq hpa hpI hpC hpF hpr hpG hpD hph hpp hdk h (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).alloc hT0

/-- **`start`'s callees but `RandomState::new` meet their contracts**, for the hasher `sipU32`: from their code and the runtime's
contracts at `S0`. -/
theorem startCalleesCore_of_contracts (hp : StartPlaced) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S) :
    StartCalleesCore rt S ProverAsm.Model.SipHash.sipU32 := by
  have hpn := programNew_of_contracts hp hdk h hT0 hS
  obtain ⟨⟨-, -, hcpy, -, hset, -, hmal, -, hre, -, hfree, -⟩, -⟩ := h
  obtain ⟨_, hfg3⟩ := hp.finishGrow
  have hfg : ∀ size, ProverAsm.Runtime.X64.FinishGrow.FgSpecAl
      ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym rt (S0 + 80) size :=
    fun _ ↦ fg_specAl_pin hfg3 hmal hre (Nat.le_refl _)
  obtain ⟨_, hb7⟩ := hp.finishGrowB7
  obtain ⟨_, hso⟩ := hp.stringOf
  obtain ⟨_, hvo⟩ := hp.vecOp
  obtain ⟨_, hvr⟩ := hp.vecRHint
  obtain ⟨_, hvf⟩ := hp.vecF192
  obtain ⟨_, hvu⟩ := hp.vecU32
  obtain ⟨kd, hdo⟩ := hp.decodeOp
  obtain ⟨_, hu8⟩ := hp.fromUtf8
  obtain ⟨_, hrh⟩ := hp.rehash
  obtain ⟨_, hin⟩ := hp.insert
  obtain ⟨_, hdh⟩ := hp.decodeHint
  obtain ⟨_, hex⟩ := hp.extend
  obtain ⟨_, hpr⟩ := hp.pushRHint
  obtain ⟨_, hpc⟩ := hp.pushCol
  obtain ⟨_, hpe⟩ := hp.pushElem
  obtain ⟨_, hrd⟩ := hp.rhintDrop
  obtain ⟨_, hod⟩ := hp.optRHintVecDrop
  obtain ⟨_, hvd⟩ := hp.rhintVecDrop
  obtain ⟨_, hfd⟩ := hp.f192VecVecDrop
  obtain ⟨_, hwd⟩ := hp.witnessVecDrop
  obtain ⟨_, hhd⟩ := hp.hintsDrop
  exact
    { finishGrow := ProverAsm.Runtime.X64.FinishGrow.fgSpec_of_al (fg_specAl_pin hfg3 hmal hre (by omega))
      vecOp := Callees.VecWith.op_spec hvo (hfg 48) (by omega)
      vecRHint := Callees.VecWith.rhint_spec hvr (hfg 40) (by omega)
      vecF192 := Callees.VecWith.f192Vec_spec hvf (hfg 24) (by omega)
      decodeOpAt := ⟨kd, hdo, hdo.label (j := 0) rfl⟩
      fromUtf8 := FromUtf8.fromUtf8_spec hu8
      rehash := HintsRehash.hintsRehash_spec hrh hmal hset (by omega)
      insert := Insert.hintsInsert_spec hin (by show 88 ≤ S; omega)
      decodeHint := decode_hint_libc hb7 hso hfg3 hvu hdh hmal hre hfree hcpy (by omega)
      stringOf := string_of_libc hb7 hso hmal hcpy (by omega)
      extend := ExtendLimbs.extendLimbs_spec hex (by omega)
      pushRHint := PushMut.rhintPushMut_specH hpr (by omega)
      pushCol := PushMut.f192VecPushMut_specH hpc (by omega)
      pushElem := PushMut.entryPushMut_specH hpe (by omega)
      optRHintVecDrop := RHintVecDrop.optRHintVecDrop_spec hod hrd hdk hfree (by omega)
      rhintVecDrop := RHintVecDrop.rhintVecDrop_spec hvd hrd hdk hfree (by omega)
      f192VecVecDrop := F192VecVecDrop.f192VecVecDrop_specH hfd hdk hfree (by omega)
      witnessVecDrop := WitnessVecDrop.witnessVecDrop_specH hwd hdk hfree (by omega)
      hintsDropFits := by show 88 + 8 ≤ S; omega
      hintsDrop := Drop.Hints.hintsDrop_spec hhd hdk hfree (by show S0 ≤ S - (88 + 8); omega)
      programNew := hpn
      free := hfree.up (by omega) }

/-- **`start`'s callees meet their contracts**: `startCalleesCore_of_contracts`, with the contract of `RandomState::new`'s keys, a
premise. -/
theorem startCallees_of_contracts {SM : BitVec 64 → Prop} (hp : StartPlaced) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (hrk : RandomStateSpec rt S SM tb) : StartCallees rt S ProverAsm.Model.SipHash.sipU32 SM tb :=
  { startCalleesCore_of_contracts hp hdk h hT0 hS with randomState := hrk }

end

#guard_axioms programNew_of_contracts
#guard_axioms startCallees_of_contracts

end ProverX64V3Clmul.Shim.StartK
