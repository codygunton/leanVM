module

public import ProverX64V3Clmul.Shim.Start.EntryAll
public import ProverX64V3Clmul.Shim.Start.Insert.Spec
public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Spec
public import ProverX64V3Clmul.Shim.Start.Callees.F192VecVecDrop
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Spec
public import ProverX64V3Clmul.Shim.Start.Callees.HintsRehash
public import ProverX64V3Clmul.Shim.Start.Callees.PushMutCopies
public import ProverX64V3Clmul.Shim.Start.Callees.RHintVecDrop
public import ProverX64V3Clmul.Shim.Start.Callees.StringOf
public import ProverX64V3Clmul.Shim.Start.Callees.WitnessVecDrop
public import ProverX64V3Clmul.Shim.DecodeHint.Spec
public import ProverX64V3Clmul.Shim.Drop.Hints.Spec
public import ProverX64V3Clmul.Shim.ProgramNew.OfContracts
import ProverAsm.Heavy

/-!
# `start` from the runtime's contracts

- `StartPlaced`: the code of `start`'s callees placed on the host;
- `startCallees_of_contracts`: every field of `StartCallees` from `StartPlaced`,
  `RuntimeContracts rt S0 Sw tb cell off` and `DfKept`, but `RandomState::new`'s keys
  (`RandomStateSpec`), which rest on `hashmap_random_keys`' contract;
- `start_spec_of_contracts`: `start`'s contract (`StartSpecK`) from these.

The callees' budget `S` is `Program::new`'s: its frame's 544 bytes, then `driftsort_main`'s path
(`S0 + 9920`, and `driftsortBcFrames`).
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.X64.GrowOneCopies (fg_specAl_pin)
open ProverAsm.Model.End.Repr (shimRepr)

@[expose] public section

/-- **The code of `start`'s callees**, placed on the host (`AllPlaced`'s instances). -/
structure StartPlaced [Host] : Prop where
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k
  finishGrowB7 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k
  vecOp : ∃ k, Placed ProverX64V3Clmul.Prove.IsaOp.code k
  vecRHint : ∃ k, Placed ProverX64V3Clmul.Prove.IsaRHint.code k
  vecF192 : ∃ k, Placed ProverX64V3Clmul.Prove.VecVec.code k
  vecU32 : ∃ k, Placed ProverX64V3Clmul.Prove.VecWithU32.code k
  decodeOp : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k
  fromUtf8 : ∃ k, Placed ProverX64V3Clmul.Isa.ConvertsFromUtf8.code k
  rehash : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintClosure0.code k
  insert : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintInsert.code k
  decodeHint : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code k
  stringOf : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code k
  extend : ∃ k, Placed ProverX64V3Clmul.Prove.DecodeClosure7Map.code k
  pushRHint : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintPushMut.code k
  pushCol : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut.code k
  pushElem : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code k
  rhintDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code k
  optRHintVecDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintOption.code k
  rhintVecDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintVec.code k
  f192VecVecDrop : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec.code k
  witnessVecDrop : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k
  hintsDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code k
  programNew : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramNew.code k
  gPow : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramGPow.code k
  clmul : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldClmul.code k
  growOne2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code k
  finishGrow2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k
  driftsort : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKVec2.code k
  median3 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure02.code k
  driftSort : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure03.code k
  quicksort : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure04.code k
  rustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k
  onceShim : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure0.code k
  onceClosure : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure05.code k
  fromIter : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKFromIter.code k
  reserveIsa : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k
  finishGrowIsa : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code k
  compiledDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code k
  keccakHash : ∃ k, Placed ProverX64V3Clmul.Isa.HashKeccakHash.code k
  keccakF : ∃ k, Placed ProverX64V3Clmul.Verifier.HashKeccakF.code k

variable [Host] {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`Program::new`'s contract** from the placed code and the runtime's contracts. -/
theorem programNew_of_contracts (hp : StartPlaced) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10464 ≤ S) (hSs : 10608 ≤ S) :
    ProgramNew.ProgramNewSpec rt S := by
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
  have hd : ProgramNew.driftsortBcFrames = 10064 := rfl
  exact ProgramNew.program_new_spec_of_contracts (Sc := S - 544) (Sd := S - 544) (Sg := S - 560)
    hpn hpg hpc hpu hpf hpd hpm hps hpq hpa hpI hpC hpF hpr hpG hpD hph hpp hdk h hT0 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **`start`'s callees meet their contracts**: from their code and the runtime's contracts at `S0`,
but `RandomState::new`'s keys, a hypothesis. -/
theorem startCallees_of_contracts {SM : BitVec 64 → Prop} (hp : StartPlaced) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10464 ≤ S) (hSs : 10608 ≤ S)
    (hrk : RandomStateSpec rt S SM tb) :
    StartCallees rt S ProverAsm.Model.SipHash.sipU32 SM tb := by
  have hpn := programNew_of_contracts hp hdk h hT0 hS hSs
  obtain ⟨hc, -⟩ := h
  obtain ⟨-, -, hcpy, -, hset, -, hmal, -, hre, -, hfree, -⟩ := hc
  obtain ⟨_, hfgp⟩ := hp.finishGrow
  have hfg : ∀ size, ProverAsm.Runtime.X64.FinishGrow.FgSpecAl
      ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym rt (S0 + 80) size :=
    fun _ ↦ fg_specAl_pin hfgp hmal hre (Nat.le_refl _)
  obtain ⟨_, hb7p⟩ := hp.finishGrowB7
  have hb7 := ProverAsm.Runtime.X64.FinishGrowB7.fgB7_spec hb7p hmal (Nat.le_refl (S0 + 48))
  obtain ⟨_, hsp⟩ := hp.stringOf
  have hstr : ∀ S', S0 + 128 ≤ S' → StringOfSpec rt S' := fun S' h' ↦
    StringOf.stringOf_spec hsp hb7 hcpy (by omega) (by omega)
  obtain ⟨_, hvop⟩ := hp.vecOp
  obtain ⟨_, hvrp⟩ := hp.vecRHint
  obtain ⟨_, hvfp⟩ := hp.vecF192
  obtain ⟨_, hvup⟩ := hp.vecU32
  obtain ⟨kd, hdop⟩ := hp.decodeOp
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
    { finishGrow := ProverAsm.Runtime.X64.FinishGrow.fgSpec_of_al (fg_specAl_pin hfgp hmal hre (by omega))
      vecOp := Callees.VecWith.op_spec hvop (hfg 48) (by omega)
      vecRHint := Callees.VecWith.rhint_spec hvrp (hfg 40) (by omega)
      vecF192 := Callees.VecWith.f192Vec_spec hvfp (hfg 24) (by omega)
      decodeOpAt := ⟨kd, hdop, hdop.label (j := 0) rfl⟩
      fromUtf8 := FromUtf8.fromUtf8_spec hu8
      randomState := hrk
      rehash := HintsRehash.hintsRehash_spec hrh hmal hset (by omega)
      insert := Insert.hintsInsert_spec hin (by show 88 ≤ S; omega)
      decodeHint := DecodeHint.decode_hint_spec (Sf := S0) (Ss := S0 + 128) (Sv := S0 + 128) hdh
        (by show 112 ≤ S; omega) hfree (by show S0 + 112 ≤ S; omega) (hstr _ (Nat.le_refl _))
        (by show S0 + 128 + 112 ≤ S; omega) (Callees.VecWith.u32_spec hvup (hfg 4) (by omega))
        (by show S0 + 128 + 112 ≤ S; omega)
      stringOf := hstr S (by omega)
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

/-- **`start`'s contract** from the placed code and the runtime's contracts: what stays are
`RandomState::new`'s keys, and the entry's facts on every call (`KeysEntry`, `TailEntry`). -/
theorem start_spec_of_contracts {SM : BitVec 64 → Prop} {k : Nat}
    (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k)
    (hl : Kraken.label! startLabel = Host.addrOf k) (hp : StartPlaced) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10464 ≤ S) (hSs : 10608 ≤ S)
    (hrk : RandomStateSpec rt S SM tb) : StartSpecK shimRepr rt (S + fsz) SM tb :=
  start_spec hps hl (startCallees_of_contracts hp hdk h hT0 hS hSs hrk) (by omega)

end

#guard_axioms programNew_of_contracts
#guard_axioms startCallees_of_contracts
#guard_axioms start_spec_of_contracts

end ProverX64V3Clmul.Shim.Start
