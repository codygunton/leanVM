module

public import ProverAsm.Contract.Prove.HoldStarted
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverX64V3Clmul.Shim.StartK.OrStop
public import ProverX64V3Clmul.Shim.StartK.RandomStateDef
public import ProverAsm.Runtime.X64.Hrk.Contract
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverX64V3Clmul.Shim.StartK.PathMaskEntry
import ProverX64V3Clmul.Shim.StartK.PathMaskImage
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverX64V3Clmul.Shim.StartK.SpecOr
import ProverAsm.Heavy

/-!
# The contract of the random keys for the calls whose memory has the path's constant

`RandomStateSpec` asks a return of `RandomState::new` from every memory that its precondition allows. `KeysPre` does not fix the 16 bytes at `.LCPI1124_0` that `hashmap_random_keys` tests its path
`/dev/urandom` with, and from a memory with other bytes the pinned code panics (`RandomStateFalse.not_randomStateSpec`): no host with that code meets `RandomStateSpec`. `StartSpecAlloc`, asked of every
call of `start`, has the same gap. Here the contract asks only what the pinned code can give:

- **`RandomStateMasked`**: `RandomStateSpec` for the calls whose memory has the path's constant (`PathMaskAt`). `RandomStateSpec.masked`: the old contract gives it;
- `RandomStateMasked.from`: it gives the contract for the calls from memory that agrees with one that has the constant on what `hashmap_random_keys` only reads (`RandomStateFrom`);
- **`startEnds_of_keys`**: `start`'s contract at the one call that Prove makes (`StartEnds`), from the placed code, Prove's library and `RandomStateMasked`. The constant at that call comes from Prove's image
  in memory (`LegalCall.image`, `pathMask_of_image`), so no premise is on it.

**Open**: `RandomStateMasked`, a contract of the library: it says that the keys come, also where the system could refuse random bytes.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)

@[expose] public section

/-- **`RandomState::new`'s keys, for the calls whose memory has the path's constant**: `RandomStateSpec` with `PathMaskAt` added to its precondition. -/
def RandomStateMasked [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOr (fun _ ↦ False) (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel) (fun m ↦ KeysCallPre rt S SM tb σ m ∧ PathMaskAt m.dmem) (KeysCallPost rt S SM tb σ)

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64}

/-- **The old contract gives the new one.** -/
theorem RandomStateSpec.masked (h : RandomStateSpec rt S SM tb) : RandomStateMasked rt S SM tb :=
  fun σ m hm ↦ randomStateSpecOr_never.mpr h σ m hm.1

/-- **The calls from memory that agrees with `d0` on what `hashmap_random_keys` only reads**, where `d0` has the path's constant. -/
theorem RandomStateMasked.from (h : RandomStateMasked rt S SM tb) {d0 : DataMem} (hd : PathMaskAt d0) : RandomStateFrom (fun _ ↦ False) rt S SM tb d0 :=
  fun σ m hm ↦ h σ m ⟨hm.1, hd.of_agree hm.2⟩

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {Sw So off : Nat} {tb cell : BitVec 64} {x : Input} {R : BitVec 64 → Prop} {E : MachineState → Prop}

/-- **`start`'s contract at the call that Prove makes**, from the placed code, Prove's library and the contract of the random keys for memory with the path's constant, with any further set `E` of
stops, which it does not use, for the theorems that take one. -/
theorem startEnds_of_keys_or (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hrk : RandomStateMasked b.rt (b.S - fsz) (InRegions (startWrites tb)) tb) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) :
    StartEnds (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ E st) shimRepr b tb x R := by
  intro m hat hpre
  have h1 := B.build
  have h2 : fsz = 976 := rfl
  obtain ⟨_, hps⟩ := hl (ProverX64V3Clmul.Prove.LeanvmProverPinStart.entryLabel, ProverX64V3Clmul.Prove.LeanvmProverPinStart.code)
    (List.mem_flatten.mpr ⟨proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 8) rfl⟩)
  have e1 : b.S - fsz + fsz = b.S := Nat.sub_add_cancel (by omega)
  -- the constant at `start`'s call, from Prove's image at its entry
  have hm : PathMaskAt m.dmem := pathMask_start himg (pathMaskImage_iff.mpr (pathMask_of_image himg.file)) hat
  have h := start_callOr_of_contracts (SM := InRegions (startWrites tb)) (S := b.S - fsz) (x := x) (R := R) hps (hps.label (j := 0) rfl) (startPlaced_of_list hl) (.of_contracts B.contracts) hT0 (by omega)
    (hrk.from hm) (by rwa [e1])
  rw [e1] at h
  exact h.mono fun _ h ↦ h.imp_right (Or.imp_right False.elim)

/-- **`start`'s contract at the call that Prove makes**, from the placed code, Prove's library and the contract of the random keys for memory with the path's constant. Its stop: a failed
allocation. -/
theorem startEnds_of_keys (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hrk : RandomStateMasked b.rt (b.S - fsz) (InRegions (startWrites tb)) tb) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) :
    StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R :=
  fun m hat hpre ↦ (startEnds_of_keys_or (E := fun _ ↦ False) hl B hT0 hrk himg m hat hpre).mono fun _ h ↦ h.imp_right (·.resolve_right id)

end

#guard_axioms RandomStateSpec.masked
#guard_axioms RandomStateMasked.from
#guard_axioms startEnds_of_keys_or
#guard_axioms startEnds_of_keys

end ProverX64V3Clmul.Shim.StartK
