module

public import Bridge.ProverAsm.StatementX64.Rodata
public import ProverAsm.Contract.Prove.HoldStarted
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.Hrk.EntropyArms
public import ProverAsm.Runtime.X64.LoadedBytes
public import ProverX64V3Clmul.Shim.StartK.RandomStateCall
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverX64V3Clmul.Shim.StartK.PathMaskLoaded
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverX64V3Clmul.Shim.StartK.SpecOr
import ProverAsm.Heavy

/-!
# `start`'s contract at the one call that Prove makes, where the system may refuse random bytes

`StartSpecAlloc` asks a return, or a failed allocation, of every call of `start`. A library that can refuse random bytes does not meet it. `StartEnds` asks it at the call of this run only, with any set of stops. Here it comes from
the placed code, Prove's library and the contracts of the five functions that `hashmap_random_keys` calls (`HrkLibc`), which allow a refusal:

- `StartRefused`: the stop after a refusal. A run from Prove's entry can call `start`, come from there to `hashmap_random_keys`, and that invocation is at one of its two stops (`EntropyArm`). `fatal`, at `k + 182`: a `getrandom` of this invocation failed with an error
  for which std has no fallback. `device`, at `k + 202`: `getrandom` was not available (one of this invocation fell back, or the flag was clear at its entry), and an `open64` or a `read` of the device failed. Each failed request returned
  before the stop;
- **`startEnds_of_library`**: `start` returns, or fails to allocate, or is at such a stop, or at a state that this run does not reach;
- `startEnds_of_file`: the value of the path's constant `.LCPI1124_0`, which the cause of the second stop needs, comes from the file's read-only tables and the loader's rule. `pathMask_start` carries it to the call.

**Which run.** `Runs` says that a run of the machine can go this way: from the entry to the request, and from its return to the stop. A given execution that is at the stop may have come another way. `EntropyAt` (`Hrk/EntropyAt.lean`) speaks of one
given execution.

**Not said**: that no other request comes between the failed one and the stop. Why the flag was clear, where it was clear at the entry.

**Open**: `HrkLibc` with `Retries`: the five functions return, and only finitely many results ask for the same call again, and a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it. `ReadOnlyLoaded`, the loader's rule. That `TABLES` is not at
address `0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced ListPlacedBut)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Runs)
open ProverX64V3Clmul.Shim.StartK.RandomNew (randomState_specTo)

@[expose] public section

/-- **A stop of the random keys to which a run from Prove's entry `b` can come, through failed requests of its own call of `start`**. A given execution at this state may have come another way (`StartRefusedAt` speaks of one). Here `start` was called at `m`, and from there `hashmap_random_keys`, which is at one
of its two stops, with the failed requests of that invocation before `st` (`EntropyArm`). -/
def StartRefused [Host] (b : ProverX64V3Clmul.Shim.Ctx) (V : Seen) (e : BitVec 64) (st : MachineState) : Prop :=
  ∃ m, AtStart b m ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! startLabel⟩ ∧ EntropyArmIn ⟨m, Kraken.label! startLabel⟩ V e st

end

public section

section
variable [Host]

private theorem at_dir (h : ListPlacedBut) (a : Nat) {i : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some dir)
    (hb : dir[i]? = some (l, F)) (h1 : (a, i) ≠ (8, 10) := by decide) (h2 : (a, i) ≠ (9, 1) := by decide) : ∃ k, NativeRustcX64.Placed F k :=
  h.at_ ha hb h1 h2

/-- **The code of `RandomState::new`, of `hashmap_random_keys` and of its callees**, from the list. -/
theorem randomPlaced_of_list (h : ListPlacedBut) : RandomPlaced where
  new := at_dir h 4 (i := 32) (dir := isaFns) rfl rfl
  leaf := at_dir h 4 (i := 25) (dir := isaFns) rfl rfl
  error := at_dir h 4 (i := 3) (dir := isaFns) rfl rfl
  device := at_dir h 10 (i := 9) (dir := runtimeFns) rfl rfl
  openC := at_dir h 10 (i := 10) (dir := runtimeFns) rfl rfl
  interrupted := at_dir h 10 (i := 32) (dir := runtimeFns) rfl rfl
  once := at_dir h 4 (i := 27) (dir := isaFns) rfl rfl

end

section
variable [Host] {V : Seen} {rt : Runtime} {Q : Retries rt} {S Sh St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop} {s0 : MachineState}

/-- **`RandomStateFrom` with the two stops apart**, for a call inside the run from `s0`. -/
theorem randomStateFrom_arms {d0 : DataMem} (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) (hmask : PathMaskAt d0) : RandomStateFrom (fun st ↦ EntropyArmIn s0 V e st ∨ ¬ Runs Host.exe s0 st) rt S SM tb d0 := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  intro σ m ⟨hm, hag⟩
  exact (randomState_specTo (Pm := True) (Sh := 832 + Sh) h1 htls hplt (fun σ m hm ↦ entropy_arms_in (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL σ m ⟨⟨hm.1.1, hm.1.2.1.df, hm.1.2.2⟩, hm.2 trivial⟩) hSt (by omega) σ m
    ⟨hm, fun _ ↦ hmask.of_agree hag⟩).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {Q : Retries b.rt} {Sw So off : Nat} {e tb cell : BitVec 64} {x : Input} {R : BitVec 64 → Prop}

/-- The stop is one of the two sites where `hashmap_random_keys` gives up. -/
theorem StartRefused.site {st : MachineState} (h : StartRefused b V e st) : AtEntropyFailure st := let ⟨_, _, _, h⟩ := h; h.stop.site

/-- It gives the form for the run from Prove's entry that names neither the call of `start` nor why the device was asked. -/
theorem StartRefused.stop {st : MachineState} (h : StartRefused b V e st) : EntropyStopIn ⟨b.m0, Host.addrOf b.k⟩ V e st :=
  let ⟨_, _, h1, _, h2, h3⟩ := h; ⟨_, h1.trans h2, h3.call⟩

/-- **`start`'s contract at this run's call**, from Prove's library and the contracts of the random bytes' five functions. `hmask`: the constant's bytes at Prove's entry. -/
theorem startEnds_of_library (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hL : HrkLibc Q b.rt.budget e V)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) :
    StartEnds (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ StartRefused b V e st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) shimRepr b tb x R := by
  intro m hat hpre
  by_cases hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! startLabel⟩
  swap
  · exact .done _ (.inr (.inr (.inr hr)))
  have h1 := B.build
  have h2 : fsz = 976 := rfl
  obtain ⟨_, hps⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k := at_dir hl 9 (i := 8) (dir := proveFns) rfl rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := B.contracts.1
  have e1 : b.S - fsz + fsz = b.S := Nat.sub_add_cancel (by omega)
  have hm : PathMaskAt m.dmem := pathMask_start himg (pathMaskImage_iff.mpr hmask) hat
  have h := start_callOr_of_contracts (SM := InRegions (startWrites tb)) (S := b.S - fsz) (x := x) (R := R) hps (hps.label (j := 0) rfl) (startPlaced_of_list hl) (.of_contracts B.contracts) hT0 (by omega)
    (randomStateFrom_arms (s0 := ⟨m, Kraken.label! startLabel⟩) (randomPlaced_of_list hl) hL htls hplt (by omega) (by omega) hm) (by rwa [e1])
  rw [e1] at h
  exact (startCall_tied h).mono fun _ h ↦ h.imp_right (Or.imp_right fun h ↦ .inl ⟨m, hat, hr, h⟩)

/-- **The same from the loaded file**: `f` has the statement's read-only tables (`hT`), and its read-only bytes are in memory at Prove's entry (`hF`). No premise is on the constant. -/
theorem startEnds_of_file {f : NativeRustc.Binary.Elf64.File} (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hL : HrkLibc Q b.rt.budget e V) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) :
    StartEnds (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ StartRefused b V e st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) shimRepr b tb x R :=
  startEnds_of_library hl B hT0 hL himg (pathMask_of_loaded hT hF)

end

#guard_axioms randomPlaced_of_list
#guard_axioms randomStateFrom_arms
#guard_axioms startEnds_of_library
#guard_axioms startEnds_of_file

end ProverX64V3Clmul.Shim.StartK
