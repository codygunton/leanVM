module

public import ProverX64V3Clmul.Shim.StartK.StartEndsOf
public import ProverX64V3Clmul.Shim.StartK.OrCont
public import ProverAsm.Runtime.X64.Hrk.EntropyAt
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverX64V3Clmul.Shim.StartK.PathMaskLoaded
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverX64V3Clmul.Shim.StartK.SpecOr
import ProverAsm.Heavy

/-!
# `start` in one given execution, where the system may refuse random bytes

`StartRefused` names a refusal by runs of the machine between states. Here one modeled execution `t` is given (`Trace`), and the refusal is said by places in it:

- **`StartRefusedAt b V e t k`**: at the place `a` the execution `t` is at the entry of `start`, at `h ≥ a` it is at the entry of `hashmap_random_keys`, and at `k` it is at one of the two stops of that invocation, with the failed requests at places between
  `h` and `k` (`EntropyAt`): for each of them the entry at `i`, the failed return at `j`, `a ≤ h ≤ i < j < k`;
- `StartRefusedAt.places`: these places with one failed request. `StartRefusedAt.none`: an execution that comes to the same stop without a failed request is not in `StartRefusedAt`;
- `randomState_later`: `RandomState::new` in one given execution, with what follows its return;
- **`start_later`**: the call of `start`, with what follows its return. If from each return the execution comes to a place with `G`, so it does from each time at which it is at the call, where `G` has the failed allocations and the places of
  `StartRefusedAt`;
- `start_later_of_file`: the same with the path's constant from the loaded file.

**Not said**: that no other request stands between the failed one and the stop; that `start` has not returned between `a` and `h`; that no other invocation of `hashmap_random_keys` is entered between `h` and `k`. The definition has the places and the
addresses of the code only.

**Open**: `HrkLibc` with `Retries` (a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it); `TablesIn`; `ReadOnlyLoaded`; that `TABLES` is not at address `0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Trace Later later_of_eventually)
open ProverX64V3Clmul.Shim.StartK.RandomNew (randomState_cont)

@[expose] public section

/-- **At the place `k` the execution `t` is at a stop of the random keys, after an entry of `start` and failed requests**: `start`'s entry at `a`, the entry of `hashmap_random_keys` at `h`, and between `h` and `k` the failed requests. -/
def StartRefusedAt [Host] (b : ProverX64V3Clmul.Shim.Ctx) (V : Seen) (e : BitVec 64) (t : Nat → MachineState) (k : Nat) : Prop :=
  ∃ a h m mh, a ≤ h ∧ h ≤ k ∧ t a = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ EntropyAt t h V e mh k

end

public section

/-- **The places of a refusal**: `start`'s entry at `a`, the entry of `hashmap_random_keys` at `h`, the entry of the request at `i`, its failed return at `j`, the stop at `k`, with `a ≤ h ≤ i < j < k`. -/
theorem StartRefusedAt.places [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {e : BitVec 64} {t : Nat → MachineState} {k : Nat} (h : StartRefusedAt b V e t k) :
    ∃ (l : Label) (m mh c r : MachineData) (a h i j : Nat), a ≤ h ∧ h ≤ i ∧ i < j ∧ j < k ∧ AtStart b m ∧ t a = ⟨m, Kraken.label! startLabel⟩ ∧ t h = ⟨mh, Kraken.label! hashmapRandomKeysLabel⟩ ∧
      t i = ⟨c, Kraken.label! l⟩ ∧ t j = ⟨r, retOf c⟩ ∧ FailedAt V e (t k) l c r := by
  obtain ⟨a, h, m, mh, h1, -, h2, h3, h4⟩ := h
  obtain ⟨l, c, r, i, j, g1, g2, g3, g4, g5, -, g6⟩ := h4.request
  exact ⟨l, m, mh, c, r, a, h, i, j, h1, g1, g2, g3, h3, h2, by cases h4 <;> assumption, g4, g5, g6⟩

/-- **Not for an execution that comes to the same stop with no failed request before it.** -/
theorem StartRefusedAt.none [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {e : BitVec 64} {t : Nat → MachineState} {k : Nat}
    (h : ∀ i j l c r, i < j → j < k → t i = ⟨c, Kraken.label! l⟩ → t j = ⟨r, retOf c⟩ → ¬ FailedAt V e (t k) l c r) : ¬ StartRefusedAt b V e t k := fun x ↦
  let ⟨l, _, _, c, r, _, _, i, j, _, _, h1, h2, _, _, _, h3, h4, h5⟩ := x.places; h i j l c r h1 h2 h3 h4 h5

section
variable [Host] {V : Seen} {rt : Runtime} {Q : Retries rt} {S Sh St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop} {t : Nat → MachineState} {p : Nat} {G : Nat → Prop}

/-- **`RandomState::new` in one given execution, with what follows its return.** -/
theorem randomState_later {d0 : DataMem} (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) (hmask : PathMaskAt d0) (ht : Trace t) (hG : ∀ i k m, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) :
    RandomStateCont (Later t p G) rt S SM tb d0 := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  intro σ m hm hag kR
  exact randomState_cont (Pm := True) (Sh := 832 + Sh) h1 htls hplt
    (fun σ m hm k ↦ .done _ (hashmap_random_keys_later (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL ht hm.1 (hm.2 trivial) k fun i k h1 h2 ↦ hG i k m h1 h2))
    hSt (by omega) hm (fun _ ↦ hmask.of_agree hag) fun r h1 h2 h3 ↦ kR r h1 h2 h3.1

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {Q : Retries b.rt} {Sw So off : Nat} {e tb cell : BitVec 64} {x : Input} {R : BitVec 64 → Prop} {t : Nat → MachineState} {p : Nat} {G : Nat → Prop}

private theorem at_dir (h : ListPlaced) (a : Nat) {i : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some dir)
    (hb : dir[i]? = some (l, F)) : ∃ k, NativeRustcX64.Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The call of `start` in one given execution, with what follows its return.** -/
theorem start_later (hl : ListPlaced) (B : ProveLibrary b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hL : HrkLibc Q b.rt.budget e V)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) (ht : Trace t)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) (hG : ∀ k, StartRefusedAt b V e t k → G k) {m : MachineData} (hat : AtStart b m)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ := by
  intro a ha hs
  have h1 := B.build
  have h2 : fsz = 976 := rfl
  obtain ⟨_, hps⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k := at_dir hl 9 (i := 8) (dir := proveFns) rfl rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := B.contracts.1
  have e1 : b.S - fsz + fsz = b.S := Nat.sub_add_cancel (by omega)
  have hm : PathMaskAt m.dmem := pathMask_start himg (pathMaskImage_iff.mpr hmask) hat
  -- An end of the call gives `Later` from here.
  have hend : ∀ st, ((st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m st.data) ∨
      ProverX64V3Clmul.Runtime.AllocAbort st ∨ Later t a G st) → Later t a G st := fun st h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact fun i hi hs ↦ later_of_eventually ht (K st h1 h2 h3) i (Nat.le_trans ha hi) hs
    · exact fun i hi hs ↦ ⟨i, Nat.le_refl _, hA i (Nat.le_trans ha hi) (hs ▸ h)⟩
    · exact h
  have h := start_callOr_cont_of_contracts (E := Later t a G) (SM := InRegions (startWrites tb)) (S := b.S - fsz) (x := x) (R := R) hps (hps.label (j := 0) rfl) (startPlaced_of_list hl) B.df B.contracts hT0 (by omega)
    (fun σ m1 h1 h2 kR ↦ (randomState_later (p := a) (G := G) (randomPlaced_of_list hl) hL htls hplt (by omega) (by omega) hm ht
      (fun i k mh h1 h2 h3 ↦ hG k ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩) σ m1 h1 h2 fun r h3 h4 h5 ↦ (kR r h3 h4 h5).mono fun st h ↦ hend st (by rwa [e1] at h)).mono fun _ h ↦ .inr (.inr h)) (by rwa [e1])
  rw [e1] at h
  exact later_of_eventually ht (h.mono hend) a (Nat.le_refl _) hs

/-- **The same from the loaded file.** -/
theorem start_later_of_file {f : NativeRustc.Binary.Elf64.File} (hl : ListPlaced) (B : ProveLibrary b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hL : HrkLibc Q b.rt.budget e V) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (ht : Trace t)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) (hG : ∀ k, StartRefusedAt b V e t k → G k) {m : MachineData} (hat : AtStart b m)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ :=
  start_later hl B hT0 hL himg (pathMask_of_loaded hT hF) ht hA hG hat hpre K

end

#guard_axioms StartRefusedAt.places
#guard_axioms StartRefusedAt.none
#guard_axioms randomState_later
#guard_axioms start_later
#guard_axioms start_later_of_file

end ProverX64V3Clmul.Shim.StartK
