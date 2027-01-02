module

public import ProverX64V3Clmul.Shim.StartK.StartEndsOf
public import ProverX64V3Clmul.Shim.StartK.OrCont
public import ProverX64V3Clmul.Shim.StartK.Placed
public import ProverAsm.Runtime.X64.Hrk.EntropyAt
import all ProverAsm.Runtime.X64.Hrk.EntropyAt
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
- **`StartEndlessAt b e t k`**: at `k` the execution `t` enters `hashmap_random_keys`, after its entry of `start`, and after each place there is one more request from this code, on the stack frame of this entry, with a result that asks for the same call again;
- **`start_of_leaf`**: the call of `start`, with what follows its return, from the leaf on this execution. If from each return the execution comes to a place with `G`, so it does from each time at which it is at the call, where `G` has the failed allocations and the places of
  `StartRefusedAt`;
- `start_later_of_file`: the same with the path's constant from the loaded file and `HrkLibc`. **`start_ends_of_file`**: with `HrkCalls` in its place, which says nothing of how often a result may ask again; `G` then has `StartEndlessAt` too. **`start_on_of_file`**: with `HrkCallsOn`, by which a request may also have no return; `G` then has `StartBlockedAt` too.

**Not said**: that no other request stands between the failed one and the stop; that `start` has not returned between `a` and `h`; that no other invocation of `hashmap_random_keys` is entered between `h` and `k`. The definition has the places and the
addresses of the code only.

**Open**: `HrkCalls`: each single call of the five functions returns. For `start_later_of_file`: `HrkLibc` with `Retries` (a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it); `TablesIn`; `ReadOnlyLoaded`; that `TABLES` is not at address `0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced ListPlacedBut)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Trace Later later_of_eventually)
open ProverX64V3Clmul.Shim.StartK.RandomNew (randomState_cont)

@[expose] public section

/-- **At the place `k` the execution `t` is at a stop of the random keys, after an entry of `start` and failed requests**: `start`'s entry at `a`, the entry of `hashmap_random_keys` at `h`, and between `h` and `k` the failed requests. -/
def StartRefusedAt [Host] (b : ProverX64V3Clmul.Shim.Ctx) (V : Seen) (e : BitVec 64) (t : Nat → MachineState) (k : Nat) : Prop :=
  ∃ a h m mh, a ≤ h ∧ h ≤ k ∧ t a = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ EntropyAt t h V e mh k

/-- **At the place `k` the execution `t` enters `hashmap_random_keys`, after its entry of `start`, and the requests from this code, on the stack frame of this entry, are asked again for ever** (`EntropyEndless`). -/
def StartEndlessAt [Host] (b : ProverX64V3Clmul.Shim.Ctx) (e : BitVec 64) (t : Nat → MachineState) (k : Nat) : Prop :=
  ∃ a m mh, a ≤ k ∧ t a = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ EntropyEndless t k e mh

/-- **At the place `k` the execution `t` makes a request for random bytes that has no return**: `start`'s entry at `a`, the entry of `hashmap_random_keys` at `h`, and at `k` the request from this code, on the stack frame of that entry (`EntropyBlocked`). -/
def StartBlockedAt [Host] (b : ProverX64V3Clmul.Shim.Ctx) (t : Nat → MachineState) (k : Nat) : Prop :=
  ∃ a h m mh, a ≤ h ∧ h ≤ k ∧ t a = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ EntropyBlocked t h mh k

/-- **Each time `t` is at the call `st`, it comes later to a state with `P`**: `CallThen` for a call that returns. -/
def CallBack (t : Nat → MachineState) (st : MachineState) (P : MachineState → Prop) : Prop := ∀ i, t i = st → ∃ j, i < j ∧ P (t j)

/-- **`hashmap_random_keys` on the execution `t` from the place `p` on, with what follows its return**. -/
def LeafLater [Host] (t : Nat → MachineState) (p : Nat) (G : Nat → Prop) (rt : Runtime) (Sh : Nat) : Prop :=
  ∀ σ m, LeafPre rt (832 + Sh) σ m → PathMaskAt m.dmem →
    (∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt (832 + Sh) σ m r.data → Eventually (step1 Host.exe) (Later t p G) r) → Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩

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

/-- The leaf with contracts that say nothing of how often a result may ask again. -/
theorem leafLater_ends (hr : RandomPlaced) (hL : HrkCalls rt Sh e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hG : ∀ i k m, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) (hE : ∀ i m, p ≤ i → EntropyEndless t i e m → G i) : LeafLater t p G rt Sh := by
  obtain ⟨-, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  exact fun σ m hm hpm K ↦ hashmap_random_keys_ends (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL ht hbase hm hpm K (fun i k ↦ hG i k m) fun i ↦ hE i m

/-- The leaf with contracts that say of a request only what holds if it returns. -/
theorem leafLater_on (hr : RandomPlaced) (hL : HrkCallsOn t rt Sh e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hG : ∀ i k m, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) (hE : ∀ i m, p ≤ i → EntropyEndless t i e m → G i)
    (hB : ∀ i k m, p ≤ i → EntropyBlocked t i m k → G k) : LeafLater t p G rt Sh := by
  obtain ⟨-, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  exact fun σ m hm hpm K ↦ hashmap_random_keys_on (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL ht hbase hm hpm K (fun i k ↦ hG i k m) (fun i ↦ hE i m) fun i k ↦ hB i k m

/-- The leaf where each request on `t` returns. -/
theorem leafLater_back (hr : RandomPlaced) (hL : HrkCallsWith rt (CallBack t) (fun _ _ _ _ ↦ True) Sh e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hG : ∀ i k m, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) (hE : ∀ i m, p ≤ i → EntropyEndless t i e m → G i) : LeafLater t p G rt Sh := by
  obtain ⟨-, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  exact fun σ m hm hpm K ↦ leaf_ends (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL ht hbase hm K (fun i k h1 h2 h _ ↦ hG i k m h1 h2 (h hpm)) (Kq := fun _ _ ↦ True) (fun i hi h ↦ hE i m hi h.endless) fun j _ _ _ h1 _ _ _ _ hc ↦ ⟨trivial, .inl ((hc j h1).imp fun _ h ↦ ⟨Nat.le_of_lt h.1, h.2⟩)⟩

/-- The leaf where the library's state bounds the results that ask again. -/
theorem leafLater_of_retries (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hG : ∀ i k m, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) : LeafLater t p G rt Sh := by
  obtain ⟨-, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  exact fun σ m hm hpm K ↦ hashmap_random_keys_later (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL ht hbase hm hpm K fun i k ↦ hG i k m

/-- **`RandomState::new` in one given execution, with what follows its return.** -/
theorem randomState_later {d0 : DataMem} (hr : RandomPlaced) (hleaf : LeafLater t p G rt Sh) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) (hmask : PathMaskAt d0) : RandomStateCont (Later t p G) rt S SM tb d0 := by
  obtain ⟨⟨_, h1⟩, -⟩ := hr
  intro σ m hm hag kR
  exact randomState_cont (Pm := True) (Sh := 832 + Sh) h1 htls hplt (fun σ m hm k ↦ .done _ (hleaf σ m ⟨hm.1.1, hm.1.2.1.df, hm.1.2.2⟩ (hm.2 trivial) k)) hSt (by omega) hm (fun _ ↦ hmask.of_agree hag) fun r h1 h2 h3 ↦ kR r h1 h2 h3.1

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {Q : Retries b.rt} {Sw So off : Nat} {e tb cell : BitVec 64} {x : Input} {R : BitVec 64 → Prop} {t : Nat → MachineState} {p : Nat} {G : Nat → Prop}

private theorem at_dir (h : ListPlacedBut) (a : Nat) {i : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some dir)
    (hb : dir[i]? = some (l, F)) (h1 : (a, i) ≠ (8, 10) := by decide) (h2 : (a, i) ≠ (9, 1) := by decide) : ∃ k, NativeRustcX64.Placed F k :=
  h.at_ ha hb h1 h2

/-- **The call of `start` in one given execution, with what follows its return**, from the leaf in this form. Of the placed code only `start`, its callees and those of the random keys are asked. -/
theorem start_of_leaf_placed (hs0 : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hsp : StartPlaced) (hr : RandomPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) {m : MachineData} (hat : AtStart b m)
    (hleaf : ∀ a, p ≤ a → t a = ⟨m, Kraken.label! startLabel⟩ → LeafLater t a G b.rt b.rt.budget)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ := by
  intro a ha hs
  have h1 := B.build
  have h2 : fsz = 976 := rfl
  obtain ⟨_, hps⟩ := hs0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := B.contracts.1
  have e1 : b.S - fsz + fsz = b.S := Nat.sub_add_cancel (by omega)
  have hm : PathMaskAt m.dmem := pathMask_start himg (pathMaskImage_iff.mpr hmask) hat
  -- An end of the call gives `Later` from here.
  have hend : ∀ st, ((st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m st.data) ∨
      ProverX64V3Clmul.Runtime.AllocAbort st ∨ Later t a G st) → Later t a G st := fun st h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact fun i hi hs ↦ later_of_eventually ht hbase (K st h1 h2 h3) i (Nat.le_trans ha hi) hs
    · exact fun i hi hs ↦ ⟨i, Nat.le_refl _, hA i (Nat.le_trans ha hi) (hs ▸ h)⟩
    · exact h
  have h := start_callOr_cont_of_contracts (E := Later t a G) (SM := InRegions (startWrites tb)) (S := b.S - fsz) (x := x) (R := R) hps (hps.label (j := 0) rfl) hsp (.of_contracts B.contracts) hT0 (by omega)
    (fun σ m1 h1 h2 kR ↦ (randomState_later (p := a) (G := G) hr (hleaf a ha hs) htls hplt (by omega) (by omega) hm
      σ m1 h1 h2 fun r h3 h4 h5 ↦ (kR r h3 h4 h5).mono fun st h ↦ hend st (by rwa [e1] at h)).mono fun _ h ↦ .inr (.inr h)) (by rwa [e1])
  rw [e1] at h
  exact later_of_eventually ht hbase (h.mono hend) a (Nat.le_refl _) hs

/-- **The call of `start` in one given execution, with what follows its return**, from the leaf in this form, where the ingested functions are in the program. -/
theorem start_of_leaf (hl : ListPlacedBut) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) {m : MachineData} (hat : AtStart b m)
    (hleaf : ∀ a, p ≤ a → t a = ⟨m, Kraken.label! startLabel⟩ → LeafLater t a G b.rt b.rt.budget)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ :=
  start_of_leaf_placed (at_dir hl 9 (i := 8) (dir := proveFns) rfl rfl) (startPlaced_of_list hl) (randomPlaced_of_list hl) B hT0 himg hmask ht hbase hA hat hleaf hpre K

/-- **The call of `start` from the loaded file**, where the library's state bounds the results that ask again (`Retries`). -/
theorem start_later_of_file {f : NativeRustc.Binary.Elf64.File} (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hL : HrkLibc Q b.rt.budget e V) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) (hG : ∀ k, StartRefusedAt b V e t k → G k) {m : MachineData} (hat : AtStart b m)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ :=
  start_of_leaf hl B hT0 himg (pathMask_of_loaded hT hF) ht hbase hA hat (fun a _ hs ↦ leafLater_of_retries (randomPlaced_of_list hl) hL ht hbase fun i k mh h1 h2 h3 ↦ hG k ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩) hpre K

/-- **The call of `start` from the loaded file, with contracts that say nothing of how often a request may be asked again.** `G` then has `StartEndlessAt` too. -/
theorem start_ends_of_file {f : NativeRustc.Binary.Elf64.File} (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hL : HrkCalls b.rt b.rt.budget e V) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) (hG : ∀ k, StartRefusedAt b V e t k → G k) (hE : ∀ k, StartEndlessAt b e t k → G k) {m : MachineData} (hat : AtStart b m)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ :=
  start_of_leaf hl B hT0 himg (pathMask_of_loaded hT hF) ht hbase hA hat (fun a _ hs ↦ leafLater_ends (randomPlaced_of_list hl) hL ht hbase (fun i k mh h1 h2 h3 ↦ hG k ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩) fun i mh h1 h2 ↦ hE i ⟨a, m, mh, h1, hs, hat, h2⟩) hpre K

/-- **The call of `start` from the loaded file, with contracts that say of a request only what holds if it returns.** `G` then has `StartBlockedAt` too. -/
theorem start_on_of_file {f : NativeRustc.Binary.Elf64.File} (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hL : HrkCallsOn t b.rt b.rt.budget e V) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp)
    (hA : ∀ k, p ≤ k → ProverX64V3Clmul.Runtime.AllocAbort (t k) → G k) (hG : ∀ k, StartRefusedAt b V e t k → G k) (hE : ∀ k, StartEndlessAt b e t k → G k) (hB : ∀ k, StartBlockedAt b t k → G k) {m : MachineData} (hat : AtStart b m)
    (hpre : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK shimRepr b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) (Later t p G) r) :
    Later t p G ⟨m, Kraken.label! startLabel⟩ :=
  start_of_leaf hl B hT0 himg (pathMask_of_loaded hT hF) ht hbase hA hat (fun a _ hs ↦ leafLater_on (randomPlaced_of_list hl) hL ht hbase (fun i k mh h1 h2 h3 ↦ hG k ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩) (fun i mh h1 h2 ↦ hE i ⟨a, m, mh, h1, hs, hat, h2⟩) fun i k mh h1 h2 ↦ hB k ⟨a, i, m, mh, h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h, hs, hat, h2⟩) hpre K

end

#guard_axioms StartRefusedAt.places
#guard_axioms StartRefusedAt.none
#guard_axioms randomState_later
#guard_axioms start_of_leaf_placed
#guard_axioms start_of_leaf
#guard_axioms leafLater_back
#guard_axioms start_later_of_file
#guard_axioms start_ends_of_file
#guard_axioms start_on_of_file

end ProverX64V3Clmul.Shim.StartK
