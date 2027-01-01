module

public import ProverX64V3Clmul.Shim.StartK.RandomStateWalk
public import ProverAsm.Runtime.X64.Hrk.Entropy
import ProverAsm.Heavy

/-!
# `RandomState::new` from the C library's contracts, for one call

- **`randomState_call`**: from one state that `RandomStateSpec` starts from, `RandomState::new` returns with `RandomStateSpec`'s postcondition and `KeysSet`, or the run is at one of the leaf's two
  stops, with a failure that the calls' relations admit (`AtEntropyCause`): `getrandom` refused and std has no fallback, or `/dev/urandom` did not open or gave no bytes.
- `randomState_call_site`: without the image's bytes of the path's constant: the same with the two sites only (`AtEntropyFailure`).
- `randomState_of_cause`, `randomState_of_site`: the two from a contract of the leaf, whatever proves it.
- `randomState_calls`, `RandomStateSpec.orStop`: both forms for each state, and that `RandomStateSpec` is the stronger one.
- `leafPost_split`: the leaf's writes of statics are `getrandom`'s three and `OS_FUNCTIONS`, 8 bytes. Where a call leaves these 8 bytes as they were, it writes no other static than the three.
  Each return leaves them as they were or with the address of std's table (`OsStep`, in `LeafPost` and `KeysSet`).

`KeysSet`: after each return, of a first call too, the thread's `KEYS` are drawn. `RandomStateSpec` itself says this only for a call that found them drawn.

A stop stays in the conclusion. Nothing here says that a run does not reach one, so this is not `RandomStateSpec`.

**Open**, premises:

- `HrkLibc R S0 e V`, the contracts of `getrandom`, the system call, `open64`, `read` and `__errno_location`: each call returns, a count is in its bound, and memory changes only in the buffer, the
  runtime's memory and the stack. No theorem gives them;
- `R : Retries rt`, with them: from each state of the runtime only finitely many results that std answers by the same call again;
- `PathMaskAt` at the call's entry, a fact of the linked image (only for the cause of a stop);
- the placed code, and `__tls_get_addr`'s contract with its linkage entry.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.StartK.RandomNew (randomState_specIn KeysSet)

@[expose] public section

/-- **The placed code of `RandomState::new`, of `hashmap_random_keys` and of its five callees.** -/
structure RandomPlaced [Host] : Prop where
  new : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.RandomRandomState.code k
  leaf : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k
  error : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code k
  device : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code k
  openC : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code k
  interrupted : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code k
  once : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k

/-- `RandomStateSpec`'s precondition. -/
def RandomPre [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m : MachineData) : Prop :=
  CallRule m ∧ RtPre rt S σ m ∧ KeysPre SM tb σ m S

/-- `RandomStateSpec`'s postcondition. -/
def RandomPost [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun a ↦ SM a ∧ InRegions (keysRegions tb) a) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
    RandomStatics m'.dmem ∧ (KeysDrawn tb m.dmem → KeysDrawn tb m'.dmem ∧ AgreeOn m.dmem m'.dmem hrkWrites) ∧
    ∀ σs stk objs, StartStatics σs m.dmem stk objs → StartStatics σs m'.dmem stk objs

/-- **The end of one call from `m`**: the return with `RandomStateSpec`'s postcondition, the thread's keys drawn and `OS_FUNCTIONS` as it was or std's table (`KeysSet`), or a stop in `Stp`. -/
def RandomEnd [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ RandomPost rt S SM tb σ m st.data ∧ KeysSet tb m.dmem st.data.dmem) ∨ (AtStop st ∧ Stp st)

end

public section

variable [Host] {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop} {σ : RtState} {m : MachineData}

/-- `RandomStateSpec` is these two texts. -/
theorem randomStateSpec_iff : RandomStateSpec rt S SM tb ↔
    ∀ σ, Spec (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel) (RandomPre rt S SM tb σ) (RandomPost rt S SM tb σ) := Iff.rfl

/-- **One call of `RandomState::new`, from the leaf's contract with the causes of its stops**: it returns with `RandomStateSpec`'s postcondition, or it is at one of the leaf's two stops with a failure
that the calls' relations admit. `Sh` is the leaf's stack. -/
theorem randomState_of_cause {k Sh : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RandomRandomState.code k)
    (hleaf : ∀ σ, SpecOrStopIn (AtEntropyCause V e) (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel) (fun m ↦ LeafPre rt Sh σ m ∧ PathMaskAt m.dmem) (LeafPost rt Sh σ))
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSh : Sh + 16 ≤ S) (hSt : St + 16 ≤ S) (hpre : RandomPre rt S SM tb σ m) (hmask : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (RandomEnd (AtEntropyCause V e) rt S SM tb σ m) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ :=
  randomState_specIn (Pm := True) hp htls hplt (fun σ m hm ↦ hleaf σ m ⟨⟨hm.1.1, hm.1.2.1.df, hm.1.2.2⟩, hm.2 trivial⟩) hSt hSh σ m ⟨hpre, fun _ ↦ hmask⟩

/-- **The same from the leaf's contract with its two sites only**, and with no premise on the image's bytes. -/
theorem randomState_of_site {k Sh : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RandomRandomState.code k) (hleaf : EntropyReturnsOrFails rt Sh)
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSh : Sh + 16 ≤ S) (hSt : St + 16 ≤ S) (hpre : RandomPre rt S SM tb σ m) :
    Eventually (step1 Host.exe) (RandomEnd AtEntropyFailure rt S SM tb σ m) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ :=
  randomState_specIn (Pm := False) hp htls hplt (fun σ m hm ↦ hleaf σ m ⟨hm.1.1, hm.1.2.1.df, hm.1.2.2⟩) hSt hSh σ m ⟨hpre, False.elim⟩

/-- **One call of `RandomState::new`, from the library's contracts.** `S0` is what a function of the library may use of the stack; the leaf has 832 bytes of its own. -/
theorem randomState_call (hp : RandomPlaced) (hL : HrkLibc R S0 e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (h0 : S0 + 848 ≤ S) (hSt : St + 16 ≤ S)
    (hpre : RandomPre rt S SM tb σ m) (hmask : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (RandomEnd (AtEntropyCause V e) rt S SM tb σ m) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hp
  exact randomState_of_cause (Sh := 832 + S0) h1 (entropy_cause (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL) htls hplt (by omega) hSt hpre hmask

/-- **The same with the two sites only**, from an entry whose image bytes are not known. -/
theorem randomState_call_site (hp : RandomPlaced) (hL : HrkLibc R S0 e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (h0 : S0 + 848 ≤ S) (hSt : St + 16 ≤ S)
    (hpre : RandomPre rt S SM tb σ m) :
    Eventually (step1 Host.exe) (RandomEnd AtEntropyFailure rt S SM tb σ m) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hp
  exact randomState_of_site (Sh := 832 + S0) h1 (entropy_returnsOrFails (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL) htls hplt (by omega) hSt hpre

/-- **For each call**: `RandomStateSpec` with the two stops beside the return, and the return with `KeysSet`. -/
theorem randomState_calls (hp : RandomPlaced) (hL : HrkLibc R S0 e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (h0 : S0 + 848 ≤ S) (hSt : St + 16 ≤ S) (σ : RtState) :
    SpecOrStopIn AtEntropyFailure (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel) (RandomPre rt S SM tb σ)
      (fun m m' ↦ RandomPost rt S SM tb σ m m' ∧ KeysSet tb m.dmem m'.dmem) :=
  fun _ hm ↦ randomState_call_site hp hL htls hplt h0 hSt hm

/-- `RandomStateSpec` is the stronger one: it excludes each stop. -/
theorem RandomStateSpec.orStop {Stp : MachineState → Prop} (h : RandomStateSpec rt S SM tb) (σ : RtState) :
    SpecOrStopIn Stp (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel) (RandomPre rt S SM tb σ) (RandomPost rt S SM tb σ) :=
  fun m hm ↦ (h σ m hm).mono fun _ h ↦ .inl h

/-! ## The leaf's writes -/

/-- **What the leaf writes of the statics**: `getrandom`'s three, and `OS_FUNCTIONS`, 8 bytes. -/
theorem leafWrites_iff {p : BitVec 64} : InRegions hrkWrites p ↔ InRegions getrandomStatics p ∨ InRange (addrOf hrkOsFunctions) 8 p := by
  constructor
  · rintro ⟨r, hr, hp⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact .inl ⟨r, hr, hp⟩
    · rw [List.mem_singleton.mp hr] at hp
      exact .inr hp
  · rintro (⟨r, hr, hp⟩ | hp)
    · exact ⟨r, List.mem_append_left _ hr, hp⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hp⟩

/-- **A return of the leaf that leaves `OS_FUNCTIONS` as it was writes no other static than `getrandom`'s three.** `OS_FUNCTIONS` is the whole difference; the other case of `LeafPost`'s `OsStep` is that it holds the address of std's table. -/
theorem leafPost_split {m m' : MachineData} (h : LeafPost rt S σ m m') (hos : ∀ p, InRange (addrOf hrkOsFunctions) 8 p → m'.dmem.get? p = m.dmem.get? p) :
    ∃ σ', RtPost rt S σ σ' (InRegions getrandomStatics) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m'.dmem := by
  obtain ⟨⟨σ', ⟨h1, h2, h3, h4, -, h6, h7⟩, hng, hlive, hhole, hrs⟩, -⟩ := h
  refine ⟨σ', ⟨h1, h2, h3, fun p hp ↦ ?_, fun p hp ↦ (hng p hp).imp_right .inl, h6, h7⟩, hng, hlive, hhole, hrs⟩
  by_cases ho : InRange (addrOf hrkOsFunctions) 8 p
  · exact hos p ho
  · refine h4 p fun hx ↦ hp ?_
    rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl ((leafWrites_iff.mp hx).resolve_right ho)))
    · exact .inr (.inr (.inr hx))

end

#guard_axioms randomState_of_cause
#guard_axioms randomState_of_site
#guard_axioms randomState_call
#guard_axioms randomState_call_site
#guard_axioms randomState_calls
#guard_axioms leafPost_split

end ProverX64V3Clmul.Shim.StartK
