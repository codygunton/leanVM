module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Shim.StartK.StartEndsOf
import ProverAsm.Heavy

/-!
# The failed request on the path to the stop

`StartRefused` says of a state that a request failed before it. Here the request and its return are on a list `L` of states of the run, in their order.

- `Seen.one V l c r`: the calls of `V` that are the one call of `l` from `c` with the return `r`. So `Refused (V.one l c r) e` says that this very call failed;
- **`StartRefusedOn b V e L q`**: on `L` there are, in this order, `start`'s entry, the entry of `hashmap_random_keys`, the entry of the request, its return with the failure, and the stop `q`;
- **`StartRefused.on`**: a run that comes from such a stop to `st` has a list of all its states (`Steps`) with this. `exists_refusedOn`: the same for a theorem that has a list already.

**What the list is.** `∃ L, Steps s0 L st ∧ ..` names a path of the machine from `s0` to `st`, as in every theorem on a path here (`prove_run`). The end state alone does not say by which path a run came to it.

In the arm `device` where a `getrandom` of the same invocation fell back, `L` has the request to the device. The failed `getrandom` is in `EntropyArm`, and is not placed on `L`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Contract.Prove
open ProverX64V3Clmul.DispKit (Runs Steps OnPath runs_steps exists_listed)
open scoped List

@[expose] public section

/-- **The states of a refusal on the list `L`, in order**: `start`'s entry at `m`; the entry of `hashmap_random_keys` at `mh`; the entry of the request, a call of `l` from `c`; its return `r`, with the failure; the stop `q`. The request is the one that
failed: at `panic_fmt` a `getrandom` with no fallback, at `unwrap_failed` an `open64` or a `read` of the device. -/
def StartRefusedOn [Host] (b : ProverX64V3Clmul.Shim.Ctx) (V : Seen) (e : BitVec 64) (L : List MachineState) (q : MachineState) : Prop :=
  ∃ (m mh c r : MachineData) (l : Label), AtStart b m ∧
    [⟨m, Kraken.label! startLabel⟩, ⟨mh, Kraken.label! hashmapRandomKeysLabel⟩, ⟨c, Kraken.label! l⟩, ⟨r, retOf c⟩, q] <+ L ∧ EntropyArm V e mh q ∧
    ((q.pc = Kraken.label! panicFmtLabel ∧ Refused (V.one l c r) e) ∨ (q.pc = Kraken.label! unwrapFailedLabel ∧ (OpenFailed (V.one l c r) e ∨ ReadFailed (V.one l c r) e)))

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {e : BitVec 64} {q st : MachineState}

/-- An arm names one failed call, made before the stop. -/
private theorem arm_call {mh : MachineData} (h : EntropyArm V e mh q) : ∃ (l : Label) (c r : MachineData), MadeCall ⟨mh, Kraken.label! hashmapRandomKeysLabel⟩ l c r ∧ Runs Host.exe ⟨r, retOf c⟩ q ∧
    ((q.pc = Kraken.label! panicFmtLabel ∧ Refused (V.one l c r) e) ∨ (q.pc = Kraken.label! unwrapFailedLabel ∧ (OpenFailed (V.one l c r) e ∨ ReadFailed (V.one l c r) e))) := by
  cases h with
  | fatal _ _ pc _ cause =>
    obtain ⟨v, f, ⟨c, r, h, h1, h2⟩, h3⟩ := cause
    rcases h with ⟨⟨hv, ⟨g1, -, g2⟩, -, hr⟩, hf⟩ | ⟨⟨hv, ⟨g1, -, g2⟩, -, hr⟩, hf⟩
    · exact ⟨_, c, r, ⟨g1, g2⟩, hr, .inl ⟨pc, v, f, ⟨c, r, .inl ⟨⟨hv, rfl, rfl, rfl⟩, hf⟩, h1, h2⟩, h3⟩⟩
    · exact ⟨_, c, r, ⟨g1, g2⟩, hr, .inl ⟨pc, v, f, ⟨c, r, .inr ⟨⟨hv, rfl, rfl, rfl⟩, hf⟩, h1, h2⟩, h3⟩⟩
  | device _ _ pc _ cause =>
    rcases cause.2 with ⟨c, r, ⟨hv, ⟨g1, -, g2⟩, -, hr⟩, h⟩ | ⟨c, r, ⟨hv, ⟨g1, -, g2⟩, -, hr⟩, h⟩
    · exact ⟨_, c, r, ⟨g1, g2⟩, hr, .inr ⟨pc, .inl ⟨c, r, ⟨hv, rfl, rfl, rfl⟩, h⟩⟩⟩
    · exact ⟨_, c, r, ⟨g1, g2⟩, hr, .inr ⟨pc, .inr ⟨c, r, ⟨hv, rfl, rfl, rfl⟩, h⟩⟩⟩

/-- **The chain of runs through the states of the refusal.** -/
theorem StartRefused.chain (h : StartRefused b V e q) : ∃ C, OnPath ⟨b.m0, Host.addrOf b.k⟩ C q ∧ ∀ L, C <+ L → StartRefusedOn b V e L q := by
  obtain ⟨m, hat, h1, mh, h2, harm⟩ := h
  obtain ⟨l, c, r, ⟨h3, h4⟩, h5, hf⟩ := arm_call harm
  exact ⟨[⟨m, Kraken.label! startLabel⟩, ⟨mh, Kraken.label! hashmapRandomKeysLabel⟩, ⟨c, Kraken.label! l⟩, ⟨r, retOf c⟩, q], ⟨h1, h2, h3, h4, h5, .refl _⟩,
    fun L hL ↦ ⟨m, mh, c, r, l, hat, hL, harm, hf⟩⟩

/-- **A list of all states of a run, with another end `P` or a refusal at one of them**: then there is such a list with `P`, or with the refusal in order. -/
theorem exists_refusedOn {P : List MachineState → Prop} (h : ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (P (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l : List MachineState), StartRefused b V e q)) :
    ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (P (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V e (⟨b.m0, Host.addrOf b.k⟩ :: l) q) :=
  exists_listed (fun _ ↦ StartRefused.chain) h

/-- **The states of the refusal are on one list with all states of a run through the stop.** -/
theorem StartRefused.on (h : StartRefused b V e q) (hr : Runs Host.exe q st) : ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V e (⟨b.m0, Host.addrOf b.k⟩ :: l) q := by
  obtain ⟨C, h1, h2⟩ := h.chain
  obtain ⟨l1, h3, h4⟩ := h1.steps
  obtain ⟨l2, h5⟩ := runs_steps hr
  exact ⟨l1 ++ (l2 ++ [st]), h3.append h5, h2 _ (.cons _ (h4.trans (List.sublist_append_left _ _)))⟩

/-- The stop is on the list. -/
theorem StartRefusedOn.mem {L : List MachineState} (h : StartRefusedOn b V e L q) : q ∈ L := let ⟨_, _, _, _, _, _, h, _⟩ := h; h.subset (by simp)

end

#guard_axioms StartRefused.on
#guard_axioms exists_refusedOn

end ProverX64V3Clmul.Shim.StartK
