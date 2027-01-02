import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverX64V3Clmul.Shim.StartK.StartEndsOf
import ProverX64V3Clmul.Shim.StartK.SpecOr
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverAsm.Heavy

/-!
# The ends of `start` at the entry's call (x86-64)

- **`start_comes`**: in each execution from the call of `start` there is a return with its postcondition, or a failed allocation, or what `hashmap_random_keys` has for an end. Its premises on the host are those of `StartHost`: the thread pool is in none of them.
- **`start_comes_back`**: this for a legal call, where the random bytes may not come. Proved, with no premise.

They do not say why an allocation failed. `CauseOfStart` is that, still a premise of the join, and **`startEnds_of_cause`** gives `StartEndsFrom` from it alone. `StartCause.lean` proves the cause, from two more facts on the host.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverAsm.Statement.Closed (NoMemory)
open ProverX64V3Clmul.DispKit (BackFrom Later Trace later_of_eventually)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK
open Frozen.P06 (RandomBytesEnd)

section
variable [Host]

/-- **An end of the call of `start` at `i`**: its return with the postcondition, a failed allocation, or a place with `G`. -/
def StartEndOr (c : Call) (r : Nat → MachineState) (G : Nat → Prop) (i j : Nat) : Prop :=
  (BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data) ∨ AllocAbort (r j) ∨ G j

/-- **The places where the call of `start` at `i` ends**, where the system may refuse random bytes: also an end in a request for these. -/
abbrev StartEnd (c : Call) (r : Nat → MachineState) (V : Seen) (e : BitVec 64) (i j : Nat) : Prop := StartEndOr c r (RandomBytesEnd r V e i) i j

/-- **What `start` and its callees need of the host**: their code, the library's contracts that they use, and `TABLES` not at the address 0. It names nothing of the thread pool. -/
structure StartHost (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop where
  start : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k
  callees : StartPlaced
  random : RandomPlaced
  memory : MemLibc rt S
  tls : TlsGetAddrSpec rt S tb
  plt : PltJmp "__tls_get_addr"
  tables : addrOf Build.X64.gPowTablesLabel ≠ 0

/-- **`start` in one execution**: it comes to one of its ends. `hleaf`: what `hashmap_random_keys` does in this execution. -/
theorem start_comes {c : Call} (L : StartHost c.rt c.rt.budget c.tb) (hroom : c.rt.budget + 10608 + Start.fsz ≤ c.S) {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) {i : Nat} (hpc : (r i).pc = Kraken.label! startLabel)
    (hpre : StartPreK c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap (r i).data) (hmask : PathMaskAt (r i).data.dmem) {G : Nat → Prop} (hleaf : LeafLater r i (StartEndOr c r G i) c.rt c.rt.budget) :
    ∃ j, i ≤ j ∧ StartEndOr c r G i j := by
  have hfs : Start.fsz = 976 := rfl
  have e1 : c.S - Start.fsz + Start.fsz = c.S := Nat.sub_add_cancel (by omega)
  obtain ⟨ks, hk⟩ := L.start
  have hend : ∀ st, ((st.pc = retOf (r i).data ∧ rspOf st.data = rspOf (r i).data + 8#64 ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data st.data) ∨ AllocAbort st ∨ Later r i (StartEndOr c r G i) st) →
      Later r i (StartEndOr c r G i) st := fun st h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact fun a _ hs ↦ ⟨a, Nat.le_refl _, .inl (hs ▸ ⟨⟨h1, h2⟩, h3⟩)⟩
    · exact fun a _ hs ↦ ⟨a, Nat.le_refl _, .inr (.inl (hs ▸ h))⟩
    · exact h
  have h := start_callOr_cont_of_contracts (E := Later r i (StartEndOr c r G i)) (SM := InRegions (startWrites c.tb)) (S := c.S - Start.fsz) (x := c.x) (R := c.R) hk (hk.label (j := 0) rfl) L.callees L.memory L.tables (by omega)
    (fun σ m1 h1 h2 kR ↦ (randomState_later (p := i) (G := StartEndOr c r G i) L.random hleaf L.tls L.plt (by omega) (by omega) hmask σ m1 h1 h2 fun st h3 h4 h5 ↦ (kR st h3 h4 h5).mono fun st h ↦ hend st (by rwa [e1] at h)).mono
      fun _ h ↦ .inr (.inr h)) (by rw [e1]; exact hpre)
  rw [e1] at h
  have hi : r i = ⟨(r i).data, Kraken.label! startLabel⟩ := by rw [← hpc]
  exact later_of_eventually hr hbase (h.mono hend) i (Nat.le_refl _) hi

/-- **A legal call has it.** -/
theorem Call.Legal.startHost {c : Call} (hl : AllPlaced) (hc : c.Legal) : StartHost c.rt c.rt.budget c.tb :=
  have ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, htls, hplt, _⟩, _⟩ := hc.contracts
  ⟨hl.1 (ProverX64V3Clmul.Prove.LeanvmProverPinStart.entryLabel, _) (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 8) rfl⟩),
    startPlaced_of_list hl.1, randomPlaced_of_list hl.1, .of_contracts hc.contracts, htls, hplt, hc.tables⟩

theorem Call.Legal.startRoom {c : Call} (hc : c.Legal) : c.rt.budget + 10608 + Start.fsz ≤ c.S := by
  have h1 := hc.room.start
  have h2 : Start.fsz = 976 := rfl
  have h3 : entryFrame = 976 := rfl
  have h4 : c.S = c.n - entryFrame := rfl
  omega

/-- **`start` in one execution**, where the system may refuse random bytes. -/
theorem start_comes_random {c : Call} (L : StartHost c.rt c.rt.budget c.tb) (hroom : c.rt.budget + 10608 + Start.fsz ≤ c.S) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hL : HrkCallsOn r c.rt c.rt.budget e V)
    {i : Nat} (hpc : (r i).pc = Kraken.label! startLabel) (hpre : StartPreK c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap (r i).data) (hmask : PathMaskAt (r i).data.dmem) : ∃ j, i ≤ j ∧ StartEnd c r V e i j :=
  start_comes L hroom hr hbase hpc hpre hmask (leafLater_on L.random hL hr hbase (fun _ _ _ h1 h2 h3 ↦ .inr (.inr (.refused ⟨h1, h2⟩ h3))) (fun _ _ h1 h2 ↦ .inr (.inr (.endless h1 h2)))
    fun _ _ _ h1 h2 ↦ .inr (.inr (.unanswered ⟨h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h⟩ h2)))

/-- **`start` in one execution** from a legal call. -/
theorem start_comes_back {c : Call} {k : Nat} (hl : AllPlaced) (hc : c.Legal) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hL : HrkCallsOn r c.rt c.rt.budget e V) {i : Nat} (A : AtStart c k (r i)) :
    ∃ j, i ≤ j ∧ StartEnd c r V e i j :=
  start_comes_random (hc.startHost hl) hc.startRoom hr hbase hL A.pc A.pre A.mask

/-- **The cause of a failure of `start`, open.** An execution in which the call of `start` ends has an end of that call with its cause: if it is the return with a status in the slot, or a failed allocation, then a request for memory inside the call, before that end, was refused.
**`start_cause`** (`StartCause.lean`) proves this with two premises that are not here: that the library beside the program answers as its contracts say (`LibraryBeside`), and that no other code is at a stop entry (`LabelsAlone`). Without them it is not to be had: the contracts say what a call comes to in the end, and not by what states. -/
def CauseOfStart : Prop := ∀ (c : Call) (k : Nat), AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → HrkCallsOn r c.rt c.rt.budget e V →
  ∀ i, AtStart c k (r i) → ∀ j, i ≤ j → StartEnd c r V e i j → ∃ j, i ≤ j ∧ StartEnd c r V e i j ∧ (AllocAbort (r j) → ¬ RandomBytesEnd r V e i j → NoMemory r i j) ∧
    (BackFrom (r i).data (r j) → fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1 → NoMemory r i j)

/-- **`StartEndsFrom` from the cause alone.** -/
theorem startEnds_of_cause (h : CauseOfStart) : StartEndsFrom := by
  intro c k hl hc r V e hr hbase hL i A
  obtain ⟨j0, h1, h2⟩ := start_comes_back hl hc hr hbase hL A
  obtain ⟨j, h3, h4, h5, h6⟩ := h c k hl hc r V e hr hL i A j0 h1 h2
  by_cases hb : RandomBytesEnd r V e i j
  · exact ⟨j, h3, .inr (.inr hb)⟩
  rcases h4 with ⟨h4, h7⟩ | h4 | h4
  · exact ⟨j, h3, .inl ⟨h4, h7, h6 h4⟩⟩
  · exact ⟨j, h3, .inr (.inl ⟨h4, h5 h4 hb⟩)⟩
  · exact absurd h4 hb

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_comes_back
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_comes
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.startEnds_of_cause
