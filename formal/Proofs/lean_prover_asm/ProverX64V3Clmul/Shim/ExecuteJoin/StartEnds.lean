import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverX64V3Clmul.Shim.StartK.StartEndsOf
import ProverX64V3Clmul.Shim.StartK.SpecOr
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverAsm.Heavy

/-!
# `start` at the entry's call, but for the cause of a failure (x86-64)

- **`start_comes_back`**: in each execution from the call of `start` there is a return with its postcondition, or a failed allocation, or the random bytes do not come. Proved, with no premise.
- `CauseOfStart`: what the contracts of `start`'s callees do not say: where a failure is, a request for memory was refused before it, inside the call. **Open**, no theorem here proves it.
- **`startEnds_of_cause`**: `StartEndsFrom` from `CauseOfStart` alone.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Runtime.Hrk (HrkCallsOn Seen)
open ProverAsm.Statement.Closed (NoMemory)
open ProverX64V3Clmul.DispKit (BackFrom Later Trace later_of_eventually)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK
open Frozen.P06 (RandomBytesEnd)

section
variable [Host]

/-- **The places where the call of `start` at `i` ends**: its return with the postcondition, a failed allocation, or an end in a request for random bytes. -/
def StartEnd (c : Call) (r : Nat → MachineState) (V : Seen) (e : BitVec 64) (i j : Nat) : Prop :=
  (BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data) ∨ AllocAbort (r j) ∨ RandomBytesEnd r V e i j

/-- **`start` in one execution**: it comes to one of its ends. -/
theorem start_comes_back {c : Call} {k : Nat} (hl : AllPlaced) (hc : c.Legal) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hL : HrkCallsOn r c.rt c.rt.budget e V) {i : Nat} (A : AtStart c k (r i)) :
    ∃ j, i ≤ j ∧ StartEnd c r V e i j := by
  have hroom := hc.room.start
  have hfs : Start.fsz = 976 := rfl
  have he : entryFrame = 976 := rfl
  have hS : c.S = c.n - entryFrame := rfl
  have e1 : c.S - Start.fsz + Start.fsz = c.S := Nat.sub_add_cancel (by omega)
  obtain ⟨ks, hk⟩ : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k :=
    hl.1 (ProverX64V3Clmul.Prove.LeanvmProverPinStart.entryLabel, _) (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 8) rfl⟩)
  have hR := randomPlaced_of_list hl.1
  have hRC := hc.contracts
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, htls, hplt, _⟩, _⟩ := id hRC
  have hend : ∀ st, ((st.pc = retOf (r i).data ∧ rspOf st.data = rspOf (r i).data + 8#64 ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data st.data) ∨ AllocAbort st ∨ Later r i (StartEnd c r V e i) st) →
      Later r i (StartEnd c r V e i) st := fun st h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact fun a _ hs ↦ ⟨a, Nat.le_refl _, .inl (hs ▸ ⟨⟨h1, h2⟩, h3⟩)⟩
    · exact fun a _ hs ↦ ⟨a, Nat.le_refl _, .inr (.inl (hs ▸ h))⟩
    · exact h
  have hleaf : LeafLater r i (StartEnd c r V e i) c.rt c.rt.budget := leafLater_on hR hL hr hbase (fun h j _ h1 h2 h3 ↦ .inr (.inr (.refused ⟨h1, h2⟩ h3))) (fun h _ h1 h2 ↦ .inr (.inr (.endless h1 h2)))
    fun h j _ h1 h2 ↦ .inr (.inr (.unanswered ⟨h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h⟩ h2))
  have h := start_callOr_cont_of_contracts (E := Later r i (StartEnd c r V e i)) (SM := InRegions (startWrites c.tb)) (S := c.S - Start.fsz) (x := c.x) (R := c.R) hk (hk.label (j := 0) rfl) (startPlaced_of_list hl.1) hRC hc.tables (by omega)
    (fun σ m1 h1 h2 kR ↦ (randomState_later (p := i) (G := StartEnd c r V e i) hR hleaf htls hplt (by omega) (by omega) A.mask σ m1 h1 h2 fun st h3 h4 h5 ↦ (kR st h3 h4 h5).mono fun st h ↦ hend st (by rwa [e1] at h)).mono
      fun _ h ↦ .inr (.inr h)) (by rw [e1]; exact A.pre)
  rw [e1] at h
  have hi : r i = ⟨(r i).data, Kraken.label! startLabel⟩ := by rw [← A.pc]
  exact later_of_eventually hr hbase (h.mono hend) i (Nat.le_refl _) hi

/-- **The cause of a failure of `start`, open.** An execution in which the call of `start` ends has an end of that call with its cause: if it is the return with a status in the slot, or a failed allocation, then a request for memory inside the call, before that end, was refused.
The contracts of `start`'s callees say that a function succeeds or fails. They do not say why it failed, so they do not give this. -/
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
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.startEnds_of_cause
