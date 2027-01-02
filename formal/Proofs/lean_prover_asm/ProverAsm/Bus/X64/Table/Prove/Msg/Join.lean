module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Lin
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.X64.NullFrom
import ProverAsm.Heavy

/-!
# The loop over the tables' messages (1331 to 2931): the pieces joined

- `stretch_bind`: a stretch, and after each of its ends the rest.
- `to_fresh`: from the head of the loop, the messages are summed, or a table is in its first active round, with its linear part in eight lanes.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false

public section

variable [Host] {k i : Nat}

/-- **A stretch, and the rest from each of its ends.** -/
theorem stretch_bind {P : MachineData → Prop} {Q R : MachineState → Prop} (h1 : Stretch k i P Q) (h2 : ∀ st, Q st → R st ∨ ∃ j P', At k j P' st ∧ Stretch k j P' R) : Stretch k i P R := fun m hm ↦
  (eventually_reaches (h1 m hm)).bind fun st ⟨hst, hr⟩ ↦ hst.elim (fun hq ↦ by
    rcases h2 st hq with h | ⟨j, P', ⟨hpc, hp⟩, h⟩
    · exact .done _ (.inl h)
    have e : (⟨st.data, Host.addrOf (k + j)⟩ : MachineState) = st := by cases st; exact congrArg _ hpc.symm
    have h := h st.data hp
    rw [e] at h
    exact h.mono fun _ h ↦ h.imp_right fun (h : TableRefused k st _) ↦ h.up hr (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)) fun h ↦ .done _ (.inr h)

variable {c : TCall} {r Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **From the head of the loop** over the tables that wait or have their messages. -/
theorem to_fresh (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : ∀ n i, 6 - i = n → Stretch k 1331 (MsgCut c r i σ' lines P d sp bytes pv) fun st ↦
    At k 2931 (MsgsCut c r σ' lines P d sp bytes pv) st ∨ ∃ i' σ'' q, i ≤ i' ∧ At k 1521 (LinDone c r i' q σ'' lines P d sp bytes pv) st := by
  have hS : 3952 ≤ c.S := by omega
  intro n
  induction n with
  | zero =>
    intro i hn
    refine stretch_bind (enter he hp hS) fun st h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ absurd h.2.2 (by omega)
  | succ n ih =>
    intro i hn
    refine stretch_bind (enter he hp hS) fun st h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr ⟨1334, _, h, ?_⟩
    have next : Stretch k 1331 (MsgCut c r (i + 1) σ' lines P d sp bytes pv) fun st ↦ At k 2931 (MsgsCut c r σ' lines P d sp bytes pv) st ∨ ∃ i' σ'' q, i ≤ i' ∧ At k 1521 (LinDone c r i' q σ'' lines P d sp bytes pv) st :=
      stretch_bind (ih (i + 1) (by omega)) fun st h ↦ .inl (h.imp_right fun ⟨i', σ2, q, h1, h2⟩ ↦ ⟨i', σ2, q, by omega, h2⟩)
    refine stretch_bind (look he hp hS) fun st h ↦ ?_
    rcases h with h | h | h
    · exact .inr ⟨1331, _, h, next⟩
    · refine .inr ⟨1444, _, h, stretch_bind (lin_alloc he hp hpm hSr) fun st ⟨hpc, σ2, q, h⟩ ↦ .inr ⟨1501, _, ⟨hpc, h⟩, stretch_bind (lin_fill he hp hS) fun st h ↦ .inl (.inr ⟨i, σ2, q, le_rfl, h⟩)⟩⟩
    · exact .inr ⟨1354, _, h, stretch_bind (weigh he hp hS) fun st h ↦ .inr ⟨1331, _, h, next⟩⟩

end

#guard_axioms to_fresh

end ProverAsm.Bus.X64.Table.Prove.Msg
