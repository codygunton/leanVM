module

public import ProverAsm.Bus.X64.Table.Prove.Msg.SmallDrop
public import ProverAsm.Bus.X64.Table.Prove.Msg.GrpsLoop
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The loop over the tables' messages (1331 to 2931), from the path of the larger tables

- `LargePath`: what the loop takes of a table's first active round with eight rows a half or more (1667 to 1354).
- `first_message`: a table's first active round, from its linear part to its message (1521 to 1354).
- `messages_loop`: all tables.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf SmallMsg)
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols sliceOf colP colOf col_at)
open ProverAsm.Bus.X64.Table (WAt SplatsAt)
open ProverAsm.Bus.X64.Table.Exp (ValW)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false

@[expose] public section

/-- **A message is there**, or an allocation of a claim, of `calls`, was refused. -/
def SentOr [Host] (c : TCall) (k : Nat) (calls : List LibSite) (r i : Nat) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (st : MachineState) : Prop :=
  At k 1354 (fun m ↦ ∃ lines, Sent c r i lines d sp bytes pv m) st ∨ ClaimNull calls st

/-- **A first active round with eight rows a half or more**, from the choice by the number of rows to the message (1667 to 1354), or to a refused allocation. -/
def LargePath [Host] (c : TCall) (k : Nat) (calls : List LibSite) : Prop := ∀ (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8)
  (pv : VecHdr), Stretch k 1667 (fun m ↦ Closed c r i g q rs σ' lines P d sp bytes pv m ∧ 8 ≤ 2 ^ varAt c.a r) (SentOr c k calls r i d sp bytes pv)

end

public section

section
variable [Host] {c : TCall} {k ke r i Sr Sm : Nat} {calls : List LibSite} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **A table's first active round**, its linear part done, to its message. -/
theorem first_message (he : Entry c) (hp : Placed tableCode k) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) (hlarge : LargePath c k calls) (hms : SmallMsg c.rt Sm) (hmal : MallocSpec c.rt Sr) (hpm : PosixMemalignSpec c.rt Sr)
    (hfree : FreeSpec c.rt Sr) (hSm : Sm + 3840 + 128 ≤ c.S) (hSr : Sr + 3840 + 112 ≤ c.S) (hS : 4016 ≤ c.S) : Stretch k 1521 (LinDone c r i q σ' lines P d sp bytes pv) (SentOr c k calls r i d sp bytes pv) :=
  stretch_bind (grps he hp hmal hpm hSr) fun _ ⟨hpc, _, _, _, h⟩ ↦ .inr ⟨1625, _, ⟨hpc, h⟩, stretch_bind (closure he hp (by omega)) fun _ h ↦ h.elim (fun ⟨h8, hpc, h⟩ ↦ .inr ⟨1667, _, ⟨hpc, h, h8⟩, hlarge _ _ _ _ _ _ _ _ _ _ _ _⟩)
    fun ⟨h8, hpc, h⟩ ↦ .inr ⟨1641, _, ⟨hpc, h, h8⟩, stretch_bind (small_path he hp hpe hms hpm hfree hSm hSr hS) fun _ ⟨hpc, h⟩ ↦ .inl (.inl ⟨hpc, _, h⟩)⟩⟩

/-- **The loop over the tables' messages**, from any of its heads. -/
theorem messages_loop (he : Entry c) (hp : Placed tableCode k) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) (hlarge : LargePath c k calls) (hms : SmallMsg c.rt Sm) (hmal : MallocSpec c.rt Sr) (hpm : PosixMemalignSpec c.rt Sr)
    (hfree : FreeSpec c.rt Sr) (hSm : Sm + 3840 + 128 ≤ c.S) (hSr : Sr + 3840 + 112 ≤ c.S) (hS : 4016 ≤ c.S) :
    ∀ n i σ' lines P, 6 - i ≤ n → Stretch k 1331 (MsgCut c r i σ' lines P d sp bytes pv) fun st ↦ At k 2931 (fun m ↦ ∃ σ'' lines' P', MsgsCut c r σ'' lines' P' d sp bytes pv m) st ∨ ClaimNull calls st := by
  have hS' : 3952 ≤ c.S := by omega
  intro n
  induction n with
  | zero =>
    exact fun i σ' lines P hn ↦ stretch_bind (enter he hp hS') fun _ h ↦ h.elim (fun ⟨hpc, h⟩ ↦ .inl (.inl ⟨hpc, _, _, _, h⟩)) fun h ↦ absurd h.2.2 (by omega)
  | succ n ih =>
    refine fun i σ' lines P hn ↦ stretch_bind (to_fresh he hp hpm hSr _ i rfl) fun _ h ↦ h.elim (fun ⟨hpc, h⟩ ↦ .inl (.inl ⟨hpc, _, _, _, h⟩)) fun ⟨i', σ2, q, hi, hpc, h⟩ ↦ .inr ⟨1521, _, ⟨hpc, h⟩,
      stretch_bind (first_message he hp hpe hlarge hms hmal hpm hfree hSm hSr hS) fun _ h ↦ h.elim
        (fun ⟨hpc, l3, σ3, P3, h⟩ ↦ .inr ⟨1354, _, ⟨hpc, h⟩, stretch_bind (weigh he hp hS') fun _ h ↦ .inr ⟨1331, _, h, ih (i' + 1) σ3 l3 P3 (by omega)⟩⟩) fun h ↦ .inl (.inr h)⟩

end

end

#guard_axioms first_message
#guard_axioms messages_loop

end ProverAsm.Bus.X64.Table.Prove.Msg
