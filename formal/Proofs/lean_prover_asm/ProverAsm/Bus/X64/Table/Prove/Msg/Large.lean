module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Close
public import ProverAsm.Bus.X64.Table.Jobs.Expand
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandSite
import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandOwn
import ProverAsm.Bus.X64.Table.Prove.Msg.Reduce
import ProverAsm.Bus.X64.Table.Prove.Msg.Slots
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Msg.Env
import ProverAsm.Heavy

/-!
# A table's first active round with eight rows a half or more (1667 to 1354)

`large_path`: the job's words, the slots, the job by the pool or by the thread itself, the sums, the frees and the reductions, in one.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

public section
variable [Host] {c : TCall} {k kx ke Sr Sd : Nat}

/-- **A first active round with eight rows a half or more.** -/
theorem large_path (he : Entry c) (hp : Placed tableCode k) (hpx : Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) (hpm : PosixMemalignSpec c.rt Sr)
    (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (L : LoneLib c.rt (c.sc.tbs 0)) (hSd : expandFrame + 40 ≤ Sd) (hb : expandFrame + c.rt.budget ≤ Sd)
    (hS : Sd + drainFrame + 3840 + 120 ≤ c.S) : LargePath c k (expandCalls kx) := by
  intro r i g q rs σ' lines P d sp bytes pv
  have hS' : 3952 ≤ c.S := by omega
  -- From the cut after the job.
  have rest : ∀ v s σ1 l1, Stretch k 2351 (Swept c r i g q rs v s σ1 l1 P d sp bytes pv) (SentOr c k (expandCalls kx) r i d sp bytes pv) := fun v s σ1 l1 ↦
    stretch_bind (acc_all he hp hfree hSr) fun _ ⟨hpc, d0, σ2, h⟩ ↦ .inr ⟨2595, _, ⟨hpc, d0, h⟩, stretch_bind (drop_all he hp hfree hSr) fun _ ⟨hpc, F, σ3, h⟩ ↦ .inr ⟨2691, _, ⟨hpc, h⟩, stretch_bind (reduce_large he hp hS') fun _ h ↦ h.elim
      (fun h ↦ .inr ⟨2017, _, h, stretch_bind (lined_path he hp hfree hSr) fun _ ⟨hpc, h⟩ ↦ .inl (.inl ⟨hpc, _, h⟩)⟩) fun h ↦ .inr ⟨2024, _, h, stretch_bind (meet_path he hp hS') fun _ ⟨hpc, h⟩ ↦ .inl (.inl ⟨hpc, _, h⟩)⟩⟩⟩
  exact stretch_bind (job_words he hp hpm hSr) fun _ ⟨hpc, σ1, v, h, _⟩ ↦ .inr ⟨1795, _, ⟨hpc, h⟩, stretch_bind (slots_empty he hp hpm hSr) fun _ ⟨hpc, σ2, s, h⟩ ↦ .inr ⟨2203, _, ⟨hpc, h⟩, stretch_bind (env_set he hp hS') fun _ h ↦ h.elim
    (fun h ↦ .inr ⟨2230, _, h, stretch_bind (expand_site he hp hpx hpe hd hSd hb he.hole hS) fun _ h ↦ h.elim (fun ⟨hpc, σ3, l3, h⟩ ↦ .inr ⟨2351, _, ⟨hpc, h⟩, rest _ _ _ _⟩) fun h ↦ .inl (.inr h)⟩)
    fun h ↦ .inr ⟨2343, _, h, stretch_bind (expand_own he hp hpx hpe L hSd hb he.hole hS) fun _ h ↦ h.elim (fun ⟨hpc, σ3, l3, h⟩ ↦ .inr ⟨2351, _, ⟨hpc, h⟩, rest _ _ _ _⟩) fun h ↦ .inl (.inr h)⟩⟩⟩

end

#guard_axioms large_path

end ProverAsm.Bus.X64.Table.Prove.Msg
