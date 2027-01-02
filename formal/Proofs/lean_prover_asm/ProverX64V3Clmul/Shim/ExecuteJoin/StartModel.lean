import ProverX64V3Clmul.Shim.ExecuteJoin.StartCause
import ProverX64V3Clmul.Shim.ExecuteJoin.EntryToStart
import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverX64V3Clmul.Runtime.Witness.Joint.TwoCalls
import ProverAsm.Heavy

/-!
# The cause of a failure of `start`, beside a library and with a pool of two threads (x86-64)

The host is `hostE` (`Example.lean`): the program of `host2` beside the C library of `Witness/ModelLibrary.lean`, which does what its contracts allow. Each request for memory can be granted or refused there, but a `malloc` that has room is granted.

**`start_cause_two`**: there is a legal call of `leanvm_prover_execute` where a pool of two threads is ready, and an execution from it. Each execution from it comes to `start` with all that `start_cause` asks for (`LabelsAlone stopLabels` and `LibraryBeside` among it). There `start` returns with a
program, or a request of this execution was refused before the failure; with no refused request the failure is excluded.

It is a model: one input of one instruction. That no request of an execution is refused is not shown: the heap has 256 MB, and how much `start` asks for is not said. `calloc`, `realloc` and `posix_memalign` may refuse in this model where there is room.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement ProverAsm.Statement.Closed
open Frozen.P08 (exitHost)
open Frozen.P06 (RandomBytesEnd)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom Trace)
open ProverX64V3Clmul.Runtime.Witness.Joint (execute_warm)
open ProverX64V3Clmul.Shim.StartK
open ProverAsm.Witness ProverAsm.Witness.ColdCall ProverAsm.Witness.ColdLib
open ProverAsm.Witness.EntryProve (tbP)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostE

/-- The return address of the call of `start` is that of an instruction of the entry. -/
private theorem exit_call : ∃ i, Prove.LeanvmProverExecute.code[12]? = some (.instr i) := ⟨_, rfl⟩

/-- **The library beside an execution**, for the call of `start` at `s` in the entry's code. -/
theorem beside_E {S : Nat} {s : MachineState} {k : Nat} (hk : Placed Prove.LeanvmProverExecute.code k) (hr : retOf s.data = Host.addrOf (k + 12)) {r : Nat → MachineState} (ht : Trace r) : LibraryBeside (wrt (400 + 1312)) S tbP (startExits s) r seenE bumpW := by
  have M : LibcWitness.Meets (wrt (400 + 1312)) tbP bumpW := meetsM
  have back : ∀ a ∈ startExits s, ¬ Host.library.entry a := fun a ha ↦ by
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨_, hi⟩ := exit_call
      rw [hr]
      exact fun he ↦ Host.library.off _ _ (hk.1.getElem?_of hi rfl) (NativeRustcX64.Sym.instr_size_pos (hk.1.getElem?_of hi rfl)) he
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      exact stops_offM (List.mem_append_right _ hl)
  have N : @LibcWitness.Meets (exitHost (startExits s)) (wrt (400 + 1312)) tbP bumpW := M.mask
  exact ⟨(answersM S).alloc, @LibcWitness.Meets.memcpy (exitHost (startExits s)) _ _ _ _ N, @LibcWitness.Meets.memmove (exitHost (startExits s)) _ _ _ _ N, @LibcWitness.Meets.memset (exitHost (startExits s)) _ _ _ _ N, @LibcWitness.Meets.free (exitHost (startExits s)) _ _ _ _ N,
    @LibcWitness.Meets.tls (exitHost (startExits s)) _ _ _ _ N, @LibcWitness.Meets.plt (exitHost (startExits s)) _ _ _ N, M.calls ht back, back⟩

/-- **`start` beside a library, with a pool of two threads.** There is a legal call `c` of `leanvm_prover_execute` with such a pool, and an execution from it. Each one comes to the call of `start`, at a place `i`, and from there:

- `start` returns with a program, or random bytes do not come, or it fails and a request for memory of this execution was refused before;
- if no request was refused, it does not fail for want of memory;
- each `malloc` that the heap has room for was granted. -/
theorem start_cause_two : ∃ (c : Call) (k : Nat), AllPlaced ∧ Placed Prove.LeanvmProverExecute.code k ∧ c.Legal ∧ TopologyAt 2 c.m.dmem ∧ ¬ PoolUninit c.m.dmem ∧ c.σ.tls 1 ≠ 0 ∧ (∃ r, Trace r ∧ r 0 = c.start) ∧
    ∀ r, Trace r → r 0 = c.start → ∃ i, AtStart c k (r i) ∧ (∃ j, i ≤ j ∧ StartCaused c r (RandomBytesEnd r seenE bumpW i) i j) ∧
      ((∀ j, ¬ NoMemory r i j) → ∃ j, i ≤ j ∧ ((BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data ∧ fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 ≠ 2 ^ 64 - 1) ∨
        RandomBytesEnd r seenE bumpW i j)) ∧
      ∀ n, (r n).pc = Kraken.label! "malloc" → GrantsM (400 + 1312) (r n) (r (n + 1)) := by
  obtain ⟨σ, K, m, a, r, ⟨ha, hl, hL, hB, hI, hC, hr, h0, -, hU, hT⟩, -, h1⟩ := execute_warm
  obtain ⟨c, hc, em, ert, eσ, -, -, -, -, et, -⟩ := legal_of hL hB hI hC
  have hAll : AllPlaced := ⟨fun f hf ↦ hl f (List.mem_append_left _ hf), fun f hf ↦ hl f (List.mem_append_right _ hf)⟩
  obtain ⟨k, hk⟩ : ∃ k, Placed Prove.LeanvmProverExecute.code k := hl (_, _) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) (a := X64.proveFns) rfl, List.mem_of_getElem? (i := 5) rfl⟩))
  refine ⟨c, k, hAll, hk, hc, em ▸ hT, em ▸ hU, eσ ▸ h1, ⟨r, hr, by rw [h0, ← em]; rfl⟩, fun r hr h0 ↦ ?_⟩
  have hb : (r 0).data.fsBase = Host.tp := by rw [h0]; exact hc.thread
  obtain ⟨i, -, A⟩ := (entry_to_start c k hAll hk hc).along_trace hr hb (i := 0) h0
  have calls : Hrk.HrkCallsOn r c.rt c.rt.budget bumpW seenE := by rw [ert]; exact LibcWitness.Meets.callsOn (meetsM (rt := wrt (400 + 1312)) (tb := tbP)) hr
  have h := start_cause hAll hk ha hc hr hb (V := seenE) (e := bumpW) calls A (by rw [ert, et]; exact beside_E hk A.frame.ret hr)
  exact ⟨i, A, h, StartCaused.granted h, fun n hn ↦ (ansM.1 (trace_ans hr (by rw [hn]; exact @LibcWitness.Meets.entry hostE _ _ _ meetsM .malloc))).2.1⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_cause_two
