import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Call
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.KeccakGkr.Prove.SegmentTarget
import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Witness.PlacedLists
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Heavy

/-!
# C9.12 and C9.17:wholeKeccak: the premises hold together, with two threads

On the model host `ColdLib.host2`, with the one model library `holeLib` (`BusCalls.lean`), which is code:

- `keccak_reduction_met`: all premises of `KeccakReturn` (C9.17:wholeKeccak) at one call of `Witness::prove`. The first claim of the reduction (C9.12) starts at the same entry with the same premises and two facts of the linked file more,
  `KeccakLinkedAt`, which hold there too;
- `segment_draws_met`: all premises of `KeccakSegmentDraws` (C9.12:segmentDraws) at the same call.

The call is the one of `Call.lean`: one step, its column as the build writes it, the witness rebuilt from the column. The pool is ready and has a second worker (`T = 2`): the second thread is in the runtime's state.
**Not shown**: that a run of the prover comes to this state. Nothing here uses where the library's code stands.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 ProverAsm.Statement.Commit.X64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Statement.X64 (proverDirs keccakGkrFns)
open ProverAsm.Witness.EntryProve (tbP)
open ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells ProverAsm.Witness.CallLabels ProverAsm.Witness.ColdLib ProverAsm.Witness.SeqHost
open ProverAsm.Witness.States (holeLib workerStack busCalls_two)
open ProverX64V3Clmul.KeccakGkr (WitnessProve.code)
open ProverX64V3Clmul.Shim.ProveJoin.Rows (KeccakCall keccakNeed)

/-- **The linked file's facts that C9.12 needs besides `KeccakCall`**: the addresses of the image and of the thread's words, and the word that the loader writes for `WORKER_ID`'s `tls_index`. -/
structure KeccakLinkedAt [Kraken.Labels] (tb : BitVec 64) (c : ProverX64V3Clmul.KeccakGkr.Prove.Call) : Prop where
  link : ImageLink proveImageAll tb
  index : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0

theorem placed_at [Host] (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × List Directive)} {l : String} {F : List Directive} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) :
    ∃ k, Placed F k := h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- A function of `keccak_gkr`, by its place in the list. -/
theorem gkr_placed [Host] (h : ListPlaced) (b : Nat) {l : String} {F : List Directive} (hb : keccakGkrFns[b]? = some (l, F)) : ∃ k, Placed F k := placed_at h 6 rfl hb

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of the whole Keccak reduction hold together**, with two threads: the code and the library's contracts (`BusCalls`), the function's place, the stack, and the whole entry. -/
theorem keccak_reduction_met : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat) (c : ProverX64V3Clmul.KeccakGkr.Prove.Call),
    BusCalls rt S0 Sw tb cell off ∧ HoleOff rt ∧ Placed WitnessProve.code k ∧ keccakNeed S0 ≤ S ∧ rt.budget = S0 ∧ KeccakCall rt S tb cell off 1 colV c ∧ KeccakLinkedAt tb c ∧ c.X.T = 2 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hT := ProverAsm.Witness.ColdFill.threads2
  have hb := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := gkr_placed hb.list 58 rfl
  have hc := keccak_call_two (B := States.libBudget) (S := 0x40000) hostFacts2 hT (by decide) (by decide)
  refine ⟨holeLib, holeLib.budget, workerStack, tbP, WarmProve.cellW, startOf cellsAt scratchDtpoffLabel, k, _, _, hb, States.holeOff_lib, hk, ?_, rfl, hc, ⟨ColdFill.linkC hostFacts2, ?_⟩, rfl⟩
  · show 1312 + 122880 ≤ 0x40000 + 2000
    decide
  · exact (TwoState.index_at hostFacts2 data_keccak (by decide +kernel)).2.2

/-- **All premises of the Keccak prover's draw of the segment's challenges hold together**, with two threads, at the same call. -/
theorem segment_draws_met : ∃ (k kv kd S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) (c : ProverX64V3Clmul.KeccakGkr.Prove.Call),
    Placed WitnessProve.code k ∧ Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv ∧ Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd ∧ RuntimeContracts c.rt S0 Sw tb cell off ∧
      S0 + ProverAsm.Transcript.X64Tier.SampleVec.frameSize ≤ c.S ∧ ProverAsm.Statement.TranscriptTier.duplexStack + ProverAsm.Transcript.X64Tier.SampleVec.frameSize ≤ c.S ∧ ProverX64V3Clmul.KeccakGkr.Prove.Entry c ∧
      c.X.T = 2 ∧ PoolReady c.σ 2 c.X.p c.X.wp cell ⟨c.X.tbs, off, c.lines⟩ c.m0.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hb := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := gkr_placed hb.list 58 rfl
  obtain ⟨kv, hv⟩ := placed_at hb.list 12 (b := 9) rfl rfl
  obtain ⟨kd, hd⟩ := placed_at hb.list 12 (b := 2) rfl rfl
  have hc := keccak_call_two (B := States.libBudget) (S := 0x40000) hostFacts2 ProverAsm.Witness.ColdFill.threads2 (by decide) (by decide)
  exact ⟨k, kv, kd, _, _, _, _, _, _, hk, hv, hd, hb.contracts, (show 1312 + ProverAsm.Transcript.X64Tier.SampleVec.frameSize ≤ 0x40000 by decide), (show ProverAsm.Statement.TranscriptTier.duplexStack + ProverAsm.Transcript.X64Tier.SampleVec.frameSize ≤ 0x40000 by decide), hc.pre, rfl, hc.ready⟩

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.segment_draws_met
#guard_axioms ProverAsm.Witness.KeccakTwo.keccak_reduction_met
