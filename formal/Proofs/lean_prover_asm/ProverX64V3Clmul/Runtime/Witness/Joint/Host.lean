import ProverAsm.Witness.Place.Stand
import ProverAsm.Witness.Place.Lists
import ProverAsm.Witness.CallState
import ProverAsm.Transcript.X64Tier.Grind.DispatchSite
import ProverAsm.Heavy

/-!
# One host on which the runtime's premises hold together

`Place.Stand.hostS` places every pinned function but the pool's `drain` and the setups of `TOPOLOGY` and `POOL`, whose
labels carry the witness library's stand-ins, and `RuntimeContracts` holds there (`stand_contracts`). Here the two
facts of the linked image that the target statements take besides it hold there too:

- `statics_got`: `StaticsGot`, the statics of a dispatch off the runtime's GOT slots. The statics are in their windows
  from `0x1000000`, the slots below `4744`.
- `inTask_ro`: the dispatcher's `IN_TASK` byte, in the thread block at `0x30000000`, is none of the words only the
  threads' code reads (`ThreadRo`), which are below `0x5000000`.

`joint`: `RuntimeContracts`, the placements of the functions the target rows name, `StaticsGot` and `¬ ThreadRo` of
`IN_TASK`, all at once on `hostS`. The other files of this folder instantiate each target row on this host.

**The stand-ins are not the pinned functions** (`Place/Stand.lean`): the host's `drain` runs every task on the
caller's thread, and its two setups stop. A witness here shows that the premises do not contradict each other.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.LibHost ProverAsm.Witness.ImageWindows ProverAsm.Witness.CallLabels
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The placements -/

/-- A pinned function of `functions` outside the three stand-ins is placed. -/
private theorem placed_of {f : Fn} (hf : f ∈ functions) (hn : f.sym ∉ standLabels) : ∃ k, Placed f.code k :=
  placedS hf hn

theorem placed_whir : ∃ k, Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k :=
  placed_of (f := Place.Whir4.fWhirRecursiveProverWithPreparedBasis) (Place.Lists.in_Whir4 (List.mem_of_getElem?
    (show Place.Whir4.fns[0]? = some Place.Whir4.fWhirRecursiveProverWithPreparedBasis from rfl))) (by decide +kernel)

theorem placed_grind : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k :=
  placed_of (f := Place.Transcript1.fProverStateGrind) (Place.Lists.in_Transcript1 (List.mem_of_getElem?
    (show Place.Transcript1.fns[7]? = some Place.Transcript1.fProverStateGrind from rfl))) (by decide +kernel)

theorem placed_closure0 : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code k :=
  placed_of (f := Place.Transcript1.fFiatShamirProverFiatShamirStateClosure0) (Place.Lists.in_Transcript1
    (List.mem_of_getElem? (show Place.Transcript1.fns[0]? =
      some Place.Transcript1.fFiatShamirProverFiatShamirStateClosure0 from rfl))) (by decide +kernel)

theorem placed_eqEval : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearEqEval.code k :=
  placed_of (f := Place.Field1.fMultilinearEqEval) (Place.Lists.in_Field1 (List.mem_of_getElem?
    (show Place.Field1.fns[23]? = some Place.Field1.fMultilinearEqEval from rfl))) (by decide +kernel)

theorem placed_powers : ∃ k, Placed ProverX64V3Clmul.Field.FieldPowers.code k :=
  placed_of (f := Place.Field1.fFieldPowers) (Place.Lists.in_Field1 (List.mem_of_getElem?
    (show Place.Field1.fns[4]? = some Place.Field1.fFieldPowers from rfl))) (by decide +kernel)

/-! ## The two facts of the linked image -/

/-- A byte of a static of Prove's image, `n` bytes from its label, is in the windows, from `0x1000000`. -/
private theorem static_low {s : Label × Nat} (hs : s ∈ proveImageAll.statics) {n : Nat} (hn : n ≤ 0x4000)
    {q : BitVec 64} (h : InRange (addrOf s.1) n q) : 0x1000000 ≤ q.toNat := by
  obtain ⟨e, h1, h2, -⟩ := WarmProve.static_at factsS hs
  rw [e] at h
  have := rgN h (by omega)
  omega

/-- **`StaticsGot` holds on the host**: `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT` and the statics a worker's start
writes are in their windows, the runtime's GOT slots below `4744`. -/
theorem statics_got : ProverAsm.Transcript.X64Tier.Grind.StaticsGot := by
  intro q hq l hl i hi hin
  have hq' : 0x1000000 ≤ q.toNat := by
    rcases hq with (h | h | h) | ⟨s, hs, h⟩
    · exact static_low (TwoState.busy_labels _ TwoState.dispatch_mem.1) (by decide) h
    · exact static_low (TwoState.busy_labels _ TwoState.dispatch_mem.2.1) (by decide) h
    · exact static_low (TwoState.busy_labels _ TwoState.dispatch_mem.2.2) (by decide) h
    · exact static_low (WarmProve.start_statics s hs) (WarmProve.static_at factsS (WarmProve.start_statics s hs)).2.2.2 h
  obtain ⟨e, -, h2⟩ := factsS.slot l (List.mem_append_right _ hl)
  have hp : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
    rw [e, EntryLoaded.nat_add (by omega)]
    omega
  have := congrArg BitVec.toNat (BarFix.one hin)
  omega

/-- **The dispatcher's `IN_TASK` byte is none of the words only the threads' code reads.** -/
theorem inTask_ro : ¬ ThreadRo (EntryProve.tbP + addrOf inTaskDtpoffLabel) := fun h => by
  obtain ⟨e, hc⟩ := threadsS.addr _ WarmProve.inTask_mem
  have hit : (EntryProve.tbP + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + startOf cellsAt inTaskDtpoffLabel := by
    dsimp only at e hc
    have h0 : tlsBase = 0x30000000 := rfl
    rw [e, EntryLoaded.nat_add (by omega), h0]
  rcases TwoState.ro_at factsS h with h1 | ⟨l, -, hw⟩
  · omega
  · have := TwoState.win_low factsS hw
    omega

/-! ## All together -/

/-- **The joint premises hold on one host**: the runtime's contracts for a stack of `S` bytes over the runtime's `B`
and every stack `Sw` of the workers, the placements of the functions the target rows name, `StaticsGot`, and
`IN_TASK` outside `ThreadRo`. -/
theorem joint {B S : Nat} (hB : B ≤ S) (Sw : Nat) :
    RuntimeContracts (wrt B) S Sw EntryProve.tbP WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧
    (∃ k, Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.MultilinearEqEval.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.MultilinearMleEval.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.FieldPowers.code k) ∧
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot ∧ ¬ ThreadRo (EntryProve.tbP + addrOf inTaskDtpoffLabel) :=
  ⟨stand_contracts hB Sw, placed_whir, placed_grind, placedS_Transcript_FiatShamirStateDuplex,
    placedS_Keccak_LanesFirstNonce, placed_closure0, placedS_Runtime_ReserveFiatShamir,
    placedS_Runtime_FinishGrowFiatShamir, placed_eqEval, placedS_Field_MultilinearFillEqDoubling,
    placedS_Field_MultilinearMleEval, placed_powers, statics_got, inTask_ro⟩

#guard_axioms statics_got
#guard_axioms inTask_ro
#guard_axioms joint

end ProverX64V3Clmul.Runtime.Witness.Joint
