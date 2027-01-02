import ProverX64V3Clmul.Runtime.Witness.Joint.RandomState
import ProverAsm.Witness.ColdCall

/-!
# The random keys beside the other premises of a call of Prove, on one host

`ColdCall.cold_premises` has every premise of the end theorems of a call of Prove (`prove_published_of_execute`,
`pool_at_run_masked`) but the random keys' contract `RandomStateMasked`, on `ColdLib.host2` at a first call. The state,
the input and the call's premises are witnessed on that host alone; `Place.Stand.hostS`, where
`randomStateMasked_stand` holds, has no state at a call. So the keys' contract is proved here on `host2` too, by the same
route as on `hostS` (`randomStateMasked_of`): the placed `RandomState::new` and its callees, the witness's functions for
the random keys and the model library's `syscall`, which returns the count asked.

- `randomStateMasked_cold`: `RandomStateMasked (wrt B) S` on `host2`, at each stack of at least `B + 848` bytes.
- `cold_keys`: the premises of `cold_premises` and `RandomStateMasked` at the call's stack, all at once.

**What this shows** is what `cold_premises` shows (its module's text): one state of a first call on a model library,
whose `TOPOLOGY` setup stops when fresh; and the keys' contract does not exclude it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Shim.StartK
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness ProverAsm.Witness.Place.All ProverAsm.Witness.LibHost ProverAsm.Witness.ColdLib
open ProverAsm.Witness.EntryProve ProverAsm.Witness.CallHost ProverAsm.Witness.ColdCall
open ProverAsm.Witness.EntryLoaded (argR wInput)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`RandomState::new` and its callees are placed on `host2`.** -/
theorem randomPlaced2 : RandomPlaced where
  new := placed2 (f := Place.Isa1.fRandomRandomState)
    (in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[32]? = some Place.Isa1.fRandomRandomState from rfl)))
  leaf := placed2 (f := Place.Isa1.fLinuxHashmapRandomKeys)
    (in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[25]? = some Place.Isa1.fLinuxHashmapRandomKeys from rfl)))
  error := placed2 (f := Place.Isa1.fErrorError)
    (in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[3]? = some Place.Isa1.fErrorError from rfl)))
  device := placed2 (f := Place.Runtime1.fDeviceInit)
    (in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[10]? = some Place.Runtime1.fDeviceInit from rfl)))
  openC := placed2 (f := Place.Runtime1.fFileOpenC)
    (in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[14]? = some Place.Runtime1.fFileOpenC from rfl)))
  interrupted := placed2 (f := Place.Runtime1.fIsInterrupted)
    (in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[38]? = some Place.Runtime1.fIsInterrupted from rfl)))
  once := onceCall_in

/-- The model library's `syscall` is placed on `host2`. -/
theorem syscall2 : ∃ k, NativeRustcX64.Placed syscallCode k :=
  lib2_part (infix_left (infix_left (in_libc (i := 16) (b := syscallCode) rfl)))

/-- The witness's four functions for the random keys are placed on `host2`. -/
theorem entropy2 : ∃ k, NativeRustcX64.Placed entropyCode k := more_in (infix_right (infix_left (self_infix _)))

/-- **`RandomStateMasked` on `host2`**, for the witness's runtime and thread block, at each stack of at least `B + 848`
bytes, with the runtime's contracts at `B` bytes. -/
theorem randomStateMasked_cold {B S Sw off : Nat} (hS : B + 848 ≤ S)
    (hC : RuntimeContracts (wrt B) (wrt B).budget Sw tbP (tbP + addrOf workerIdDtpoffLabel) off)
    {SM : BitVec 64 → Prop} : RandomStateMasked (wrt B) S SM tbP := by
  obtain ⟨_, he⟩ := entropy2
  obtain ⟨_, hsy⟩ := syscall2
  have hs := syscall_spec (rt := wrt B) dfKept2 hsy B bumpW
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩, -⟩ := hC
  exact randomStateMasked_of randomPlaced2 (hrkLibc_of dfKept2 he (ownsBump_wrt B) B hs) no_refused no_open_failed
    no_read_failed htls hplt hS (by show B + 16 ≤ S; omega)

/-- **All premises of the end theorems of a call of Prove hold together on `host2`, the random keys among them**: those
of `cold_premises` and `RandomStateMasked` at the call's stack less `start`'s frame. -/
theorem cold_keys {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw cd, ColdPremises b wInput R M tbP (tbP + addrOf workerIdDtpoffLabel)
    (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw cd none ∧
    RandomStateMasked b.rt (b.S - fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tbP)) tbP ∧
    PoolUninit b.m0.dmem ∧ b.rt.budget = Sl + 1312 ∧ b.m0.fsBase = Host.tp := by
  obtain ⟨_, Sc, B, Sw, -, hB, hSw, -, hR, -⟩ :=
    cold_holds (Sl := Sl) (lib := 0) (by omega) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := prove2
  obtain ⟨cd, hcd⟩ := execution2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨hI, hO, hM⟩ := premisesF (B := B) hostFacts2 hX hk
  refine ⟨bF k B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), _, _, Sw, cd, ⟨list2, more2, hk, hcd,
    build_run_link hostFacts2 windows2, layout_secs hostFacts2, exec_link windows2, hO, tables_pos windows2, hR, .of_contracts dfKept2 hR,
    getenv2 _ _, ?_, hSw, hI, hM, CallInput.valid_input, CallInput.rate_ok, CallInput.executes⟩,
    randomStateMasked_cold (show B + 848 ≤ 130160 - 976 by omega) hR, ?_, hB, rfl⟩
  · show max (B + 128448) (2 * B + 9936) ≤ 130160
    omega
  · exact (firstF hostFacts2 hX).once (poolLabel, 8) (by decide +kernel)

#guard_axioms randomStateMasked_cold
#guard_axioms cold_keys

end ProverX64V3Clmul.Runtime.Witness.Joint
