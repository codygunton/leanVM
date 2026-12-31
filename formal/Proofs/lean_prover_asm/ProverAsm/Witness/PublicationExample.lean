import ProverX64V3Clmul.Shim.P08.PublicationFirst
import ProverAsm.Witness.CallerCall
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Runtime.LibcWitness.Threads.Cold
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Heavy

/-!
# The facts of the publication's call hold together at one state (x86-64)

**`first_premises_example`**: one host, one state of the runtime and one memory with all of `FirstPremises`, under one premise, `LabelsAlone stopLabels`. So these facts do not exclude each other. At the same host **`runtime_at_places`**: the runtime has all its contracts with data at the return address and at the five places of the text.

**What is not shown**:

- **`LabelsAlone stopLabels`**: most of the stop entries are functions of the panic runtime that the model host does not have, and Kraken leaves the address of an absent label open. The same is so for a real file that lacks one of them.
- **`LibraryPassesNoExit` and `ThreadsPassNoExit`** as a whole. For the places of the text the runtime's contracts, which these two are there to give, hold. For the stop entries nothing is shown: one reason is above, and the model library has a body for `abort`, while its theorems ask for all of its code. The files that the kernel
  serves to `TOPOLOGY`'s setup have no model.

These are limits of the model, and no sign that a premise is false.

**It shows consistency only, and says nothing of a real process.**

- The host is `ColdLib.host2`: all pinned functions, with a model library. The state and the program are those of `ProverAsm/Witness/CallerCall.lean`.
- The program has one instruction. It is not the pinned guest.
- The pool is set up, so `SetupSystem` is not asked. No state with a pool that is not set up is shown.
- The return address is where the host has no code. The call is no call of Prove.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.PoolInit ProverAsm.Runtime.Spawn
open ProverAsm.Contract.Prove (SerialRun)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimShape)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.SeqHost ProverAsm.Witness.LibHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.CallLabels
open ProverAsm.Witness.Place.All (codes functions)
open ProverX64V3Clmul.DispKit (InBody siteOk off_site offOk_mk stopLabels)

private theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have h := congrArg (fun x : Int64 ↦ x.toBitVec.toNat) h
  simpa only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

private theorem host_size : bytes (placeProg codes callLabels ++ lib2) < 2 ^ 64 := lib_lt (Nat.le_trans (joined_bytes codes) Place.All.size_ok) Place.All.few_ok lib2_size

/-! ## The host with data at the exits -/

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The return address of the state, `0x600000`: between the functions and the data, where no directive begins. -/
abbrev retAddr : Int64 := Int64.ofNat 0x600000

private theorem codes_low : (codes.map (·.size)).sum < 0x600000 := by decide +kernel

/-- **No directive with bytes is at the return address.** -/
private theorem off_ret (F : List Directive) (k : Nat) : ¬ InBody k F.length retAddr := fun ⟨j, _, _, e⟩ ↦ by
  have e : retAddr = Host.addrOf (k + j) := e
  rw [show Host.addrOf (k + j) = _ from seq_addr (hb := host_size) (k + j)] at e
  have e := ofNat_inj (by decide) (Nat.lt_of_le_of_lt (bytes_take _ _) host_size) e
  have h1 := joined_bytes codes
  have h2 := codes_low
  have hm : placeProg codes callLabels ++ lib2 = joined codes ++ (.nops (PlaceHost.dataAt - bytes (joined codes)) :: (windows [] callLabels ++ lib2)) := by simp [placeProg]
  rw [hm] at e
  rcases Nat.lt_or_ge (joined codes).length (k + j) with h | h
  · obtain ⟨n, hn⟩ : ∃ n, k + j = (joined codes).length + (n + 1) := ⟨k + j - (joined codes).length - 1, by omega⟩
    rw [hn, List.take_length_add_append, bytes_append, List.take_succ_cons] at e
    have h3 : bytes (.nops (PlaceHost.dataAt - bytes (joined codes)) :: (windows [] callLabels ++ lib2).take n) = (PlaceHost.dataAt - bytes (joined codes)) + bytes ((windows [] callLabels ++ lib2).take n) := List.sum_cons
    have h4 : PlaceHost.dataAt = 0x1000000 := rfl
    omega
  · rw [List.take_append_of_le_length h] at e
    have := bytes_take (joined codes) (k + j)
    omega

variable {kp ke : Nat}

/-- **The places of the text**: the return address and the five places in `cpu::prove` and `prove_execution`. `exitAddrs` has the stop entries too. -/
def textPlaces [Host] (kp ke : Nat) (r : Int64) : List Int64 := [r, Host.addrOf (kp + 23), Host.addrOf (kp + 67), Host.addrOf (ke + 69), Host.addrOf (ke + 112), Host.addrOf (ke + 118)]

/-- The function begins with a label, and has none of the labels of the two functions with places of the text. -/
private def beside (F : List Directive) : Bool := apart F Prove.CpuProve.code && apart F Prove.CpuProveExecution.code

private theorem sites : (siteOk Prove.CpuProve.code 23 && siteOk Prove.CpuProve.code 67 && siteOk Prove.CpuProveExecution.code 69 && siteOk Prove.CpuProveExecution.code 112 && siteOk Prove.CpuProveExecution.code 118) = true := by heavy_decide

/-- Such a function is placed at the host with data at these places too. -/
private theorem place_off (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) {F : List Directive} (h : beside F = true) {k : Nat} (hF : Placed F k) : @Placed (exitHost (textPlaces kp ke retAddr)) F k := by
  refine Clear.placed (Fs := [F]) (fun G hG k hk a ha hb ↦ ?_) List.mem_cons_self hF
  obtain rfl := List.mem_singleton.1 hG
  have S := sites
  simp only [beside, Bool.and_eq_true] at h S
  obtain ⟨a1, a2⟩ := h
  obtain ⟨⟨⟨⟨s23, s67⟩, s69⟩, s112⟩, s118⟩ := S
  simp only [textPlaces, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact off_ret G k hb
  · exact off_site (offOk_mk a1 s23 (Nat.le_refl _)) hk hp hb
  · exact off_site (offOk_mk a1 s67 (Nat.le_refl _)) hk hp hb
  · exact off_site (offOk_mk a2 s69 (Nat.le_refl _)) hk he hb
  · exact off_site (offOk_mk a2 s112 (Nat.le_refl _)) hk he hb
  · exact off_site (offOk_mk a2 s118 (Nat.le_refl _)) hk he hb

/-- The code of the model library, of `drain` and of the two setups. -/
private def coldBodies : List (List Directive) :=
  [Pool.ParallelPoolClosure02.code, Pool.ParallelPoolClosure0.code, Isa.OnceCall.code, Runtime.ThreadNew.code, Runtime.CStringFromVec.code, Isa.RawVecInnerFinishGrow.code, Runtime.Register.code, Runtime.SpawnHooksDrop.code,
    Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.ReserveAlloc.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code, Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code,
    Runtime.FmtStrCore.code, Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code, Runtime.Getenv0.code, Pool.ParallelDrain.code, Pool.TopologyTopologyClosure0.code, Pool.TopologyTopologyClosure02.code,
    Pool.TopologyPerfCores.code, Runtime.FileOpenC.code, libcOf Place.All.libNames, Common.Memcpy.code, Common.Memset.code, getenvCode, openCode, stopAt "sched_getaffinity",
    attrInitCode, attrStackCode, attrDestroyCode, detachCode, sysconfCode, dlsymCode, minStackCode, createCode,
    stopAt startL, stopAt idsL, stopAt dropL]

private theorem cold_apart : (coldBodies.all beside) = true := by heavy_decide

/-- This code is placed at the host with data at the exits. -/
private theorem cold_off (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) : (∃ k, @ColdPlaced (exitHost (textPlaces kp ke retAddr)) k) ∧ ∃ k, @Placed (exitHost (textPlaces kp ke retAddr)) getenvCode k := by
  have one : ∀ (i : Nat) {F : List Directive} {k : Nat}, coldBodies[i]? = some F → Placed F k → @Placed (exitHost (textPlaces kp ke retAddr)) F k := fun _ _ _ hi hk ↦ place_off hp he (List.all_eq_true.1 cold_apart _ (List.mem_of_getElem? hi)) hk
  have op : ∀ (i : Nat) {F : List Directive}, coldBodies[i]? = some F → (∃ k, Placed F k) → ∃ k, @Placed (exitHost (textPlaces kp ke retAddr)) F k := fun i _ hi ⟨k, hk⟩ ↦ ⟨k, one i hi hk⟩
  obtain ⟨k, hk⟩ := poolSetup_in
  obtain ⟨_, ho⟩ := (op 30 rfl open_in)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := threads2
  obtain ⟨_, hl⟩ := (op 26 rfl libc_in)
  have grow := (op 5 rfl growVec_in)
  have env := (op 29 rfl getenv_in)
  have fmt := @Fmt.FmtPlaced.mk (exitHost (textPlaces kp ke retAddr)) (op 8 rfl formatInner_in) (op 9 rfl fmtWrite_in) (op 10 rfl stringWriteStr_in) (op 11 rfl reserveAlloc_in) grow (op 12 rfl fmtPad_in)
    (op 13 rfl fmtPadIntegral_in) (op 14 rfl fmtWritePrefix_in) (op 15 rfl fmtStrVerifier_in) (op 16 rfl fmtStrCore_in) (op 17 rfl fmtString_in) (op 18 rfl fmtUsize_in) (op 19 rfl fmtU32_in)
  have spawn := @SpawnPlaced.mk (exitHost (textPlaces kp ke retAddr)) (op 3 rfl threadNew_in) (op 4 rfl cStringFromVec_in) grow (op 6 rfl register_in) (op 7 rfl spawnHooksDrop_in)
  have setup := @SetupPlaced.mk (exitHost (textPlaces kp ke retAddr)) k (op 1 rfl poolEntry_in) (op 2 rfl onceCall_in) (@LoopPlaced.mk (exitHost (textPlaces kp ke retAddr)) k (one 0 rfl hk) spawn fmt (op 20 rfl getenv0_in))
  exact ⟨⟨k, @ColdPlaced.mk (exitHost (textPlaces kp ke retAddr)) k setup (op 21 rfl drain_in)
    ⟨op 22 rfl topoEntry_in, op 23 rfl topoSetup_in, op 24 rfl perfCores_in, op 25 rfl fileOpenC_in⟩ ⟨_, _, hl, Place.All.lib_flags⟩
    (op 27 rfl memcpy_in) (op 28 rfl memset_in) env (fun m b h1 h2 ↦ @open64_stops (exitHost (textPlaces kp ke retAddr)) _ ho m b h1 h2) (op 31 rfl affinity_in)
    ⟨op 32 rfl t1, op 33 rfl t2, op 34 rfl t3, op 35 rfl t4, op 36 rfl t5, op 37 rfl t6, op 38 rfl t7, op 39 rfl t8⟩
    (op 40 rfl startStop_in) (op 41 rfl idsStop_in) (op 42 rfl dropStop_in)⟩, env⟩

/-- **The runtime has its contracts with data at the places of the text**, and `DBG_PROF` is not set. -/
theorem runtime_at_places (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (off : Nat) : ∃ Sw, 1312 + 51888 ≤ Sw ∧
    @RuntimeContracts (exitHost (textPlaces kp ke retAddr)) (wrt 1312) 1312 Sw EntryProve.tbP (EntryProve.tbP + addrOf workerIdDtpoffLabel) off ∧ @GetenvDbgProfSpec (exitHost (textPlaces kp ke retAddr)) (wrt 1312) 1312 := by
  obtain ⟨⟨k, C⟩, _, hg⟩ := cold_off hp he
  have e : @instLabelsOfHost (exitHost (textPlaces kp ke retAddr)) = @instLabelsOfHost host2 := mask_inst
  obtain ⟨_, B, Sw, hB, hSw, -, -, hR, -⟩ := @cold_contracts (exitHost (textPlaces kp ke retAddr)) k C (by rw [e]; exact current2) (by rw [e]; exact topology_wrap2) (by rw [e]; exact pool_ne2) 0 0 (by decide) off
  obtain rfl : B = 1312 := hB
  rw [e] at hR
  exact ⟨Sw, hSw, hR, @getenv_anyHost (exitHost (textPlaces kp ke retAddr)) _ hg _ _⟩

private theorem topology_ne2 : addrOf topologyLabel ≠ 0 := by
  rw [show addrOf topologyLabel = _ from lib_data _ _ _ labels2 (by decide +kernel)]
  decide +kernel

/-! ## The state -/

open ProverAsm.Witness.CallerCall ProverAsm.Witness.EntryLoaded ProverAsm.Witness.PlaceCells ProverAsm.Witness.CallerProgram in
/-- The return address of the state. -/
private theorem ret_eq [ProverAsm.Runtime.LibcWitness.Two.End] : retOf (mQ shimWords Place.All.slotOf (startOf Place.All.cellsAt)) = retAddr := by
  have hF := hostFacts2
  refine (retOf_word (x := 0x600000) (wordAt_of_digits (by decide) fun i hi ↦ ?_)).trans rfl
  have e : ((0x40000008 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x40000008 + i := nat_add (A := 0x40000008) (by omega)
  have h1 := (WarmProve.windows_at hF).1
  have h2 := (WarmProve.windows_at hF).2.1
  show (dQ shimWords _ _ _).get? ((0x40000008 : BitVec 64) + BitVec.ofNat 64 i) = _
  rw [dQ_far (.inr (by omega)), LaterCall.dL_high hF (by omega) (by omega), WarmProve.dW_get, e, ite_eq_left (by omega)]
  refine congrArg some ?_
  unfold WarmProve.bytW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold EntryProve.bytP
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold bytE
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold ProverAsm.Runtime.LibcWitness.SetupRun.byt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  interval_cases i <;> rfl

open ProverAsm.Witness.CallerCall ProverAsm.Witness.EntryLoaded ProverAsm.Witness.PlaceCells ProverAsm.Witness.CallerProgram in
/-- **The facts of the call hold together** on the model host, for a program of one instruction and a pool that is set up, if no label but a stop entry is at the address of one. There the runtime has its contracts with data at the places of the text. -/
theorem first_premises_example : ∃ (_ : Host) (kp ke kl S Sl Sw : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : Program) (bl : List HeapBlock)
    (y : WalkState GPow) (es : List Emit) (m : MachineData), (LabelsAlone stopLabels → FirstPremises kp ke kl S Sl Sw rt σ tb off H x program bl y es m) ∧
      @RuntimeContracts (exitHost (textPlaces kp ke (retOf m))) rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off ∧ @GetenvDbgProfSpec (exitHost (textPlaces kp ke (retOf m))) rt rt.budget := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨kp, ke, _, P, -⟩ := call_premises shaped_shim
  obtain ⟨Sw, hSw, L⟩ := runtime_at_places P.prove P.execution (startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain ⟨_, hex⟩ := P.halts
  obtain ⟨m1, y, es, hser, -⟩ := Execute.ExecOnce.serialRun_of_execute P.valid P.made hex
  obtain ⟨kl, hkl⟩ := poolSetup_in
  refine ⟨host2, kp, ke, kl, _, 24528, Sw, _, _, _, _, _, _, _, _, y, es, _, fun hs ↦ {
    file := ⟨P.prove, P.execution, P.list, P.more, P.link, P.secs, hs, hkl, topology_ne2, pool_ne2⟩
    room := ⟨by decide, by decide, by decide, by decide, Nat.le_trans (by decide) hSw⟩
    flag := P.df
    system := fun h ↦ absurd h P.warm
    call := P.call
    back := by
      intro F _ k _ a ha
      obtain rfl := List.mem_singleton.1 ha
      rw [ret_eq]
      exact off_ret F k
    rate := P.rate
    valid := P.valid
    made := P.made
    completed := ⟨hser.frame, by decide +kernel, m1, hser.start, hser.walk, hser.rows⟩
    hints := P.reads }, by
      rw [ret_eq]
      exact L⟩

end Frozen.P08

#guard_axioms Frozen.P08.runtime_at_places
#guard_axioms Frozen.P08.first_premises_example
