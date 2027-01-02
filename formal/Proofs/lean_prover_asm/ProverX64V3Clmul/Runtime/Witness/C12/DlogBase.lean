import ProverX64V3Clmul.Runtime.Witness.Joint.GotPre
import ProverX64V3Clmul.Runtime.Witness.Joint.LibBase
import ProverX64V3Clmul.Runtime.Witness.Joint.Dlog
import ProverAsm.Heavy

/-!
# C12.06 (`retainedDlogTableAcrossLate`) on the base state

`retainedDlogTable_base`: all premises of the row's statement hold at once on the base state (`LibBase`: a pool of two threads, a live block, owned bytes). `TABLE` is loaded and not built, so
with `T = 2` its bytes are neither a byte that the late worker's start writes or a thread's record (`LateFree`, for the workers' array at `0x10000310`) nor the runtime's; the empty late activity relates the
state to itself (`Late.refl`), and the row's theorem applies. With `σ' = σ` the conclusion is the first premise: this shows that the premises do not contradict each other with two threads, no more.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End wE tbE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverX64V3Clmul.Hints (DlogTableAt TableMem tableLabel tableBytes)
open ProverX64V3Clmul.Runtime.Witness.Joint

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- A byte of `TABLE` is in its window, in the windows' range. -/
theorem table_win {q : BitVec 64} (hq : TableMem none q) : Win tableLabel q ∧ q.toNat < 0x5000000 := by
  have ht : ((tableLabel, tableBytes) : Label × Nat) ∈ proveImageAll.statics := ready_listed.2.2.2.2.1
  have hq : InRange (addrOf tableLabel) tableBytes q := by
    rcases hq with h | ⟨_, h, -⟩
    · exact h
    · exact absurd h (by simp)
  have hw := win_of0 factsS (static_labels ht) (by decide) hq
  exact ⟨hw, (win_low factsS hw).2⟩

/-- `TABLE`'s bytes are neither `LateFree` with two threads nor the runtime's. -/
theorem table_off_two [End] {q : BitVec 64} (hq : TableMem none q) : ¬ LateFree sT wE 2 sT.tls q ∧ ¬ sT.own q := by
  obtain ⟨hw, hlt⟩ := table_win hq
  have hbusy : ∀ s ∈ busyStatics, s.1 ≠ tableLabel := by decide +kernel
  refine ⟨?_, fun ho => ?_⟩
  · rintro (h | ⟨i, hi0, hi1, h⟩)
    · exact busy_win hbusy hw hlt (late_busy factsS threadsS h)
    · have h1 := rgN (A := 0x10000310 + 24 * i) (n := 24) (by
        rw [show (0x10000310 + 24 * i : Nat) = (0x10000310 + 24 * i : Nat) from rfl]
        simpa [wE, workerBytes, BitVec.ofNat_add, BitVec.ofNat_mul] using h) (by omega)
      omega
  · have := (own_at ho).1
    omega

/-- **C12.06 on the base state**: the row's premises hold together with two threads, and its conclusion follows. -/
theorem retainedDlogTable_base [End] : ∃ m : MachineData, LibBase m ∧ DlogTableAt sT m.dmem none ∧
    (∀ q, TableMem none q → ¬ LateFree sT wE 2 sT.tls q ∧ ¬ sT.own q) ∧
    Late (wrt 64) 2 wE sT.tls sT m.dmem sT m.dmem ∧ DlogTableAt sT m.dmem none := by
  have hD : Data ([] : List ProverAsm.Witness.Commit.Ent) := no_data
  let m := mArg 0 0 0
  have hL : LibBase m := libBase_of hD rfl
  have hW : DlogTableAt σ0 mJ.dmem none := dlogTable_first (EntryProve.loaded factsS)
  have ht : DlogTableAt sT m.dmem none := by
    have hs : ((tableLabel, tableBytes) : Label × Nat) ∈ proveImageAll.statics := ready_listed.2.2.2.2.1
    have hag : ∀ q, InRange (addrOf tableLabel) tableBytes q → m.dmem.get? q = mJ.dmem.get? q := fun q hq => by
      have hr := WarmProve.static_rg factsS hs hq
      have h2 := (win_low factsS (win_of0 factsS (static_labels hs) (by decide) hq)).2
      show (dT slotOf (startOf cellsAt) []).get? q = (EntryProve.dP slotOf (startOf cellsAt)).get? q
      rw [dT_off hD (by unfold Area; omega) (by omega) (by omega)]
      exact WarmProve.dW_static factsS hs (by decide +kernel) (by decide +kernel) hq
    obtain ⟨h1, h2, -, h4, h5⟩ := hW
    refine ⟨fun i hi => ?_, h2, fun p ⟨r, hr, hp⟩ ho => ?_, h4, ?_⟩
    · have := h1 i hi
      rwa [← hag _ (ProverAsm.Runtime.inRange_add hi)] at this
    · rw [List.mem_singleton.mp hr] at hp
      have := (own_at ho).1
      have := (WarmProve.static_rg factsS hs hp).2
      have := (win_low factsS (win_of0 factsS (static_labels hs) (by decide) hp)).2
      omega
    · exact h5.of_agree fun i hi => by
        refine hag _ ?_
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact ProverAsm.Runtime.inRange_add (by unfold ProverX64V3Clmul.Hints.onceOff ProverX64V3Clmul.Hints.tableBytes; omega)
  have hl : Late (wrt 64) 2 wE sT.tls sT m.dmem sT m.dmem := Late.refl hL.rt
  exact ⟨m, hL, ht, fun _ => table_off_two, hl,
    Deployment.C12.Target.retainedDlogTableAcrossLate_holds (wrt 64) 2 wE sT sT m m none ht (fun _ => table_off_two) hl⟩

#guard_axioms table_off_two
#guard_axioms retainedDlogTable_base

end ProverX64V3Clmul.Runtime.Witness.C12
