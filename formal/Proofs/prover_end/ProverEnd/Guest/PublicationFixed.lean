import ProverX64V3Clmul.Shim.P08.PublicationFixed
import ProverEnd.Guest.PublicationPinned
import ProverAsm.Heavy

/-!
# The publication for the pinned guest, with the serial run's page count (x86-64)

**`p08_fixed_guest`**: `P08Fixed` for this fork's pinned aggregation guest with its hint table, where the run in memory has the page count of the serial run (`PagesExact`), as in the fixed form of the text. For another program `P08Fixed` allows one page more.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverAsm.Statement (Input)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.ExecOnce (PagesExact)

set_option linter.concreteInstances false in
/-- **The publication for the pinned guest**: for each call of `cpu::prove` that meets `FirstPremises`, 23, 69 and 118 or 112 are reached with the words of the text, each for the first time, with the serial run's page count.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p08_fixed_guest [Host] {kp ke kl S Sl Sb Sc Sw : Nat} {rt : Runtime} {σ : RtState} {At : Attrs} {Ks : PthreadKeys} {tb : BitVec 64} {off : Nat} {W : MachineState → Prop} {H : BitVec 64 → Prop} {x : Input} {program : Program} {bl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {m : MachineData}
    (hprog : x.prog = LeanVM.Guest.guestProgram) (hhints : x.adv.hints = LeanVM.Guest.Data.adviceHints)
    (L : LibraryPassesNoExit (exitAddrs kp ke (retOf m)) rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset (exitAddrs kp ke (retOf m)) rt Sb) (T : ThreadsPassNoExit (exitAddrs kp ke (retOf m)) rt Sc Sw Ks tb off W)
    (_hrule : CallRule m)
    (P : FirstPremises kp ke kl S Sl Sw rt σ tb off H x program bl y es m) : FirstPublication PagesExact kp ke Sl rt σ tb off kl W x program bl y es m := by
  obtain ⟨_, hser⟩ := P.completed.serial
  exact publication_first (fun h ↦ Nat.le_of_eq (Eq.symm h)) L V T P (Execute.ExecOnce.pagesExact_each P.valid P.made hser (ProverEnd.Guest.guest_grows ProverEnd.Guest.reachesCall P.valid P.made hprog hhints hser))

end Frozen.P08

#guard_axioms Frozen.P08.p08_fixed_guest
