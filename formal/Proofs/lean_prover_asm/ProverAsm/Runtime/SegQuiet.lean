module

public import ProverAsm.Runtime.OnceOwner
public import ProverAsm.Runtime.Mono
public import Elf.X64.Sym.Cfg.Acc
import ProverAsm.Heavy

/-!
# A segment that does not use the runtime's memory, as a run of the program alone

`SegStepIn` takes a call of `memcpy`, `memmove`, `memset` or `bcmp` as one step. The contract of a sink (`SinkSpec`) is
of plain runs (`step1`), where the library's code runs. `segQuiet_step1` changes the first into the second, from the
contracts of these four functions (`MemSpecs`), for a runtime from whose states no call of `calloc` or `Once::call` may
start (`pre` is false). Then a run writes only its set `Wr`.

`BcmpSpec` does not say that `bcmp` returns with the direction flag clear, but `MemCallIn` tells the caller so. Thus
`MemSpecs` asks for the flag in its field `cmp`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The contracts of the C library's memory functions**, with `B` bytes of stack. The contract of `bcmp` has the
direction flag too, at its entry and at its return. -/
structure MemSpecs [Host] (B : Nat) : Prop where
  copy : MemcpySpec B
  move : MemmoveSpec B
  fill : MemsetSpec B
  cmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre B m ∧ m.df = false) fun m m' ↦ BcmpPost B m m' ∧ m'.df = false

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P : MachineState → Prop}

/-- The contract of `bcmp` with a larger stack. -/
theorem MemSpecs.cmp_up {B S : Nat} (hM : MemSpecs B) (hle : B ≤ S) :
    Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre S m ∧ m.df = false) fun m m' ↦ BcmpPost S m m' ∧ m'.df = false :=
  Spec.weaken hM.cmp (fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨StackOk.down h1 hle, h2⟩, h3⟩)
    fun _ _ hm ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨⟨h1, SameOutside.mono h2 fun _ ↦ scratch_mono' hm.1.1 hle, h3⟩, h4⟩

/-- **A call of a memory function, as the run of its code**, from its contract. -/
theorem memCall_step1 (hM : MemSpecs rt.budget) (h : MemCallIn rt Rd Wr st P) :
    Eventually (step1 Host.exe) (fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr) st := by
  obtain ⟨m, pc⟩ := st
  rcases h with ⟨S, hb, h1, h2, h3, h4, -, h6, h7⟩ | ⟨S, hb, h1, h2, h3, -, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, -, h6, h7⟩ | ⟨S, hb, h1, h2, h3, -, h5, h6⟩
  · change pc = _ at h1
    subst h1
    exact (hM.copy.up hb m ⟨h2, h3, h4⟩).monoR fun s' hr ↦
      ⟨h7 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩
  · change pc = _ at h1
    subst h1
    exact (hM.move.up hb m ⟨h2, h3⟩).monoR fun s' hr ↦
      ⟨h6 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h5⟩
  · change pc = _ at h1
    subst h1
    exact (hM.fill.up hb m ⟨h2, h3, h4⟩).monoR fun s' hr ↦
      ⟨h7 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩
  · change pc = _ at h1
    subst h1
    exact (hM.cmp_up hb m ⟨h2, h3⟩).monoR fun s' hr ↦
      ⟨h6 s' hr, fun q hq ↦ hr.2.2.1.2.1 q fun hs ↦ hq (h5 q hs)⟩

/-- **A run of a segment in which no step uses the runtime's memory is a run of the program**, and it writes only the
segment's set. -/
theorem segQuiet_step1 (hM : MemSpecs rt.budget)
    (h : Eventually (SegStepIn Host.exe { rt with pre := fun _ ↦ False } Rd Wr) P st) :
    Eventually (step1 Host.exe) (fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr) st := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    have hn : ∀ s1, mid s1 ∧ SameOutside s.data.dmem s1.data.dmem Wr →
        Eventually (step1 Host.exe) (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) s1 := fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun _ ⟨hp, hs2⟩ ↦ ⟨hp, fun q hq ↦ (hs2 q hq).trans (hs q hq)⟩
    rcases h with (h | h | ⟨_, _, ⟨_, hσ⟩, _⟩) | ⟨_, _, _, _, _, _, _, ⟨hσ, _⟩, _⟩
    · exact .step _ _ (Kraken.Effects.AllAcc.all (step1Acc_iff.mpr (step1In_writes h))) hn
    · exact (memCall_step1 (rt := { rt with pre := fun _ ↦ False }) hM h).bindR hn
    · exact (show False from hσ).elim
    · exact (show False from hσ).elim

end

end

#guard_axioms segQuiet_step1

end ProverAsm.Runtime
