module

public import ProverX64V3Clmul.Runtime.Ghost.Heap
public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# A claim's stop after a failed call, in the machine (x86-64)

A claim's ghost run ends at the return of a call that failed (`FailAt`), and its code alone goes on to the call's named exit. `FailAt.lift` is that run in the machine, within the
claim's bytes, so the claim stops there (`ClaimNull`). `AllocGo.ends` puts it at the end of the claim's walk.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **A confined run from the other memory.** -/
theorem eventually_ghost {exe : Executable} {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd₀ Wr₀ exe) P s) : ∀ d₂, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ s.data.dmem d₂ → Eventually (step1Acc Rd Wr exe)
      (fun st ↦ ∃ d₁, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ st.data.dmem ∧ P ⟨{ st.data with dmem := d₁ }, st.pc⟩) ⟨{ s.data with dmem := d₂ }, s.pc⟩ := by
  induction h with
  | done s hq => exact fun d₂ hf ↦ .done _ ⟨s.data.dmem, hf, hq⟩
  | step s mid hs _ ih => exact fun d₂ hf ↦ .step _ _ (step1Acc_ghost hf hs) fun s' ⟨d₁, hf', hm⟩ ↦ ih _ hm s'.data.dmem hf'

variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

/-- **The stop after a failed call**, in the machine: from a state that the ghost run's state at the failed call's return stands for, the code alone runs to the
call's exit, within the claim's bytes. `hx`: the exit reads the program counter and the registers; `hE`: it has the cause. -/
theorem FailAt.lift {calls : List LibSite} {s : LibSite} (hs : s ∈ calls) {g st : MachineState} {bs : List (BitVec 64 × Nat)}
    (hsim : Sim S tb R W (fun _ ↦ False) m g st (bs ++ [])) (h : FailAt (claimCfg rt S tb R W m) s g)
    (hx : ∀ (st : MachineState) (d : DataMem), s.exit ⟨{ st.data with dmem := d }, st.pc⟩ → s.exit st) (hE : ∀ st, s.exit st → Host.refuses) :
    Eventually (RunStepIn Host.exe rt.loose (AllocRd S (fun q ↦ R q ∨ InWords [] q) W m bs) (AllocWr S W m bs)) (ClaimNull calls) st := by
  obtain ⟨gd, gpc⟩ := g
  obtain ⟨sd, spc⟩ := st
  have hd := hsim.data
  have hp := hsim.pc
  dsimp only at hd hp
  subst hp
  generalize sd.dmem = d at hd
  subst hd
  have hrun := eventually_ghost h.run d hsim.pair
  have := (eventually_reachesAcc (hrun.monoR fun st ⟨_, _, h⟩ ↦ hx st _ h)).monoR fun st' ⟨he, hr⟩ ↦
    (⟨s, hs, ⟨{ gd with dmem := d }, spc⟩, h.pc, h.fails, hr, he, hE st' he⟩ : ClaimNull calls st')
  exact Eventually.of_imp (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) this

/-- **The end of a walk goes on** to a stop or to another end. -/
theorem AllocGo.ends {stop : MachineState → Prop} {End End' : List (BitVec 64 × Nat) → MachineState → Prop}
    (hE : ∀ bs st, End bs st → Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs)) (fun st1 ↦ stop st1 ∨
      Ran S W m bs st.data.dmem st1.data.dmem ∧ End' bs st1) st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k bs st → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End' k bs st
  | 0, bs, st, h => by
    rw [AllocGo] at *
    refine Eventually.bindR h fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hr, h1⟩
    · exact .done _ (.inl h1)
    · exact (hE bs st1 h1).monoR fun _ h2 ↦ h2.imp_right fun h2 ↦ ⟨hr.trans h2.1, h2.2⟩
  | k + 1, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦ ⟨trivial, AllocGo.ends hE k bs' st' h3.2⟩)

end

end ProverAsm.Runtime
