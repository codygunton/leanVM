module

public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Runtime.X64.BcmpDf
import ProverAsm.Runtime.LibcWitness.Confine
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.Realize
import ProverAsm.Runtime.SegQuiet
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# The ends of a worker's start (x86-64)

- `WorkerStartSpec.mono`: a start that ends in `E` ends in each larger set.
- `onceFirst_run`: the step `OnceFirstIn` that the start takes for its call of `Once::call` is a run of the machine, by contracts of
  `Contracts` alone: `OnceCallSpec`, with no stop, and those of the functions that its closure may call. So the step asks no more
  trust than `OnceCallIn`, and it brings no stop entry into the ends.

**Open**: `WorkerStartSpec StartRefused` itself. Four of the functions that the start runs are not in `Bridge/`.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {K : PthreadKeys} {E E' : MachineState → Prop} {S Sw off : Nat}

section
variable {X : Type} {tb : BitVec 64} {H : Hand X} {I : OneThread X → OneThread X → Prop}

theorem ThreadSeg.mono (hE : ∀ st, E st → E' st) {F : Reach} {c : OneThread X} {P Q : OneThread X → Prop} (hP : ∀ c, P c → Q c)
    (h : ThreadSeg E rt K tb H I F c P) : ThreadSeg E' rt K tb H I F c Q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.monoR fun s hs ↦ hs.imp (hE s) fun hs ↦ ?_⟩
  have g : ∀ fr s', (∃ σ' ks, SegLeft rt K H c fr s' σ' ks ∧
      ∀ c', I ⟨s', σ', fun q ↦ c.mine q ∧ ¬ fr q, c.aux, ks, fun q ↦ c.wrote q ∨ ((c.st.data.dmem.get? q).isSome ∧ ¬ c.rt.own q ∧
        s'.data.dmem.get? q ≠ c.st.data.dmem.get? q)⟩ c' → P c') → ∃ σ' ks, SegLeft rt K H c fr s' σ' ks ∧
      ∀ c', I ⟨s', σ', fun q ↦ c.mine q ∧ ¬ fr q, c.aux, ks, fun q ↦ c.wrote q ∨ ((c.st.data.dmem.get? q).isSome ∧ ¬ c.rt.own q ∧
        s'.data.dmem.get? q ≠ c.st.data.dmem.get? q)⟩ c' → Q c' :=
    fun fr s' ⟨σ', ks, h1, h2⟩ ↦ ⟨σ', ks, h1, fun c' hc ↦ hP c' (h2 c' hc)⟩
  rcases hs with hs | ⟨a, h1, h2, h3, h4⟩ | ⟨Y, h1, h2, S, σ, f, Rc, Wc, R, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨S, σ, n, e1, e2, e3, e4, e5, e6⟩
  · exact .inl (g _ _ hs)
  · exact .inr (.inl ⟨a, h1, h2, h3, h4.imp (fun h ↦ ⟨h.1, NativeRustcX64.Sym.step1_mono h.2 (g _)⟩)
      (allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (g _) _)⟩)
  · exact .inr (.inr (.inl ⟨Y, h1, h2, S, σ, f, Rc, Wc, R, e1, e2, e3, e4, e5, e6, fun s hs ↦ g _ _ (e7 s hs)⟩))
  · exact .inr (.inr (.inr ⟨S, σ, n, e1, e2, e3, e4, e5, fun s hs ↦ g _ _ (e6 s hs)⟩))

theorem ThreadRun.mono (hE : ∀ st, E st → E' st) {End : OneThread X → Prop} {c : OneThread X}
    (h : ThreadRun E rt K tb H I End c) : ThreadRun E' rt K tb H I End c := by
  induction h with
  | done c h => exact .done _ h
  | step c mid h _ ih =>
    obtain ⟨F, h⟩ := h
    exact .step _ mid ⟨F, h.mono hE fun _ h ↦ h⟩ ih

end

/-- **A start that ends in `E` ends in each larger set.** -/
theorem WorkerStartSpec.mono (hE : ∀ st, E st → E' st) (h : WorkerStartSpec E rt K S Sw off) : WorkerStartSpec E' rt K S Sw off :=
  fun x0 hx tb sp arg σ m h1 h2 ↦ (h x0 hx tb sp arg σ m h1 h2).imp (·.mono hE) (·.mono hE)

/-- **A first call of `Once::call` whose closure returns is a run of the machine to the call's return.** -/
theorem onceFirst_run {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : MachineState → Prop} (hon : ∀ S, OnceCallSpec rt S)
    (hM : MemSpecs rt rt.budget) (hc : CallocSpec rt rt.budget) (h : OnceFirstIn Host.exe rt Rd Wr st post) :
    Eventually (step1 Host.exe) post st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨S, σ, f, Rc, Wc, Q, rfl, ⟨-, hpre⟩, -, -, -, hcl, hpost⟩ := h
  refine (hon S (fun _ ↦ False) σ f (fun m' ↦ m' = m) Q (fun m' hm' m1 hcb ↦ ?_) m ⟨rfl, hpre⟩).mono fun st' h' ↦
    h'.elim (hpost st') fun h' ↦ h'.2.elim
  subst hm'
  have run : ∀ {s : MachineState} {P : MachineState → Prop}, Eventually (step0In Host.exe rt Rc Wc) P s →
      Eventually (step1 Host.exe) P s := fun h ↦ by
    induction h with
    | done s h => exact .done _ h
    | step s mid hs _ ih =>
      rcases hs with hs | hs | ⟨S1, σ1, hb, e1, e2, e3, e4, -, e5⟩
      · exact NativeRustcX64.Eventually.bind (.one (LibcWitness.allIn_all hs)) ih
      · exact (memCall_step1 hM hs).bind fun s h ↦ ih s h.1
      · obtain ⟨d, pc⟩ := s
        obtain rfl : pc = _ := e1
        exact (hc.up hb.1 σ1 d ⟨e2, e3, e4⟩).bind fun s h ↦ ih s (e5 s h)
  exact (run (hcl m1 hcb)).mono fun _ h ↦ .inl h

end

#guard_axioms WorkerStartSpec.mono
#guard_axioms onceFirst_run

end ProverAsm.Runtime.Spawn
