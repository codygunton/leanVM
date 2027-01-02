module

public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
import ProverAsm.Heavy

/-!
# A call's own end, for a stretch that is taken at a host with masked code (x86-64)

A theorem of a stretch that ends at a place inside a function is taken at the host with data at this place. There a callee's contract says that the call returns or comes to an end before the run comes to this place. What an execution `t` of the first host does after this place, the masked host does not say. But the set
of ends of the callee can be made from `t` itself (`OwnEnd`), at the first host and for its whole future: **`callOrStop_own_mask`**. `hF` is of the first host: a call of `t` that never returns comes to an end. So the statement "this call never returns" needs no weaker form for such a stretch.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (runsBy_unmask poolInitEnd_unmask)

public section

/-- From a contract at a host: a set of ends `G` that has each end with its run. `H'` is found from the goal. -/
private theorem ends_to {H' : Host} {Ret E G : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) (fun st ↦ Ret st ∨ E st) s) (hG : ∀ st, E st → RunsBy Host.exe Ret s st → G st) : Eventually (step1 Host.exe) (fun st ↦ Ret st ∨ G st) s :=
  (eventually_runsBy (R := Ret) (fun _ h ↦ .inl h) h).mono fun st ⟨hs, hr⟩ ↦ hs.imp_right fun hE ↦ hG st hE hr

private theorem ends_here {H' : Host} {Ret G : MachineState → Prop} {s : MachineState} (h : G s) : Eventually (step1 Host.exe) (fun st ↦ Ret st ∨ G st) s := .done _ (.inr h)

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {γ : Type _} {t : Nat → MachineState} {e : Int64} {P : γ → MachineData → Prop} {Q : γ → MachineData → MachineData → Prop} {F : Nat → γ → Nat → Prop} {E : MachineState → MachineState → Prop}

/-- **A callee's contract at the masked host, with the ends that `t`, an execution of the first host, itself has.** -/
theorem callOrStop_own_mask (h : ∀ g m, P g m → Eventually (@step1 (H.mask N) (@Host.exe (H.mask N))) (fun st ↦ Returned (Q g) m st ∨ E ⟨m, e⟩ st) ⟨m, e⟩)
    (hF : ∀ p g, Entered t e P p g → (∀ n, p ≤ n → ¬ Returned (Q g) (t p).data (t n)) → ∃ n, p ≤ n ∧ F p g n) (g : γ) (m : MachineData) (hm : P g m) :
    Eventually (@step1 (H.mask N) (@Host.exe (H.mask N))) (fun st ↦ Returned (Q g) m st ∨ OrOff (OwnEnd t e P Q F E) t st) ⟨m, e⟩ := by
  by_cases hon : ∃ p, t p = ⟨m, e⟩
  swap
  · exact ends_here (.inr fun i hi ↦ hon ⟨i, hi⟩)
  obtain ⟨p, hp⟩ := hon
  have hent : Entered t e P p g := by rw [Entered, hp]; exact ⟨rfl, hm⟩
  by_cases hret : ∃ n, p ≤ n ∧ Returned (Q g) (t p).data (t n)
  · -- `t` returns from the call, before the masked place or after it
    obtain ⟨n, h1, h2⟩ := hret
    refine ends_to (h g m hm) fun st hE hr ↦ ?_
    by_cases hq : ∃ i, t i = st
    · exact .inl (.other (by rw [hp]; exact hE) hent h1 h2 (by rw [hp]; exact runsBy_unmask hr))
    · exact .inr fun i hi ↦ hq ⟨i, hi⟩
  · -- it never does: the entry is the end
    have stays : ∀ n, p ≤ n → ¬ Returned (Q g) (t p).data (t n) := fun n h1 h2 ↦ hret ⟨n, h1, h2⟩
    obtain ⟨n, h1, h2⟩ := hF p g hent stays
    exact ends_here (.inl (.own hp hent stays h1 h2))

/-- **`POOL`'s setup at the masked host, with the ends of the calls that `t` makes.** `hdk`: the library at the first host; `h`: the setup's contract at the masked one. -/
theorem poolInit_own_mask {rt : Runtime} {tb : BitVec 64} {off S : Nat} (ht : Trace t) (hb : (t 0).data.fsBase = Host.tp) (hdk : LibDf rt rt.budget tb off) (hS : rt.budget ≤ S) (h : ∀ S, rt.budget ≤ S → @PoolInitEnds (H.mask N) rt S tb off) :
    @PoolInitIn (H.mask N) (OrOff (PoolOwn t rt tb off) t) rt S tb off := by
  have hR : ∀ g : { S : Nat // rt.budget ≤ S } × RtState × Nat, CallOrEnd PoolInitEnd (Kraken.label! poolInitLabel) (PoolInitPre rt g.1.1 g.2.1 g.2.2 tb off)
      (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt g.1.1 off g.2.1 g.2.2 m m' σ' p wp) ∧ m'.df = false) := fun g ↦ (hdk.pool.up g.1.2) g.2.1 g.2.2
  have hM : ∀ (g : { S : Nat // rt.budget ≤ S } × RtState × Nat) m, PoolInitPre rt g.1.1 g.2.1 g.2.2 tb off m → Eventually (@step1 (H.mask N) (@Host.exe (H.mask N)))
      (fun st ↦ Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt g.1.1 off g.2.1 g.2.2 m m' σ' p wp) ∧ m'.df = false) m st ∨ PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st) ⟨m, Kraken.label! poolInitLabel⟩ := fun g m hm ↦ by
    have h1 := h g.1.1 g.1.2 g.2.1 g.2.2
    unfold CallOrEnd at h1
    rw [mask_inst] at h1
    exact ends_to (h1 m (by unfold PoolInitPre at hm ⊢; rw [mask_inst]; exact hm)) fun _ h _ ↦ poolInitEnd_unmask h
  unfold PoolInitIn CallOrStop
  rw [mask_inst]
  exact fun σ T m hm ↦ callOrStop_own_mask hM (fun p g h1 h2 ↦ noReturn_of ht hb hR h1 h2) (⟨S, hS⟩, σ, T) m hm

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.callOrStop_own_mask
#guard_axioms ProverX64V3Clmul.DispKit.poolInit_own_mask
