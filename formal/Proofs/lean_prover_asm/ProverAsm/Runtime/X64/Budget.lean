module

public import ProverAsm.Runtime.Mono
public import Elf.X64.Sym.Access
import ProverAsm.Heavy

/-!
# The runtime's contracts, with the runtime's own budget raised

`RuntimeFits rt S` gives `rt.budget ≤ S`, and `Contracts` holds from the budget `S` on. A claim's call in one step
(`MemCallIn`, `RtCallIn`) asks for `rt.budget` bytes of stack only. So a proof that turns such a call into a run of
the library's code needs the contracts at `rt.budget`, and `Contracts` does not give them.

`Runtime.withBudget rt b` is `rt` with the budget `b`. No contract reads the budget but `drain`'s, whose job may call
the library from that budget on. With a larger budget a job may do less, so the contract holds again:

- `Safe.lower`, `QuietOpen.lower`: a job that is safe for the larger budget is safe for `rt`;
- `DrainSpecMachine.withBudget`: `drain`'s contract at the larger budget;
- `RuntimeContracts.withBudget`: all contracts, for the runtime whose budget is the contracts' own `S`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The runtime `rt` whose calls in a claim have `b` bytes of stack. -/
def Runtime.withBudget (rt : Runtime) (b : Nat) : Runtime := { rt with budget := b }

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {b : Nat} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
  {P : MachineState → Prop} {exe : Executable} {σ₀ : RtState}

theorem MemCallIn.lower (hb : rt.budget ≤ b) (h : MemCallIn (rt.withBudget b) Rd Wr st P) :
    MemCallIn rt Rd Wr st P := by
  rcases h with ⟨S, h, r⟩ | ⟨S, h, r⟩ | ⟨S, h, r⟩ | ⟨S, h, r⟩
  · exact .inl ⟨S, Nat.le_trans hb h, r⟩
  · exact .inr (.inl ⟨S, Nat.le_trans hb h, r⟩)
  · exact .inr (.inr (.inl ⟨S, Nat.le_trans hb h, r⟩))
  · exact .inr (.inr (.inr ⟨S, Nat.le_trans hb h, r⟩))

theorem RunStepIn.lower (hb : rt.budget ≤ b) (h : RunStepIn exe (rt.withBudget b) Rd Wr st P) :
    RunStepIn exe rt Rd Wr st P :=
  h.imp_right (MemCallIn.lower hb)

theorem RtCallIn.lower {tb : BitVec 64} (hb : rt.budget ≤ b)
    (h : RtCallIn ((rt.withBudget b).at σ₀) tb Rd Wr st P) : RtCallIn (rt.at σ₀) tb Rd Wr st P := by
  rcases h with ⟨S, σ, ⟨h, hp⟩, r⟩ | ⟨S, σ, ⟨h, hp⟩, r⟩ | ⟨S, σ, ⟨h, hp⟩, r⟩ | ⟨S, σ, ⟨h, hp⟩, r⟩ | ⟨S, σ, ⟨h, hp⟩, r⟩
  · exact .inl ⟨S, σ, ⟨Nat.le_trans hb h, hp⟩, r⟩
  · exact .inr (.inl ⟨S, σ, ⟨Nat.le_trans hb h, hp⟩, r⟩)
  · exact .inr (.inr (.inl ⟨S, σ, ⟨Nat.le_trans hb h, hp⟩, r⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, ⟨Nat.le_trans hb h, hp⟩, r⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, σ, ⟨Nat.le_trans hb h, hp⟩, r⟩)))

theorem FreeIn.lower {G : (BitVec 64 → Prop) → MachineState → Prop} (hb : rt.budget ≤ b)
    (h : FreeIn ((rt.withBudget b).at σ₀) Rd Wr st G) : FreeIn (rt.at σ₀) Rd Wr st G := by
  obtain ⟨S, σ, n, ⟨h, hp⟩, r⟩ := h
  exact ⟨S, σ, n, ⟨Nat.le_trans hb h, hp⟩, r⟩

theorem ReallocIn.lower {G : (BitVec 64 → Prop) → MachineState → Prop} (hb : rt.budget ≤ b)
    (h : ReallocIn ((rt.withBudget b).at σ₀) Rd Wr st G) : ReallocIn (rt.at σ₀) Rd Wr st G := by
  obtain ⟨S, σ, n, ⟨h, hp⟩, r⟩ := h
  exact ⟨S, σ, n, ⟨Nat.le_trans hb h, hp⟩, r⟩

/-- A segment's end for the larger budget is one for `rt`. -/
theorem SegEnd.lower {tb : BitVec 64} {on : Option OnceRun} {oR oW held Sh : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (hb : rt.budget ≤ b)
    (h : SegEnd exe ((rt.withBudget b).at σ₀) tb on Rd Wr oR oW held Sh st G) :
    SegEnd exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st G := by
  rcases h with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (h.lower hb)))
  · exact .inr (.inr (.inr (.inl (h.lower hb))))
  · exact .inr (.inr (.inr (.inr (.inl (h.lower hb)))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- A dispatch site that wakes the workers with the larger budget does so with `rt`'s. -/
theorem QuietOpen.lower {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop} {o : MachineState}
    {m : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat} (hb : rt.budget ≤ b)
    (h : QuietOpen exe (rt.withBudget b) S T wp σ slot priv o m J μ) : QuietOpen exe rt S T wp σ slot priv o m J μ where
  shut := h.shut
  opens := h.opens
  same := h.same
  mapped := h.mapped
  woken := h.woken
  others := h.others
  quiet st hJ := by
    rcases h.quiet st hJ with h | h | h | ⟨S', h, r⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨S', Nat.le_trans hb h, r⟩))
  last := h.last

omit [Kraken.Labels] in
theorem Late.withBudget [Kraken.Labels] {T : Nat} {wp : BitVec 64} {tbs : Nat → BitVec 64} {σ σ' : RtState}
    {d d' : DataMem} (h : Late rt T wp tbs σ d σ' d') : Late (rt.withBudget b) T wp tbs σ d σ' d' :=
  ⟨h.rt, h.live, h.threads, h.own, h.kept, h.same, h.hole, h.woken⟩

end

section
variable [Host] {rt : Runtime} {b : Nat}

/-- **A job that is safe for the larger budget is safe for `rt`.** -/
theorem Safe.lower {D : Disp} (hb : D.rt.budget ≤ b) {Post Post' : Ghost → DataMem → Prop} {X : Type}
    {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot}
    (h : Safe { D with rt := D.rt.withBudget b } Post Inv fp) (hP : ∀ γ M, Post γ M → Post' γ M) :
    Safe D Post' Inv fp where
  init := h.init
  good := h.good
  start := h.start
  move x C w r k hI hr hk :=
    ((h.move x C w r k hI hr hk).of_imp fun _ _ h => RunStepIn.lower hb h).monoR
      fun _ h => h.imp_right (SegEnd.lower hb)
  ret := h.ret
  fin x C hI h1 h2 M h3 h4 := hP _ _ (h.fin x C hI h1 h2 M h3 h4)

/-- **`drain`'s contract for the runtime with a larger budget.** -/
theorem DrainSpecMachine.withBudget {S : Nat} {cell : BitVec 64} {off : Nat} (hb : rt.budget ≤ b)
    (h : DrainSpecMachine rt S cell off) : DrainSpecMachine (rt.withBudget b) S cell off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  refine h T job c σ tbs lines Post slot out priv J I stop μ wp o m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (h11.lower hb) h12
    h13 fun stk mem hp => ?_
  obtain ⟨g1, X, Inv, fp, g2⟩ := h14 stk mem hp
  exact ⟨g1, X, Inv, fp, Safe.lower hb g2 fun γ M hM j hj d hd σ' d' hl => hM j hj d hd σ' d' hl.withBudget⟩

theorem TopologyInitSpec.withBudget {S : Nat} {tb : BitVec 64} (h : TopologyInitSpec rt S tb) : TopologyInitSpec (rt.withBudget b) S tb :=
  fun σ m hm => (h σ m hm).mono fun st h => by
    rcases h with h | h
    · exact .inl h
    · exact .inr (TopologyInitEnd.imp (rt := rt) id (fun _ h => h) h)

/-- **The runtime's contracts, for the runtime whose budget is the contracts' own.** -/
theorem RuntimeContracts.withBudget {S Sw : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S Sw tb cell off) : RuntimeContracts (rt.withBudget S) S Sw tb cell off := by
  obtain ⟨⟨⟨hb, h0⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩, hd, ho⟩ := h
  exact ⟨⟨⟨Nat.le_refl _, h0⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16.withBudget, h17,
    h18.withBudget hb, h19⟩, fun S' hs hw => (hd S' hs hw).withBudget hb, ho⟩

end

end

#guard_axioms DrainSpecMachine.withBudget
#guard_axioms RuntimeContracts.withBudget

end ProverAsm.Runtime
