module

public import ProverAsm.Runtime.ClaimAlloc
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.WalkIn

/-!
# Cuts in the walk of a claim that allocates

The cuts (`At2`) of such a claim have the claim's entry `m` as their entry for the whole walk. The outer memory is
`AllocOut`: each byte that
is not the claim's own, which another claim or the runtime may change, and the bytes `low` of the claim's stack that
its callees use. The
cuts may lose mapped bytes only off the claim's own (`allocRel`). A block that the claim holds is outer memory: a
region of it is born.

- `allocRun`: a confined run of the code is a run of the claim's segment.
- `CallBack.callEff`: what the callee, the runtime and the other claims did until the call's return, for
  `At2.call_result`.
- `NewBlock.fresh`: a region that is the new block, for its `Fresh2`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The outer memory** of the cuts of a claim entered at `m`: what is not the claim's own, and its callees' stack
`low`. -/
def AllocOut [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (low : BitVec 64 → Prop)
    (q : BitVec 64) : Prop :=
  low q ∨ ¬ AllocRd S R W m [] q

/-- The bytes whose mapping the cuts do not keep: those that are not the claim's own. -/
def allocRel [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) : Option (BitVec 64 → Prop) :=
  rtRel fun q ↦ ¬ AllocRd S R W m [] q

end

public section

/-- A confined run of the code is a run inside a segment. -/
theorem allocRun [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (s : MachineState) (P : MachineState → Prop)
    (h : step1Acc Rd Wr Host.exe s P) : RunStepIn Host.exe rt Rd Wr s P := .inl (step1Acc_iff.mp h)

section
variable [Kraken.Labels] {S S' : Nat} {R W low : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)}

/-- The claim's own bytes without its blocks. -/
theorem AllocRd.nil {q : BitVec 64} (h : AllocRd S R W m [] q) : AllocRd S R W m bs q := by
  rcases h with h | h | h | h | ⟨b, h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · cases h

/-- **What a call of the allocator did**, the other claims' steps until its return included, in the form of
`At2.call_result`: the regions
`E` of the cut before it are the claim's own bytes or its blocks `bs`, off the callee's stack; the bytes `X` that it
writes for the claim are in the ranges `clim`. -/
theorem CallBack.callEff {X : BitVec 64 → Prop} {st1 st2 : MachineState} (h : CallBack S S' R W m bs X st1 st2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} {clim : List (Nat × Nat × Nat)} (hlow : ∀ q, scratch st1.data S' q → low q) (hX : ∀ q, X q →
        InLim E clim q)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      AllocRd S R W m bs (b + BitVec.ofNat 64 i) ∧ ¬ scratch st1.data S' (b + BitVec.ofNat 64 i)) :
    CallEff E (AllocOut S R W m low) m B g' p clim (fun q ↦ scratch st1.data S' q ∨
        ¬ AllocRd S R W m bs q) st1.data st2.data
      (allocRel S R W m) where
  frame q hq := h.mem q (Classical.byContradiction fun hn ↦ hq (.inr (.inl (.inr hn)))) (fun hs ↦ hq (.inr (.inl
      (.inl hs)))) fun hx ↦
    hq (.inl (hX q hx))
  rc q hq := .inl (hq.imp (hlow q) fun hn hr ↦ hn hr.nil)
  apart r b n hr i hi hq := hq.elim (hreg r b n hr i hi).2 fun hn ↦ hn (hreg r b n hr i hi).1
  kept := KeptOff.map_rt (R := fun q ↦ ¬ AllocRd S R W m bs q) (f := fun Q q ↦ (scratch st1.data S' q ∨
      ¬ AllocRd S R W m bs q) ∧ (Q q ∨ Unm m q))
    (fun _ hq hm ↦ h.mapped _ (Classical.not_not.1 hq) hm) fun _ hq ↦ ⟨.inr hq, .inl fun h0 ↦ hq h0.nil⟩
  saved := h.regs

/-- **The new block as a region of the next cut**: mapped, not wrapping, outer memory, and apart from each range of
the claim's own bytes. -/
theorem NewBlock.fresh {d : DataMem} {p : BitVec 64} {n : Nat} (h : NewBlock S R W m bs d p n) :
    Mapped d p n ∧ NoWrap p n ∧ (∀ i < n, AllocOut S R W m low (p + BitVec.ofNat 64 i)) ∧
      ∀ (b : BitVec 64) (k : Nat), 0 < k → (∀ i < k, AllocRd S R W m bs (b + BitVec.ofNat 64 i)) → Apart p n b k := by
  have top := h.top
  refine ⟨h.mapped, h.noWrap, fun i hi ↦ .inr fun hr ↦ h.off _ (inRange_ofNat hi (by omega)) hr.nil, fun b k hk hr ↦ ?_⟩
  refine Classical.byContradiction fun hn ↦ ?_
  obtain ⟨a, h1, h2, h3⟩ := common_of_not_apart h.pos hk hn
  obtain ⟨i, hi, rfl⟩ := addr_of_range h2 h3
  obtain ⟨j, hj, e⟩ := addr_of_range h1.1 h1.2
  exact h.off _ (e ▸ inRange_ofNat hj (by omega)) (hr i hi)

end

#guard_axioms CallBack.callEff
#guard_axioms NewBlock.fresh

end

end ProverAsm.Runtime
