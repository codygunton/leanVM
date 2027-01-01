module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Bus.X64.Products.Defs

/-!
# Where a job's bytes lie in a dispatch

`JobPlace`: what a dispatch site shows of the bytes of a job of `prove_products_with`: `J` all the job's bytes, `Wr` those that a claim may write. It gives
`JobOk` (`JobPlace.ok`), and that no byte of the job and no GOT slot that a claim reads is in the running thread's number (`JobPlace.cell`, `cell_got`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The place of the job's bytes**: `J` is mapped, off `drain`'s stack, the workers' numbers, the pool's bytes and the runtime's state, and `Wr`, which the claims
write, is in `J` and among no bytes that the pool's code reads. -/
structure JobPlace [Kraken.Labels] (D : Disp) (J Wr : BitVec 64 → Prop) : Prop where
  mapped : ∀ q, J q → (D.m.dmem.get? q).isSome
  off : ∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  free : ∀ q, Wr q → J q ∧ ¬ D.Fixed q

/-- **The runtime's GOT slots are apart**, from each other and from the bytes `Wr` that the claims write. -/
def GotOff [Kraken.Labels] (Wr : BitVec 64 → Prop) : Prop :=
  runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) ∧ ∀ q, Wr q → GotApart q 1

end

public section

variable [Kraken.Labels] {D : Disp} {J Wr : BitVec 64 → Prop}

theorem JobPlace.ok (h : JobPlace D J Wr) {R W : Claim → BitVec 64 → Prop} (hR : ∀ c q, R c q → J q ∨ CallGot q)
    (hW : ∀ c q, ClaimOf D.T D.job.tasks c → W c q → Wr q) : JobOk D J R W :=
  ⟨h.mapped, h.off, fun c q _ hq ↦ hR c q hq, fun c q hc hq ↦ h.free q (hW c q hc hq)⟩

/-- **No claim writes a GOT slot**: the pool's code reads them. -/
theorem JobPlace.gotOff (h : JobPlace D J Wr) {σ : RtState} {d : DataMem} (hg : GotSlots σ d) : GotOff Wr :=
  ⟨hg.2.2, fun q hq ↦ Classical.byContradiction fun hn ↦ (h.free q hq).2 (.inr (.inr (.inr (.inr (.inr (.inl hn))))))⟩

/-- The running thread's number is none of the job's bytes. -/
theorem JobPlace.cell (h : JobPlace D J Wr) {i : Nat} (hi : i < 8) : ¬ J (D.cell + BitVec.ofNat 64 i) :=
  fun hJ ↦ (h.off _ hJ).2.1 (.inl (inRange_ofNat hi (by decide)))

/-- It is in no GOT slot that a claim reads. -/
theorem cell_got {S T off : Nat} {tbs : Nat → BitVec 64} {cell wp : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {job : Job} {m : MachineData}
    (h : PoolThere S T tbs off cell σ lines job wp m) {i : Nat} (hi : i < 8) : ¬ CallGot (cell + BitVec.ofNat 64 i) := fun hg ↦
  hg.not_apart (h.far _ (.inr (.inl (.inr (.inr (inRange_ofNat hi (by decide))))))).1.2.1

end

end ProverAsm.Bus.X64.Products
