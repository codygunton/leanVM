module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Prove.TranscriptInit
public import ProverAsm.Layout.X64.Build.Size.State
public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Shim.CpuProve
public import ProverAsm.Runtime.SharedRt
public import ProverAsm.Contract.Prove.ReadyState

/-!
# Part of `ReadyShared` (x86-64)

Declarations of `ProverAsm.Contract.Prove.ReadyShared`:
`OwnScratch`, `step`, `Quiet`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End

@[expose] public section

section
variable [Kraken.Labels]

/-- The caller's own scratch, with its `line`, before the pool is set up. -/
def OwnScratch (σ : RtState) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (d : DataMem)
    (line : BitVec 64 × Nat) : Prop :=
  TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d ∧ ∀ q, InScratch (scratchCell tb off) line q → H q

end

end

public section

section
variable [Kraken.Labels] {σ σ' σs : RtState} {tb cell : BitVec 64} {off : Nat} {M H : BitVec 64 → Prop}
  {d d' : DataMem} {ms : MachineData}

/-- What the step lemmas take: the runtime from `σ` in `d` to `σ'` in `d'`, the held bytes `H` left alone. -/
structure Quiet (σ σ' : RtState) (d d' : DataMem) (H : BitVec 64 → Prop) : Prop where
  threads : SameThreads σ σ'
  live : LiveApart σ' d'
  same : ∀ p, H p → d'.get? p = d.get? p
  own : ∀ p, H p → ¬ σ'.own p
  keep : ∀ b ∈ σ.live, Meets H b → b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ¬ Meets H b

/-- **The caller's scratch stays.** -/
theorem OwnScratch.step {line : BitVec 64 × Nat} (h : OwnScratch σ tb off H d line) (hq : Quiet σ σ' d d' H)
    (hth0 : ∀ p, ThreadWord (fun _ ↦ tb) 0 p → H p) : OwnScratch σ' tb off H d' line := by
  obtain ⟨ht, hl⟩ := h
  refine ⟨fun i hi ↦ ?_, hl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht i hi
  obtain rfl : i = 0 := by omega
  have hcell : ∀ p, InRange (scratchCell tb off) scratchCellBytes p → H p := fun p hp ↦ hl p (.inl hp)
  have hlive : 0 < line.2 → lineBlock line ∈ σ'.live := fun h0 ↦ by
    have hx : InRange (lineBlock line).1 (lineBlock line).2 (lineBlock line).1 := by
      unfold InRange lineBlock lineBytes
      simp only [BitVec.sub_self, BitVec.toNat_ofNat]
      omega
    exact hq.keep _ (h2 h0) ⟨_, hl _ (.inr hx), hx⟩
  refine ⟨h1.of_inScratch (R := fun p ↦ d'.get? p ≠ d.get? p) (fun p hp hm ↦ by rw [hq.same p (hl p hp)]; exact hm)
    (fun _ hp ↦ Classical.not_not.mp hp) fun j hj _ e ↦ e (hq.same _ (hcell _ (inRange_add hj))), hlive, h3,
    fun p hp ↦ ⟨hq.own p (hcell p hp), (h4 p hp).2⟩, by rw [hq.threads.1]; exact h5, fun p hp ↦
      ⟨by rw [hq.same p (hth0 p hp)]; exact (h6 p hp).1, hq.own p (hth0 p hp), (h6 p hp).2.2⟩, fun p hp b hb hin ↦ ?_⟩
  rcases hq.new b hb with hb | hb
  · exact h7 p hp b hb hin
  · exact hb ⟨p, hp.elim (hcell p) (hth0 p), hin⟩

end

end

end ProverAsm.Contract.Prove.EntryImage
