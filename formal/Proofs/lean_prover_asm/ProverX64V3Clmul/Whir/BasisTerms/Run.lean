module

public import ProverX64V3Clmul.Whir.BasisTerms.RingXor
public import ProverX64V3Clmul.Whir.BasisTerms.Lift

/-!
# `Terms::lift`'s blocks meet their contract

- `loop`: the claim's loop, the cuts `cH` at the head of a block and `cX` at its end. A block is the patterns (`patterns`), then each ring (`rings`).
- `basisTermsRun`: the contract (`BasisTermsRun`).
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {c : Claim} {m : MachineData} {S h : Nat}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A block**: its bounds, the patterns, the rings, and the step to the next. -/
theorem block (R : Rn tr rt k A D nB (basisTermsJob A D nB).new c m S) (hst : c.start ≤ h) (hh : h < c.stop)
    (hA : At k A D nB (basisTermsJob A D nB).new c m S cH st.data.dmem (1024 * h) (1024 * h) (Qh h) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (h + 1 < c.stop ∧ At k A D nB (basisTermsJob A D nB).new c m S cH st.data.dmem (1024 * h) (1024 * h + 1024) (Qh (h + 1)) noM g' st') ∨
      (h + 1 = c.stop ∧ At k A D nB (basisTermsJob A D nB).new c m S cX st.data.dmem (1024 * h) (1024 * h + 1024) (fun _ ↦ True) noM g' st')) st := by
  have a1 := (nums R.h hh).1
  have R0 := R.to (newAt_ok (D := D) 0)
  have h0 := hA.to (N' := newAt D 0) hA.p.1.inv (Nat.le_refl _) (show 1024 * h ≤ 1024 * nB by omega) (ChunkJob.Grown.refl _ m S (1024 * h) st.data.dmem)
  refine (bounds R0 hh h0).bindR fun _ ⟨_, h1⟩ ↦ (patterns R0 hst hh 128 0 _ _ rfl h1).bindR fun _ ⟨_, h2⟩ ↦ (w_next R0 h2).bindR fun _ ⟨_, h3⟩ ↦ ?_
  have fin : ∀ {g1 : Nat → BitVec 64} {st1 : MachineState}, At k A D nB (newAt D D.rings.length) c m S cN st.data.dmem (1024 * h) (1024 * h + 1024) (Qh h) noM g1 st1 →
      Eventually tr (fun st' ↦ ∃ g', (h + 1 < c.stop ∧ At k A D nB (basisTermsJob A D nB).new c m S cH st.data.dmem (1024 * h) (1024 * h + 1024) (Qh (h + 1)) noM g' st') ∨
        (h + 1 = c.stop ∧ At k A D nB (basisTermsJob A D nB).new c m S cX st.data.dmem (1024 * h) (1024 * h + 1024) (fun _ ↦ True) noM g' st')) st1 := fun h4 ↦ by
    rw [newAt_all (A := A) (nB := nB)] at h4
    exact n_next R hh h4
  rcases h3 with ⟨hz, h3⟩ | h3
  · exact fin (by rw [hz]; exact h3)
  · exact (rings R hst hh D.rings.length 0 _ _ (by omega) h3).bindR fun _ ⟨_, h4⟩ ↦ fin h4

/-- **The claim's loop.** -/
theorem loop (R : Rn tr rt k A D nB (basisTermsJob A D nB).new c m S) : Loop (Xc A D nB (basisTermsJob A D nB).new c m S) L k tr (G A D nB m) cH cX Qh fun _ ↦ True where
  enter := (entry R).monoR fun _ ⟨g, h⟩ ↦ ⟨g, forget h h.p.1⟩
  turn t g st hst ht hA := by
    obtain ⟨-, a2, a3, -⟩ := nums R.h ht
    rw [show (Xc A D nB (basisTermsJob A D nB).new c m S).J.lo t = 1024 * t from a2] at hA ⊢
    rw [show (Xc A D nB (basisTermsJob A D nB).new c m S).J.lo (t + 1) = 1024 * t + 1024 from a3]
    exact (block R hst ht ({ hA with p := ⟨hA.p, trivial⟩ })).monoR fun _ ⟨g', h5⟩ ↦ ⟨g', h5.imp (fun h ↦ ⟨h.1, forget h.2 h.2.p.1⟩) fun h ↦ ⟨h.1, forget h.2 h.2.p.1⟩⟩
  leave g dT a b st hA := finish R hA

/-- **The blocks' trampoline meets its contract**: each claim writes the elements of its blocks, and no claim stops. -/
theorem basisTermsRun : BasisTermsRun := fun k hp rt S T vt cell A D nB Stp hS ↦ by
  have he : (Kraken.label! basisTermsLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact chunksRun_at (basisTerms_ok A D nB) (by show 48 ≤ S; unfold frame at hS; omega) basisTerms_mapped fun c m h tr hl hms ↦ loop ⟨hp, hl, hms, h, hS⟩

#guard_axioms basisTermsRun

end

end ProverX64V3Clmul.Whir.BasisTerms
