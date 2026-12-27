module

public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.OnceOwner
import ProverAsm.Heavy

/-!
# What a segment of a claim keeps

`SegStepIn` is the step relation of the field `seg` of `SinkCodeSteps` and `CodeSteps`. Its steps are instructions,
calls of the C library with `calloc`, and calls of `Once::call`. `segStep_kept`: a run of such steps ends at a stop, or
it keeps each byte that is mapped, not in the write set and not the runtime's (`KeptBut`).

The run gives this fact with its own end, for any end `P`. So a proof about a segment gets the frame without a second
walk of its code. A call of `Once::call` says of its closure only the post `Q`, so `onceCallIn_kept` puts the frame of
the closure's run into `Q`. A stop says nothing of the memory.

`atomicAt_word`: the atomic step that ends a segment writes only one of the words that it may access.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem KeptBut.trans {W : BitVec 64 → Prop} {σ : RtState} {d d1 d2 : DataMem} (h1 : KeptBut W σ d d1)
    (h2 : KeptBut W σ d1 d2) : KeptBut W σ d d2 := fun q hm hw ho ↦
  (h2 q (by rw [h1 q hm hw ho]; exact hm) hw ho).trans (h1 q hm hw ho)

theorem keptBut_of_same {W : BitVec 64 → Prop} {σ : RtState} {d d' : DataMem} (h : SameOutside d d' W) :
    KeptBut W σ d d' := fun q _ hw _ ↦ h q hw

/-- The frame of `Once::call` is of its stack. -/
theorem scratch_of_onceFrame {m : MachineData} {S : Nat} (hS : S + onceFrame ≤ (rspOf m).toNat) {q : BitVec 64}
    (h : onceFrameAt m q) : scratch m (S + onceFrame) q := by
  have h1 := Fragment.sub_toNat (x := rspOf m) (n := onceFrame) (by omega)
  have h2 := Fragment.sub_toNat hS
  have := q.isLt
  have := (rspOf m).isLt
  unfold onceFrameAt InRange at h
  unfold scratch InRange
  rw [BitVec.toNat_sub, h1] at h
  rw [BitVec.toNat_sub, h2]
  omega

section
variable [Host] {rt : Runtime} {σ₀ : RtState} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P : MachineState → Prop}

/-- **A step of a claim's code** stops, or keeps each mapped byte that is not in its write set and not the runtime's. -/
theorem step0In_kept (h : step0In Host.exe (rt.at σ₀) Rd Wr st P) :
    step0In Host.exe (rt.at σ₀) Rd Wr st fun s' ↦
      AtStop s' ∨ (P s' ∧ KeptBut Wr σ₀ st.data.dmem s'.data.dmem) := by
  rcases h with h | (⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩) | ⟨S, σ, ⟨hb, hσ⟩, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (allIn_mono (fun _ hq ↦ hq) (fun _ hq ↦ hq) (fun _ hs ↦ .inr ⟨hs.1, keptBut_of_same hs.2⟩) _
      (step1In_writes h))
  · exact .inr (.inl (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      .inr ⟨h7 s' hr, keptBut_of_same (upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6)⟩⟩))
  · exact .inr (.inl (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      .inr ⟨h6 s' hr, keptBut_of_same (upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h5)⟩⟩)))
  · exact .inr (.inl (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      .inr ⟨h7 s' hr, keptBut_of_same (upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6)⟩⟩))))
  · exact .inr (.inl (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      .inr ⟨h6 s' hr, keptBut_of_same fun q hq ↦ hr.2.2.1.2.1 q fun hs ↦ hq (h5 q hs)⟩⟩))))
  · have hσ' : σ = σ₀ := hσ
    refine .inr (.inr ⟨S, σ, ⟨hb, hσ⟩, h1, h2, h3, h4, h5, fun s' hr ↦ .inr ⟨h6 s' hr, ?_⟩⟩)
    obtain ⟨σ', ha, -⟩ := hr.2.2.1
    rw [← hσ']
    exact rtPostRel_kept ha.1 (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) fun _ hq ↦ hq.elim

/-- A run of such steps. -/
theorem step0In_run_kept (h : Eventually (step0In Host.exe (rt.at σ₀) Rd Wr) P st) :
    Eventually (step0In Host.exe (rt.at σ₀) Rd Wr)
      (fun s' ↦ AtStop s' ∨ (P s' ∧ KeptBut Wr σ₀ st.data.dmem s'.data.dmem)) st := by
  induction h with
  | done s h => exact .done _ (.inr ⟨h, fun _ _ _ _ ↦ rfl⟩)
  | step s mid h _ ih =>
    exact .step _ _ (step0In_kept h) fun s1 hs ↦ hs.elim (fun hs ↦ .done _ (.inl hs)) fun ⟨hm, hk⟩ ↦
      (ih s1 hm).monoR fun _ hs2 ↦ hs2.imp_right fun ⟨hp, hk2⟩ ↦ ⟨hp, hk.trans hk2⟩

/-- **A call of `Once::call`** stops, or keeps each such byte: its own code writes the word and its stack, and the
closure's run keeps the byte (`step0In_run_kept`). -/
theorem onceCallIn_kept (h : OnceCallIn Host.exe (rt.at σ₀) Rd Wr st P) :
    OnceCallIn Host.exe (rt.at σ₀) Rd Wr st fun s' ↦
      AtStop s' ∨ (P s' ∧ KeptBut Wr σ₀ st.data.dmem s'.data.dmem) := by
  obtain ⟨S, σ, f, Rc, Wc, Q, h1, ⟨hσ, h2⟩, h3, h4, h5, h6⟩ := h
  refine ⟨S, σ, f, Rc, Wc, fun m m1 m2 ↦ Q m m1 m2 ∧ KeptBut Wc σ₀ m1.dmem m2.dmem, h1, ⟨hσ, h2⟩, h3, h4,
    fun hw m1 hc ↦ (step0In_run_kept (h5 hw m1 hc)).monoR fun s2 hs ↦ ?_, fun s' hs ↦ ?_⟩
  · rcases hs with hs | ⟨⟨e1, e2, e3, e4⟩ | hs, hk⟩
    · exact .inr hs
    · exact .inl ⟨e1, e2, e3, e4, hk⟩
    · exact .inr hs
  · rcases hs with ⟨e1, e2, sv, df, p3, p0, hole⟩ | hs
    · refine .inr ⟨h6 s' (.inl ⟨e1, e2, sv, df, fun hw ↦ ?_, p0, hole⟩), fun q hm hnw hno ↦ ?_⟩
      · obtain ⟨m1, m2, c1, c2, c3, c4, c5, c6⟩ := p3 hw
        exact ⟨m1, m2, c1, c2, c3.1, c4, c5, c6⟩
      · have n1 : ¬ InRange (reg st.data .rdi) 4 q := fun hq ↦ hnw (h4 q (.inl hq))
        have n2 : ¬ scratch st.data (S + onceFrame) q := fun hq ↦ hnw (h4 q (.inr (.inl hq)))
        rcases h2.2.2.2.1 with hw | hw
        · obtain ⟨m1, m2, c1, -, c3, -, -, c6⟩ := p3 hw
          obtain ⟨-, -, -, -, k1, s1, -⟩ := c1
          have e1 := s1 q fun hq ↦ hq.elim (fun hq ↦ n2 (scratch_of_onceFrame h2.1.1.1 hq)) n1
          have e2 := c3.2 q (k1 q hm) (fun hq ↦ hnw (h4 q (.inr (.inr hq)))) hno
          have e3 := c6 q fun hq ↦ hq.elim n1 n2
          exact e3.trans (e2.trans e1)
        · exact (p0 hw).2 q n2
    · exact .inl hs

/-- **A run of a segment ends at a stop, or it keeps each mapped byte that is not in its write set and not the
runtime's.** -/
theorem segStep_kept (h : Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr) P st) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun s' ↦ AtStop s' ∨ (P s' ∧ KeptBut Wr σ₀ st.data.dmem s'.data.dmem)) st := by
  induction h with
  | done s h => exact .done _ (.inr ⟨h, fun _ _ _ _ ↦ rfl⟩)
  | step s mid h _ ih =>
    exact .step _ _ (h.imp step0In_kept onceCallIn_kept) fun s1 hs ↦ hs.elim (fun hs ↦ .done _ (.inl hs))
      fun ⟨hm, hk⟩ ↦ (ih s1 hm).monoR fun _ hs2 ↦ hs2.imp_right fun ⟨hp, hk2⟩ ↦ ⟨hp, hk.trans hk2⟩

/-- **The atomic step at the end of a segment** writes only one of the words `L`. -/
theorem atomicAt_word {L : List (BitVec 64 × Nat)} (ha : AtomicAt Host.exe L st) (h : step1 Host.exe st P) :
    ∃ x ∈ L, step1 Host.exe st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem (InRange x.1 x.2) := by
  obtain ⟨k, i, sz, hk, hsz, hpc, x, hx, hf⟩ := ha
  exact ⟨x, hx, atomicAt_writes ⟨k, i, sz, hk, hsz, hpc, x, List.mem_singleton_self _, hf⟩ h⟩

end

end

#guard_axioms segStep_kept
#guard_axioms atomicAt_word

end ProverAsm.Runtime
