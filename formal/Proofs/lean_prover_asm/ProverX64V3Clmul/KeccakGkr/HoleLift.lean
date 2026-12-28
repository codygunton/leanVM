module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import Bridge.ProverAsm.Statement.Runtime.Alloc
import ProverAsm.Heavy

/-!
# The hole through a contract that does not say it (x86-64)

A contract proved for every runtime `rt` from the C library's contracts may leave out that the run maps no byte of the
hole (`HoleKept`). It follows: `rt.holes H` is the runtime `rt` that also owns the bytes `H`, none of them data
memory. With `H` the hole's bytes unmapped at a call's entry, the C library's contracts hold of `rt.holes H`
(`MallocSpec.holes`, `FreeSpec.holes`: their posts have `HoleKept`), so the contract does; its post's invariant then
says that `H` is still unmapped (`Frame.unhole`).
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- The state `σ` that also owns `H`. -/
def RtHoles (σ : RtState) (H : BitVec 64 → Prop) : RtState := { σ with own := fun p ↦ σ.own p ∨ H p }

/-- No byte of `H` is data memory. -/
def Unmapped (H : BitVec 64 → Prop) (d : DataMem) : Prop := ∀ p, H p → (d.get? p).isNone

/-- **The runtime that also owns `H`**, unmapped. -/
def holesRt (rt : Runtime) (H : BitVec 64 → Prop) : Runtime where
  budget := rt.budget
  current := rt.current
  pre τ := ∃ σ, τ = RtHoles σ H ∧ rt.pre σ
  Inv τ d := ∃ σ, τ = RtHoles σ H ∧ rt.Inv σ d ∧ Unmapped H d
  inv_frame := by
    rintro _ d d' ⟨σ, rfl, h, hu⟩ hag
    exact ⟨σ, rfl, rt.inv_frame σ d d' h fun p hp ↦ hag p (.inl hp), fun p hp ↦ by rw [hag p (.inr hp)]; exact hu p hp⟩
  inv_rec := by
    rintro _ d ⟨σ, rfl, h, -⟩ i hi ht
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec σ d h i hi ht
    exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun h0 ↦ ⟨fun q hq ↦ .inl ((h4 h0).1 q hq), (h4 h0).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨σ, rfl, h, -⟩ ⟨σ', rfl, h', -⟩ i hi hi'
    exact rt.inv_tls σ σ' d h h' i hi hi'

end

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {H W G : BitVec 64 → Prop} {m m' : MachineData} {S : Nat}

omit [Kraken.Labels] in
theorem Unmapped.not {d : DataMem} (h : Unmapped H d) {p : BitVec 64} (hp : (d.get? p).isSome) : ¬ H p := fun h' ↦
  not_isNone_of_isSome hp (h p h')

omit [Kraken.Labels] in
/-- What a call leaves unmapped of the hole. -/
theorem Unmapped.keep (h : Unmapped H m.dmem) (hh : ∀ p, H p → InHole p) (hk : HoleKept m m') : Unmapped H m'.dmem :=
  fun p hp ↦ hk p (hh p hp) (h p hp)

omit [Kraken.Labels] in
theorem _root_.ProverAsm.Runtime.LiveApart.holes {d : DataMem} (h : LiveApart σ d) (hu : Unmapped H d) : LiveApart (RtHoles σ H) d :=
  ⟨fun b hb i hi ho ↦ ho.elim (h.1 b hb i hi) (hu.not ((h.2.2 b hb).1 i hi)), h.2⟩

theorem _root_.ProverAsm.Runtime.GotSlots.holes {d : DataMem} (h : GotSlots σ d) (hu : Unmapped H d) : GotSlots (RtHoles σ H) d :=
  ⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi ho ↦ ho.elim ((h.1 l hl).2.2 i hi) (hu.not ((h.1 l hl).1.1 i hi))⟩, h.2⟩

theorem _root_.ProverAsm.Runtime.RtPre.holes (h : RtPre rt S σ m) (hu : Unmapped H m.dmem) : RtPre (holesRt rt H) S (RtHoles σ H) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, ⟨σ, rfl, h2, hu⟩, h3.holes hu, fun p hp ho ↦ ho.elim (h4 p hp) (hu.not ?_), h5.holes hu, h6⟩
  unfold scratchRet at hp
  exact Mapped.get_of_inRange h1.2.2 hp

/-- The entry's state without `H`. -/
theorem _root_.ProverAsm.Runtime.RtPre.unhole {τ : RtState} (h : RtPre (holesRt rt H) S τ m) :
    ∃ σ, τ = RtHoles σ H ∧ RtPre rt S σ m ∧ Unmapped H m.dmem := by
  obtain ⟨h1, ⟨σ, rfl, h2, hu⟩, h3, h4, h5, h6⟩ := h
  exact ⟨σ, rfl, ⟨h1, h2, ⟨fun b hb i hi ho ↦ h3.1 b hb i hi (.inl ho), h3.2⟩, fun p hp ho ↦ h4 p hp (.inl ho),
    ⟨fun l hl ↦ ⟨(h5.1 l hl).1, (h5.1 l hl).2.1, fun i hi ho ↦ (h5.1 l hl).2.2 i hi (.inl ho)⟩, h5.2⟩, h6⟩, hu⟩

theorem _root_.ProverAsm.Runtime.RtPostRel.holes {Rel : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G Rel m m') (hu : Unmapped H m'.dmem) :
    RtPostRel (holesRt rt H) S (RtHoles σ H) (RtHoles σ' H) G Rel m m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨h1.1, fun p hp ↦ h1.2 p fun h' ↦ hp (h'.imp_left .inl)⟩, ⟨σ', rfl, h2, hu⟩, h3.holes hu,
    fun p hp ↦ h4 p fun h' ↦ hp (h'.imp_left .inl), fun p hp ↦ ?_, h6.holes hu, h7⟩
  exact hp.elim (fun h ↦ (h5 p h).imp_left .inl) fun h ↦ .inl (.inr h)

/-- **A `Frame` without `H`**, and the hole. -/
theorem Frame.unhole {τ : RtState} (h : Frame (holesRt rt H) (RtHoles σ H) τ W G m m') (hu : Unmapped H m.dmem) :
    ∃ σ', τ = RtHoles σ' H ∧ Frame rt σ σ' W G m m' ∧ Unmapped H m'.dmem := by
  obtain ⟨h1, ⟨σ', rfl, h2, hu'⟩, h3, h4, h5, h6, h7⟩ := h
  refine ⟨σ', rfl, ⟨fun p hp hm ↦ h1 p (fun h' ↦ ?_) hm, h2, ⟨fun b hb i hi ho ↦ h3.1 b hb i hi (.inl ho), h3.2⟩,
    fun p hp ↦ h4 p fun h' ↦ hp ?_, fun p hp ↦ ?_,
    ⟨fun l hl ↦ ⟨(h6.1 l hl).1, (h6.1 l hl).2.1, fun i hi ho ↦ (h6.1 l hl).2.2 i hi (.inl ho)⟩, h6.2⟩, h7⟩, hu'⟩
  · rcases h' with (h' | h') | h'
    · exact hp (.inl h')
    · exact hu.not hm h'
    · exact hp (.inr h')
  · rcases h' with (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr (.inr (hu p h')))
    · exact .inr h'
  · rcases h5 p (.inl hp) with (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl (hu p h'))
    · exact .inr h'

end

public section

variable [Host] {rt : Runtime} {H : BitVec 64 → Prop} {S : Nat}

theorem _root_.ProverAsm.Runtime.MallocSpec.holes (h : MallocSpec rt S) (hh : ∀ p, H p → InHole p) : MallocSpec (holesRt rt H) S := by
  rintro τ m ⟨hpre, hn, hdf⟩
  obtain ⟨σ, rfl, hpre', hu⟩ := hpre.unhole
  refine (h σ m ⟨hpre', hn, hdf⟩).mono fun st ⟨h1, h2, ⟨σ', hp, hr, hk⟩, h3⟩ ↦ ?_
  have hu' := hu.keep hh hk
  refine ⟨h1, h2, ⟨RtHoles σ' H, hp.holes hu', hr.imp_right fun ⟨a, b, c⟩ ↦ ⟨a, ⟨b.1, b.2.1, fun i hi ↦ ?_⟩, c⟩, hk⟩, h3⟩
  obtain ⟨b1, b2, b3⟩ := b.2.2 i hi
  exact ⟨b1.imp_left .inl, fun ho ↦ ho.elim b2 (hu'.not (b.1 i hi)), b3⟩

theorem _root_.ProverAsm.Runtime.FreeSpec.holes (h : FreeSpec rt S) (hh : ∀ p, H p → InHole p) : FreeSpec (holesRt rt H) S := by
  rintro τ n m ⟨⟨hpre, hb⟩, hdf⟩
  obtain ⟨σ, rfl, hpre', hu⟩ := hpre.unhole
  refine (h σ n m ⟨⟨hpre', hb⟩, hdf⟩).mono fun st ⟨h1, h2, ⟨σ', hp, hk⟩, h3⟩ ↦ ?_
  have hu' := hu.keep hh hk
  exact ⟨h1, h2, ⟨RtHoles σ' H, hp.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b.holes hu', c⟩) fun ⟨a, b, c⟩ ↦ ⟨a, b.holes hu', c⟩, hk⟩, h3⟩

end

end ProverX64V3Clmul.KeccakGkr

#guard_axioms ProverAsm.Runtime.FreeSpec.holes
