module

public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.Mono
public import Bridge.ProverAsm.Statement.Runtime

/-!
# The runtime that owns the hole's unmapped bytes

A long run's `HoleKept` from the run's contract at every runtime, without the hole in the proof's
invariants. `rt.holed H` is the runtime `rt` that also owns the bytes `H`, which its invariant says
are unmapped; `σ.holed H` is `σ` with `H` among what it owns. The invariant is one a write outside
what the runtime owns keeps (`inv_frame`), since `H` is owned.

For `H` bytes of the hole, each contract of the runtime below holds at `rt.holed H` if it holds at
`rt` (`MallocSpec.holed` and the others): its post leaves the hole alone (`HoleKept`), so `H` stays
unmapped. A proof that takes these contracts at any runtime gives its result at `rt.holed H` too,
with `H` the hole's bytes unmapped at the start: the result's invariant says that `H` is unmapped at
the end, which is `HoleKept`. `ProverX64V3Clmul/Execute/WalkMem/HolePost.lean` does so for
`walk::<Mem>`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `σ` with the bytes `H` among what the runtime owns. -/
def RtState.holed (σ : RtState) (H : BitVec 64 → Prop) : RtState :=
  { σ with own := fun p => σ.own p ∨ H p }

/-- **The runtime `rt` that also owns the bytes `H`**, unmapped. -/
def Runtime.holed (rt : Runtime) (H : BitVec 64 → Prop) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := (∀ p, H p → d.get? p = none) ∧ ∃ σ0, rt.Inv σ0 d ∧ σ = σ0.holed H
  inv_frame := by
    rintro σ d d' ⟨hH, σ0, hi, rfl⟩ hs
    exact ⟨fun p hp => (hs p (Or.inr hp)).trans (hH p hp), σ0,
      rt.inv_frame σ0 d d' hi fun p hp => hs p (Or.inl hp), rfl⟩
  inv_rec := by
    rintro _ d ⟨-, σ0, hi, rfl⟩ i h0 hn
    obtain ⟨o, v, hw, h1, h2⟩ := rt.inv_rec σ0 d hi i h0 hn
    exact ⟨fun q hq => .inl (o q hq), v, hw, h1, fun hv => ⟨fun q hq => .inl ((h2 hv).1 q hq), (h2 hv).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨-, σ0, hi, rfl⟩ ⟨-, σ1, hi', rfl⟩
    exact rt.inv_tls σ0 σ1 d hi hi'

section
variable {H : BitVec 64 → Prop} {σ σ' : RtState} {S : Nat} {m m' : MachineData} {d : DataMem}

/-- The hole's bytes `H`, unmapped, stay so across what leaves the hole alone. -/
theorem HoleKept.unmapped (h : HoleKept m m') (hI : ∀ p, H p → InHole p)
    (hm : ∀ p, H p → m.dmem.get? p = none) : ∀ p, H p → m'.dmem.get? p = none := fun p hp =>
  Option.isNone_iff_eq_none.mp (h p (hI p hp) (Option.isNone_iff_eq_none.mpr (hm p hp)))

/-- A mapped byte that is not `σ`'s is not `σ.holed H`'s. -/
theorem RtState.holed_not_own (hH : ∀ p, H p → d.get? p = none) {p : BitVec 64} (h : ¬ σ.own p)
    (hm : (d.get? p).isSome) : ¬ (σ.holed H).own p := by
  rintro (ho | hp)
  · exact h ho
  · rw [hH p hp] at hm
    cases hm

theorem LiveApart.holed (h : LiveApart σ d) (hH : ∀ p, H p → d.get? p = none) :
    LiveApart (σ.holed H) d :=
  ⟨fun b hb i hi => RtState.holed_not_own hH (h.1 b hb i hi) ((h.2.2 b hb).1 i hi), h.2.1, h.2.2⟩

theorem LiveApart.unholed (h : LiveApart (σ.holed H) d) : LiveApart σ d :=
  ⟨fun b hb i hi ho => h.1 b hb i hi (Or.inl ho), h.2.1, h.2.2⟩

theorem Handed.holed {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}
    (h : Handed S σ σ' G m m' p n) (hH : ∀ p, H p → m'.dmem.get? p = none) :
    Handed S (σ.holed H) (σ'.holed H) G m m' p n :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1.imp_left Or.inl,
    RtState.holed_not_own hH (h.2.2 i hi).2.1 (h.1 i hi), (h.2.2 i hi).2.2⟩⟩

/-- What `σ.holed H` owns, was unmapped or is `G`'s, `σ` owns, was unmapped or is `G`'s. -/
theorem RtState.unholed_src {G : BitVec 64 → Prop} (hH : ∀ p, H p → d.get? p = none)
    {p : BitVec 64} (h : (σ.holed H).own p ∨ (d.get? p).isNone ∨ G p) :
    σ.own p ∨ (d.get? p).isNone ∨ G p := by
  rcases h with (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl (Option.isNone_iff_eq_none.mpr (hH p h)))
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem Handed.unholed {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}
    (h : Handed S (σ.holed H) (σ'.holed H) G m m' p n) (hH : ∀ p, H p → m.dmem.get? p = none) :
    Handed S σ σ' G m m' p n :=
  ⟨h.1, h.2.1, fun i hi => ⟨RtState.unholed_src hH (h.2.2 i hi).1,
    fun ho => (h.2.2 i hi).2.1 (Or.inl ho), (h.2.2 i hi).2.2⟩⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {H : BitVec 64 → Prop} {σ σ' : RtState} {S : Nat}
  {m m' : MachineData} {d : DataMem} {G R : BitVec 64 → Prop}

theorem GotSlots.holed (h : GotSlots σ d) (hH : ∀ p, H p → d.get? p = none) :
    GotSlots (σ.holed H) d :=
  ⟨fun l hl => ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi =>
    RtState.holed_not_own hH ((h.1 l hl).2.2 i hi) ((h.1 l hl).1.1 i hi)⟩, h.2.1, h.2.2⟩

theorem GotSlots.unholed (h : GotSlots (σ.holed H) d) : GotSlots σ d :=
  ⟨fun l hl => ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi ho => (h.1 l hl).2.2 i hi (Or.inl ho)⟩,
    h.2.1, h.2.2⟩

/-- **A call's precondition at `rt.holed H`**: one at `rt`, `H` unmapped. -/
theorem RtPre.unholed (h : RtPre (rt.holed H) S σ m) :
    (∀ p, H p → m.dmem.get? p = none) ∧ ∃ σ0, σ = σ0.holed H ∧ RtPre rt S σ0 m := by
  obtain ⟨hs, ⟨hH, σ0, hi, rfl⟩, hla, hsc, hg, hgo⟩ := h
  exact ⟨hH, σ0, rfl, hs, hi, hla.unholed, fun p hp ho => hsc p hp (Or.inl ho), hg.unholed, hgo⟩

theorem RtPre.holed (h : RtPre rt S σ m) (hH : ∀ p, H p → m.dmem.get? p = none) :
    RtPre (rt.holed H) S (σ.holed H) m :=
  ⟨h.1, ⟨hH, σ, h.2.1, rfl⟩, h.2.2.1.holed hH,
    fun p hp => RtState.holed_not_own hH (h.2.2.2.1 p hp) (mapped_of_scratchRet h.1 hp),
    h.2.2.2.2.1.holed hH, h.2.2.2.2.2⟩

theorem RtPostRel.holed (h : RtPostRel rt S σ σ' G R m m') (hH : ∀ p, H p → m.dmem.get? p = none)
    (hH' : ∀ p, H p → m'.dmem.get? p = none) :
    RtPostRel (rt.holed H) S (σ.holed H) (σ'.holed H) G R m m' := by
  obtain ⟨hsv, hi, hla, hso, ho, hg, ht⟩ := h
  refine ⟨⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (h.imp_left .inl)⟩, ⟨hH', σ', hi, rfl⟩, hla.holed hH', SameOutside.mono hso fun p hp => hp.imp_left Or.inl,
    fun p hp => ?_, hg.holed hH', ht⟩
  rcases hp with hp | hp
  · exact (ho p hp).imp_left Or.inl
  · exact .inr (.inl (Option.isNone_iff_eq_none.mpr (hH p hp)))

/-- **A call's return at `rt.holed H`**: one at `rt`, `H` still unmapped. -/
theorem RtPostRel.unholed (h : RtPostRel (rt.holed H) S (σ.holed H) σ' G R m m')
    (hH : ∀ p, H p → m.dmem.get? p = none) :
    (∀ p, H p → m'.dmem.get? p = none) ∧ ∃ σ1, σ' = σ1.holed H ∧ RtPostRel rt S σ σ1 G R m m' := by
  obtain ⟨hsv, ⟨hH', σ1, hi, rfl⟩, hla, hso, ho, hg, ht⟩ := h
  refine ⟨hH', σ1, rfl, ⟨hsv.1, fun p hp hm ↦ hsv.2 p (fun h ↦ ?_) hm⟩, hi, hla.unholed, SameOutside.mono hso fun p hp => ?_,
    fun p hp => RtState.unholed_src hH (ho p (Or.inl hp)), hg.unholed, ht⟩
  · rcases h with (h | h) | h
    · exact hp (.inl h)
    · rw [hH p h] at hm; cases hm
    · exact hp (.inr h)
  rcases hp with (hp | hp) | hp
  · exact .inl hp
  · exact .inr (.inr (.inr (Option.isNone_iff_eq_none.mpr (hH p hp))))
  · exact .inr hp

end

/-! ## The contracts -/

section
variable [Host] {rt : Runtime} {H : BitVec 64 → Prop} {S : Nat} (hI : ∀ p, H p → InHole p)
omit hI in
theorem Allocated.holed {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64} {n : Nat} {align : BitVec 64 → Prop} {why : Prop}
    (h : Allocated rt S σ σ' m m' p n align why) (hI : ∀ p, H p → InHole p)
    (hH : ∀ p, H p → m.dmem.get? p = none) :
    Allocated (rt.holed H) S (σ.holed H) (σ'.holed H) m m' p n align why := by
  obtain ⟨hp, hc, hk⟩ := h
  have hH' := hk.unmapped hI hH
  exact ⟨hp.holed hH hH', hc.imp_right fun ⟨h0, hd, ha, hl⟩ => ⟨h0, hd.holed hH', ha, hl⟩, hk⟩

include hI

theorem MallocSpec.holed (h : MallocSpec rt S) : MallocSpec (rt.holed H) S := by
  rintro σ m ⟨hp, hn, hdf⟩
  obtain ⟨hH, σ0, rfl, hp0⟩ := hp.unholed
  exact (h σ0 m ⟨hp0, hn, hdf⟩).mono fun st ⟨hpc, hsp, ⟨σ', ha⟩, hdf'⟩ =>
    ⟨hpc, hsp, ⟨σ'.holed H, ha.holed hI hH⟩, hdf'⟩

omit hI in
theorem MemcpySpec.holed (h : MemcpySpec rt S) : MemcpySpec (rt.holed H) S :=
  h.of_inv fun _ d hi ↦ let ⟨_, σ1, h1, e⟩ := hi; ⟨σ1, d, h1, fun _ hq ↦ ⟨e ▸ .inl hq, rfl⟩⟩

omit hI in
theorem MemmoveSpec.holed (h : MemmoveSpec rt S) : MemmoveSpec (rt.holed H) S :=
  h.of_inv fun _ d hi ↦ let ⟨_, σ1, h1, e⟩ := hi; ⟨σ1, d, h1, fun _ hq ↦ ⟨e ▸ .inl hq, rfl⟩⟩

omit hI in
theorem MemsetSpec.holed (h : MemsetSpec rt S) : MemsetSpec (rt.holed H) S :=
  h.of_inv fun _ d hi ↦ let ⟨_, σ1, h1, e⟩ := hi; ⟨σ1, d, h1, fun _ hq ↦ ⟨e ▸ .inl hq, rfl⟩⟩

theorem CallocSpec.holed (h : CallocSpec rt S) : CallocSpec (rt.holed H) S := by
  rintro σ m ⟨hp, hn, hdf⟩
  obtain ⟨hH, σ0, rfl, hp0⟩ := hp.unholed
  exact (h σ0 m ⟨hp0, hn, hdf⟩).mono fun st ⟨hpc, hsp, ⟨σ', ha, hz⟩, hdf'⟩ =>
    ⟨hpc, hsp, ⟨σ'.holed H, ha.holed hI hH, hz⟩, hdf'⟩

theorem ReallocSpec.holed (h : ReallocSpec rt S) : ReallocSpec (rt.holed H) S := by
  rintro σ n0 m ⟨hp, hrest⟩
  obtain ⟨hH, σ0, rfl, hp0⟩ := hp.unholed
  refine (h σ0 n0 m ⟨hp0, hrest⟩).mono fun st ⟨hpc, hsp, ⟨σ', hc, hk⟩, hdf'⟩ => ?_
  have hH' := hk.unmapped hI hH
  exact ⟨hpc, hsp, ⟨σ'.holed H, hc.imp (fun ⟨h0, hq, hl⟩ => ⟨h0, hq.holed hH hH', hl⟩)
    fun ⟨h0, hq, hd, ha, hb, hl⟩ => ⟨h0, hq.holed hH hH', hd.holed hH', ha, hb, hl⟩, hk⟩, hdf'⟩

theorem FreeSpec.holed (h : FreeSpec rt S) : FreeSpec (rt.holed H) S := by
  rintro σ n m ⟨⟨hp, hb⟩, hdf⟩
  obtain ⟨hH, σ0, rfl, hp0⟩ := hp.unholed
  refine (h σ0 n m ⟨⟨hp0, hb⟩, hdf⟩).mono fun st ⟨hpc, hsp, ⟨σ', hc, hk⟩, hdf'⟩ => ?_
  have hH' := hk.unmapped hI hH
  exact ⟨hpc, hsp, ⟨σ'.holed H, hc.imp (fun ⟨h0, hq, hl⟩ => ⟨h0, hq.holed hH hH', hl⟩)
    fun ⟨h0, hq, hl⟩ => ⟨h0, hq.holed hH hH', hl⟩, hk⟩, hdf'⟩

omit hI in
/-- `Once::call`'s frame and `Once` word are mapped at its entry, so `H` is unmapped where it calls
the closure. -/
theorem OnceCallback.unmapped {σ : RtState} {f : Int64} {m m1 : MachineData}
    (hpre : OncePre rt S σ f m) (hH : ∀ p, H p → m.dmem.get? p = none)
    (h : OnceCallback rt S σ m m1) : ∀ p, H p → m1.dmem.get? p = none := by
  obtain ⟨hrt, -, -, hw, -⟩ := hpre
  obtain ⟨-, -, -, -, -, hs, -⟩ := h
  intro p hp
  have hn := hH p hp
  refine (hs p fun hin => ?_).trans hn
  have hsome : (m.dmem.get? p).isSome := by
    rcases hin with hin | hin
    · exact hrt.1.isSome_of_scratch (S' := onceFrame) (by omega) hin
    · exact (hw.elim (·.1) (·.1) : Mapped m.dmem (reg m .rdi) 4).isSome_of_inRange hin
  rw [hn] at hsome
  cases hsome

omit hI in
theorem OnceCallSpec.holed (h : OnceCallSpec rt S) : OnceCallSpec (rt.holed H) S := by
  rintro Stp σ f P Q hcl m ⟨hP, hpre⟩
  obtain ⟨hrt, hdf, hal, hw, hnw, hno, hrest⟩ := hpre
  obtain ⟨hH, σ0, rfl, hrt0⟩ := hrt.unholed
  have hpre0 : OncePre rt S σ0 f m :=
    ⟨hrt0, hdf, hal, hw, hnw, fun p hp => ⟨fun ho => (hno p hp).1 (Or.inl ho), (hno p hp).2⟩, hrest⟩
  -- The closure's entry at `rt` is one at `rt.holed H`.
  have hcb : ∀ m1, OnceCallback rt S σ0 m m1 → OnceCallback (rt.holed H) S (σ0.holed H) m m1 :=
    fun m1 hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.holed (OnceCallback.unmapped hpre0 hH hc)⟩
  refine (h Stp σ0 f (fun m' => m' = m) Q (fun m' hm' => by
    obtain rfl : m' = m := hm'
    intro m1 hc
    have hH1 := OnceCallback.unmapped hpre0 hH hc
    exact (hcl _ hP m1 (hcb m1 hc)).mono fun st hs => hs.imp_left fun ⟨hp, hs, ⟨hsv, h2⟩, hq⟩ =>
      ⟨hp, hs, ⟨⟨hsv.1, fun p hp hm => hsv.2 p (fun h => h.elim hp fun h => by
        rw [hH1 p h] at hm; cases hm) hm⟩, h2⟩, hq⟩) m ⟨rfl, hpre0⟩).mono fun st hst => ?_
  refine hst.imp_left fun ⟨hpc, hsp, hsv, hdf', h3, h0, hk⟩ => ⟨hpc, hsp, ⟨hsv.1, fun p hp => hsv.2 p fun h => hp (.inl h)⟩, hdf', fun hw3 => ?_, h0, hk⟩
  obtain ⟨m1, m2, hc, hr⟩ := h3 hw3
  exact ⟨m1, m2, hcb m1 hc, ⟨⟨hr.1.1.1, fun p hp => hr.1.1.2 p fun h => hp (.inl h)⟩, hr.1.2⟩, hr.2⟩

end

end

end ProverAsm.Runtime
