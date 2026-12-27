module

public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# A runtime that holds the image's bytes

The code before the commitment must leave the loaded image as it is: the image's bytes keep their values, and they are
none of the runtime's memory, in no live heap block and off the stack. The contracts of that code do not say so: a
contract says that a call changes only the runtime's memory, the stack and some objects, and nothing says that the
image's bytes are none of these at a later call.

**The idea.** Each of those contracts holds for each `Runtime`. `Runtime.hold F d₀` is the runtime `rt` that also owns
the bytes `F`, and whose invariant says that they are as in the memory `d₀`. A runtime's invariant may speak of all
bytes that its state owns (`Runtime.inv_frame`), so this is a runtime. The code does not write the runtime's memory, so
its proof at this runtime carries `F` through each call. At each state with `RtPre` (`HeldAt`), the bytes `F` are as in
`d₀`, data memory, off `rt`'s own memory, off the live blocks, off the stack and off the GOT slots.

- `RtState.hold`, `Runtime.hold`, `Held`, `HeldAt`: the state, the runtime, and the facts.
- `RtPre.hold`, `RtPre.unhold`: a call's precondition at the one runtime and at the other.
- `RtPostRel.hold`, `RtPostRel.unhold`: the same for what a call leaves.

What this does not give: a contract that says less than `RtPostRel` of the runtime at its end can lose `F` there.
`OnceReturn` does: it does not say that the runtime's memory stays mapped. So `OnceCallSpec` has no such form here.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-! ## The state and the runtime -/

/-- The state `σ` that also owns the bytes `F`. -/
def RtState.hold (σ : RtState) (F : BitVec 64 → Prop) : RtState := { σ with own := fun q ↦ σ.own q ∨ F q }

/-- **The bytes `F` are held** in the memory `d` with the runtime at `σ`: they are as in `d₀`, data memory, none of the
runtime's, and in no live heap block. -/
structure Held (F : BitVec 64 → Prop) (d₀ : DataMem) (σ : RtState) (d : DataMem) : Prop where
  same : ∀ q, F q → d.get? q = d₀.get? q
  mapped : ∀ q, F q → (d₀.get? q).isSome
  own : ∀ q, F q → ¬ σ.own q
  live : ∀ b ∈ σ.live, ∀ i < b.2, ¬ F (b.1 + BitVec.ofNat 64 i)

/-- **The runtime `rt` that also owns the bytes `F`**, which stay as in `d₀`. -/
def Runtime.hold (rt : Runtime) (F : BitVec 64 → Prop) (d₀ : DataMem) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ r : RtState, σ = r.hold F ∧ rt.Inv r d ∧ Held F d₀ r d
  inv_frame := by
    rintro _ d d' ⟨r, rfl, h, hH⟩ hd
    exact ⟨r, rfl, rt.inv_frame r d d' h fun p hp ↦ hd p (.inl hp),
      ⟨fun q hq ↦ (hd q (.inr hq)).trans (hH.same q hq), hH.mapped, hH.own, hH.live⟩⟩
  inv_rec := by
    rintro _ d ⟨r, rfl, h, -⟩ i hi ht
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec r d h i hi ht
    exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun hv ↦ ⟨fun q hq ↦ .inl ((h4 hv).1 q hq), (h4 hv).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨r, rfl, h, -⟩ ⟨r', rfl, h', -⟩
    exact rt.inv_tls r r' d h h'

section
variable {F : BitVec 64 → Prop} {d₀ d : DataMem} {σ : RtState}

theorem Held.isSome (h : Held F d₀ σ d) {q : BitVec 64} (hq : F q) : (d.get? q).isSome := by
  rw [h.same q hq]
  exact h.mapped q hq

/-- A held byte is not one that a call may take. -/
theorem Held.not_new (h : Held F d₀ σ d) {q : BitVec 64} (hq : F q) : ¬ (σ.own q ∨ (d.get? q).isNone) := fun hn ↦ by
  rcases hn with hn | hn
  · exact h.own q hq hn
  · have hm := h.isSome hq
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm

/-- The byte `q` of a range, as its base and an offset. -/
theorem range_offset {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A held byte is in no live block. -/
theorem Held.not_live (h : Held F d₀ σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {q : BitVec 64} (hq : F q) :
    ¬ InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨i, hi, rfl⟩ := range_offset hin
  exact h.live b hb i hi hq

end

/-! ## At a call -/

section
variable [Kraken.Labels]

/-- **The bytes `F` at a call** from `m` with the runtime at `σ` and `S` bytes of stack: held, off the call's stack and
off the runtime's GOT slots. -/
structure HeldAt (F : BitVec 64 → Prop) (d₀ : DataMem) (S : Nat) (σ : RtState) (m : MachineData) : Prop extends
    Held F d₀ σ m.dmem where
  stack : ∀ q, F q → ¬ scratchRet m S q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ F (gotAddr l + BitVec.ofNat 64 i)

variable {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S : Nat} {σ σ' : RtState} {m m' : MachineData}
  {G Rel : BitVec 64 → Prop}

/-- A held byte is off the scratch stack. -/
theorem HeldAt.not_scratch (h : HeldAt F d₀ S σ m) {q : BitVec 64} (hq : F q) : ¬ scratch m S q := fun hs ↦
  h.stack q hq (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))

/-- **A call's precondition at the runtime that holds `F`.** -/
theorem RtPre.hold (h : RtPre rt S σ m) (hF : HeldAt F d₀ S σ m) : RtPre (rt.hold F d₀) S (σ.hold F) m := by
  obtain ⟨h1, h2, ⟨h3, h4, h5⟩, h6, ⟨h7, h8, h9⟩, h10⟩ := h
  exact ⟨h1, ⟨σ, rfl, h2, hF.toHeld⟩, ⟨fun b hb i hi ho ↦ ho.elim (h3 b hb i hi) (hF.live b hb i hi), h4, h5⟩,
    fun q hq ho ↦ ho.elim (h6 q hq) fun hf ↦ hF.stack q hf hq,
    ⟨fun l hl ↦ ⟨(h7 l hl).1, (h7 l hl).2.1, fun i hi ho ↦ ho.elim ((h7 l hl).2.2 i hi) (hF.got l hl i hi)⟩, h8, h9⟩,
    h10⟩

/-- **At a call from the runtime that holds `F`, the bytes `F` are held.** -/
theorem RtPre.unhold (h : RtPre (rt.hold F d₀) S σ m) : ∃ r : RtState, σ = r.hold F ∧ RtPre rt S r m ∧
    HeldAt F d₀ S r m := by
  obtain ⟨h1, ⟨r, rfl, h2, hH⟩, ⟨h3, h4, h5⟩, h6, ⟨h7, h8, h9⟩, h10⟩ := h
  exact ⟨r, rfl, ⟨h1, h2, ⟨fun b hb i hi ho ↦ h3 b hb i hi (.inl ho), h4, h5⟩, fun q hq ho ↦ h6 q hq (.inl ho),
    ⟨fun l hl ↦ ⟨(h7 l hl).1, (h7 l hl).2.1, fun i hi ho ↦ (h7 l hl).2.2 i hi (.inl ho)⟩, h8, h9⟩, h10⟩,
    { toHeld := hH
      stack := fun q hf hq ↦ h6 q hq (.inr hf)
      got := fun l hl i hi hf ↦ (h7 l hl).2.2 i hi (.inr hf) }⟩

/-! ## After a call -/

/-- **What a call leaves, at the runtime that holds `F`**: from what it leaves at `rt`, if the caller gives no byte of
`F` and no live block after the call has one. -/
theorem RtPostRel.hold (h : RtPostRel rt S σ σ' G Rel m m') (hF : HeldAt F d₀ S σ m) (hG : ∀ q, F q → ¬ G q)
    (hl : ∀ b ∈ σ'.live, ∀ i < b.2, ¬ F (b.1 + BitVec.ofNat 64 i)) :
    RtPostRel (rt.hold F d₀) S (σ.hold F) (σ'.hold F) G Rel m m' := by
  obtain ⟨⟨h1, h2⟩, h3, ⟨h4, h5, h6⟩, h7, h8, ⟨h9, h10, h11⟩, h12⟩ := h
  have hn : ∀ q, F q → ¬ (σ.own q ∨ (m.dmem.get? q).isNone ∨ G q) := fun q hq hx ↦
    hx.elim (hF.own q hq) fun hx ↦ hx.elim (fun hx ↦ hF.not_new hq (.inr hx)) (hG q hq)
  have hsame : ∀ q, F q → m'.dmem.get? q = d₀.get? q := fun q hq ↦ (h7 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact hn q hq (.inl hx)
    · exact hF.not_scratch hq hx
    · exact hn q hq (.inr (.inr hx))
    · exact hn q hq (.inr (.inl hx))).trans (hF.same q hq)
  refine ⟨⟨h1, fun q hq ↦ h2 q fun hx ↦ hq (hx.imp_left .inl)⟩,
    ⟨σ', rfl, h3, hsame, hF.mapped, fun q hq ho ↦ hn q hq (h8 q ho), hl⟩,
    ⟨fun b hb i hi ho ↦ ho.elim (h4 b hb i hi) (hl b hb i hi), h5, h6⟩,
    fun q hq ↦ h7 q fun hx ↦ hq (hx.imp_left .inl), ?_,
    ⟨fun l hl ↦ ⟨(h9 l hl).1, (h9 l hl).2.1, fun i hi ho ↦ ho.elim ((h9 l hl).2.2 i hi) (hF.got l hl i hi)⟩, h10, h11⟩,
    h12⟩
  exact fun q hx ↦ hx.elim (fun hx ↦ (h8 q hx).imp_left .inl) fun hx ↦ .inl (.inr hx)

/-- **What a call from the runtime that holds `F` leaves, at `rt`**, with `F` held after it. -/
theorem RtPostRel.unhold (h : RtPostRel (rt.hold F d₀) S (σ.hold F) σ' G Rel m m') (hF : HeldAt F d₀ S σ m) :
    ∃ r : RtState, σ' = r.hold F ∧ RtPostRel rt S σ r G Rel m m' ∧
      Held F d₀ r m'.dmem := by
  obtain ⟨⟨h1, h2⟩, ⟨r, rfl, h3, hH⟩, ⟨h4, h5, h6⟩, h7, h8, ⟨h9, h10, h11⟩, h12⟩ := h
  refine ⟨r, rfl, ⟨⟨h1, fun q hq hm ↦ ?_⟩, h3, ⟨fun b hb i hi ho ↦ h4 b hb i hi (.inl ho), h5, h6⟩, fun q hq ↦ ?_,
    fun q ho ↦ ?_, ⟨fun l hl ↦ ⟨(h9 l hl).1, (h9 l hl).2.1, fun i hi ho ↦ (h9 l hl).2.2 i hi (.inl ho)⟩, h10, h11⟩,
    h12⟩, hH⟩
  · by_cases hf : F q
    · exact hH.isSome hf
    · exact h2 q (fun hx ↦ hq (hx.imp_left fun hx ↦ hx.resolve_right hf)) hm
  · by_cases hf : F q
    · exact (hH.same q hf).trans (hF.same q hf).symm
    · exact h7 q fun hx ↦ hq (hx.imp_left fun hx ↦ hx.resolve_right hf)
  · exact (h8 q (.inl ho)).imp_left fun hx ↦ hx.resolve_right fun hf ↦ hH.own q hf ho

/-- **`F` is held after a call** that gives the runtime no byte of it, if no live block after the call has one. -/
theorem RtPostRel.held (h : RtPostRel rt S σ σ' G Rel m m') (hF : HeldAt F d₀ S σ m) (hG : ∀ q, F q → ¬ G q)
    (hl : ∀ b ∈ σ'.live, ∀ i < b.2, ¬ F (b.1 + BitVec.ofNat 64 i)) : Held F d₀ σ' m'.dmem := by
  obtain ⟨-, ⟨r, -, -, hH⟩, -⟩ := h.hold hF hG hl
  exact ⟨hH.same, hH.mapped, fun q hq ho ↦ (h.2.2.2.2.1 q ho).elim (hF.own q hq) fun hx ↦
    hx.elim (fun hx ↦ hF.not_new hq (.inr hx)) (hG q hq), hl⟩

omit [Kraken.Labels] in
/-- **`F` is held after a step that calls nothing**: the runtime's state is the same, and the written bytes `W` are none
of `F`. -/
theorem Held.frame {W : BitVec 64 → Prop} {d d' : DataMem} (h : Held F d₀ σ d) (hs : SameOutside d d' W)
    (hW : ∀ q, F q → ¬ W q) : Held F d₀ σ d' :=
  ⟨fun q hq ↦ (hs q (hW q hq)).trans (h.same q hq), h.mapped, h.own, h.live⟩

/-- **`F` at a call inside another one**: the inner call's stack is in the outer one's. -/
theorem HeldAt.inner {S' : Nat} (hF : HeldAt F d₀ S σ m) (h : Held F d₀ σ' m'.dmem)
    (hs : ∀ q, scratchRet m' S' q → scratchRet m S q) : HeldAt F d₀ S' σ' m' :=
  { toHeld := h, stack := fun q hq hx ↦ hF.stack q hq (hs q hx), got := hF.got }

end

end

#guard_axioms RtPre.hold
#guard_axioms RtPre.unhold
#guard_axioms RtPostRel.hold
#guard_axioms RtPostRel.unhold
#guard_axioms RtPostRel.held

end ProverAsm.Runtime
