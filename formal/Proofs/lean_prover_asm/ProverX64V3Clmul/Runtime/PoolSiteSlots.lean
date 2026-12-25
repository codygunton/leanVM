module

public import ProverX64V3Clmul.Runtime.PoolSiteInv

/-!
# `finish`'s vtable slots off `IN_TASK` and the workers' scratches

`finish` publishes two jobs, the fixups' (vtable `fixVt`) and the count pass's (`cntVt`); each
dispatch reads its vtable's `call` slot (`vtableCall`, 8 bytes, `.rodata`). `finish`'s proof needs
each slot apart from `IN_TASK`'s byte, and the count pass's slot in no worker's scratch
(`InScratch`: the `SCRATCH` cell and its lines).

- `TlsLayout.fixVtIt`, `TlsLayout.cntVtIt`: the slots are not `IN_TASK`'s byte (`TlsLayout.finSlots`,
  a fact about addresses).
- `cntVtScr`: the count pass's slot is in no worker's scratch. Its cells by `TlsLayout.finSlots`; its
  lines because the slots are in no live heap block (`SlotsOffLive`), a fact of the state.
- `SlotsOffLive` is an invariant, as `OffLive` is (`PoolSiteInv`): `OffLiveOn` is "the bytes `P` in
  no live block" for any bytes `P` that are mapped and none of the runtime's, with the steps
  `OffLiveOn.of_new` (any step whose new blocks are `FromRt`), `of_sub`, `of_rtStep`, `of_handed`,
  `of_allocated`, `of_regrown`. The slots are `.rodata`: mapped and none of the runtime's, as
  `finish`'s environment states them. At the pool's and the topology's setup the step is `of_new`
  with that setup's named premise (`OffLive.of_init`'s `hnew`, its first half).
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **The bytes `P` are in no live heap block** of `σ`. -/
def OffLiveOn (σ : RtState) (P : BitVec 64 → Prop) : Prop :=
  ∀ q, P q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

section
variable [Kraken.Labels]

/-- The `call` slots of `finish`'s two jobs' vtables. -/
def FinSlots (q : BitVec 64) : Prop :=
  InRange (addrOf fixVt + BitVec.ofNat 64 vtableCall) 8 q ∨
    InRange (addrOf cntVt + BitVec.ofNat 64 vtableCall) 8 q

/-- **`finish`'s vtable slots in no live heap block.** -/
abbrev SlotsOffLive (σ : RtState) : Prop := OffLiveOn σ FinSlots

end

section
variable [Kraken.Labels] {σ σ' : RtState} {P : BitVec 64 → Prop} {d : DataMem}

/-! ## The invariant -/

omit [Kraken.Labels] in
/-- **`OffLiveOn` across a step whose new live blocks are `FromRt`**, the bytes `P` mapped and none of
the runtime's before it. -/
theorem OffLiveOn.of_new (h : OffLiveOn σ P) (hfix : ∀ q, P q → (d.get? q).isSome ∧ ¬ σ.own q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → FromRt σ d q) : OffLiveOn σ' P := by
  intro q hq b hb hin
  by_cases hold : b ∈ σ.live
  · exact h q hq b hold hin
  · rcases hnew b hb hold q hin with ho | hn | ⟨b0, hb0, hin0⟩
    · exact (hfix q hq).2 ho
    · have hs := (hfix q hq).1
      rw [Option.isNone_iff_eq_none.mp hn] at hs
      cases hs
    · exact h q hq b0 hb0 hin0

omit [Kraken.Labels] in
/-- **`OffLiveOn` across a step that adds no live block.** -/
theorem OffLiveOn.of_sub (h : OffLiveOn σ P) (hsub : ∀ b ∈ σ'.live, b ∈ σ.live) : OffLiveOn σ' P :=
  fun q hq b hb ↦ h q hq b (hsub b hb)

/-- **`OffLiveOn` across a dispatch** (`RtStep`, from `m`, the scratches holding `lines`). -/
theorem OffLiveOn.of_rtStep {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (h : OffLiveOn σ P)
    (htls : TlsScratch σ T tbs off lines m.dmem) (hfix : ∀ q, P q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hs : RtStep rt T tbs off σ lines σ' lines' m m') : OffLiveOn σ' P :=
  h.of_new hfix fun b hb hn q hq ↦ fromRt_of_rtMem htls (hs.2.2.2.2.2 b hb hn q hq)

omit [Kraken.Labels] in
/-- **`OffLiveOn` across a step that hands out one block** `(p, n)` (`Handed`, from the runtime's
memory, unmapped bytes or the bytes `G`, each in a block live before), the other live blocks live
before. -/
theorem OffLiveOn.of_handed {S : Nat} {G : BitVec 64 → Prop} {m m' : MachineData} {p : BitVec 64}
    {n : Nat} (h : OffLiveOn σ P) (hfix : ∀ q, P q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hG : ∀ q, G q → ∃ b ∈ σ.live, InRange b.1 b.2 q) (hd : Handed S σ σ' G m m' p n)
    (hlive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b = (p, n)) : OffLiveOn σ' P :=
  h.of_new hfix fun b hb hn q hq ↦ by
    rcases hlive b hb with h1 | rfl
    · exact absurd h1 hn
    · have hi : (q - p).toNat < n := hq
      have hx := (hd.2.2 _ hi).1
      rw [eq_add_off] at hx
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (hG q hx))

/-- **`OffLiveOn` across an allocation** (`Allocated`). -/
theorem OffLiveOn.of_allocated {rt : Runtime} {S : Nat} {m m' : MachineData} {p : BitVec 64} {n : Nat}
    {al : BitVec 64 → Prop} (h : OffLiveOn σ P) (hfix : ∀ q, P q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (ha : Allocated rt S σ σ' m m' p n al) : OffLiveOn σ' P := by
  rcases ha.2.1 with ⟨-, hl⟩ | ⟨-, hd, -, hl⟩
  · exact h.of_sub fun b hb ↦ by rw [hl] at hb; exact hb
  · exact h.of_handed hfix (G := fun _ ↦ False) (fun _ hq ↦ False.elim hq) hd fun b hb ↦ by
      rw [hl, List.mem_cons] at hb
      exact hb.symm

omit [Kraken.Labels] in
/-- **`OffLiveOn` across a moving `realloc`** of the live block `(p0, n0)` to `(q, n)`. -/
theorem OffLiveOn.of_regrown {S : Nat} {m m' : MachineData} {p0 q : BitVec 64} {n0 n : Nat}
    (h : OffLiveOn σ P) (hfix : ∀ q, P q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hp0 : (p0, n0) ∈ σ.live) (hd : Handed S σ σ' (InRange p0 n0) m m' q n)
    (hl : σ'.live = (q, n) :: σ.live.erase (p0, n0)) : OffLiveOn σ' P :=
  h.of_handed hfix (fun x hx ↦ ⟨_, hp0, hx⟩) hd fun b hb ↦ by
    rw [hl, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact .inr rfl
    · exact .inl (List.mem_of_mem_erase hb)

end

/-! ## The slots at `finish` -/

section
variable [Kraken.Labels] {T : Nat} {it cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}

/-- **The fixups' vtable slot is not `IN_TASK`'s byte.** -/
theorem TlsLayout.fixVtIt (h : TlsLayout T it cell tbs off) :
    ∀ i < 8, ¬ InRange it 1 (addrOf fixVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
  fun _ hi ↦ (h.finSlots _ (.inl (inRange_add (by decide) hi))).1

/-- **The count pass's vtable slot is not `IN_TASK`'s byte.** -/
theorem TlsLayout.cntVtIt (h : TlsLayout T it cell tbs off) :
    ∀ i < 8, ¬ InRange it 1 (addrOf cntVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
  fun _ hi ↦ (h.finSlots _ (.inr (inRange_add (by decide) hi))).1

/-- **The count pass's vtable slot is in no worker's scratch**: not in a `SCRATCH` cell
(`TlsLayout`), and in no line, a line of a byte or more being live (`TlsScratch`) and the slot in no
live block (`SlotsOffLive`). -/
theorem cntVtScr {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : TlsLayout T it cell tbs off) (htls : TlsScratch σ T tbs off lines d) (hs : SlotsOffLive σ) :
    ∀ i < 8, ∀ j < T,
      ¬ InScratch (scratchCell (tbs j) off) (lines j) (addrOf cntVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := by
  intro i hi j hj hsc
  have hq : FinSlots (addrOf cntVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
    .inr (inRange_add (by decide) hi)
  rcases hsc with hc | hl
  · exact (h.finSlots _ hq).2 j hj hc
  · exact not_line_of_offLive htls (hs _ hq) hj hl

end

end

end ProverX64V3Clmul.Runtime
