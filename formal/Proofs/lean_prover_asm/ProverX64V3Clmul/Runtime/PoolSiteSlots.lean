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
- `OffLiveOn σ P`: the bytes `P` in no live heap block of `σ`; `SlotsOffLive` is it for the slots,
  which `finish`'s caller carries along its run (the slots are `.rodata`: mapped and none of the
  runtime's, so no block handed out holds one).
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
