module

public import ProverAsm.Commit.X64.Keep.FirstData
import ProverAsm.Heavy

/-!
# Where the sink's read-only memory is at `commit_keeping`'s start

The Merkle sink reads three objects that `CommitPre` does not place: `absorb`'s tables other than the round constants,
the `call_mut` slot of the vtable that `OnceLock::initialize` passes, and the GOT slot of `__errno_location`.
`ReadPlaced` is their placement, one field for each object. It says no byte of the contents: that is `ReadImage`.

- `ReadOff`: the bytes of one region are off all that the fragment writes, off the runtime's GOT slots, and off the
  statics that a dispatch reads.
- `ReadOff.of_shared`: `ReadOff` from the clauses that `CommitPre` has for each of its own read-only regions, such as
  the round constants. So a caller that knows these clauses for one more region gets `ReadOff` of it.
- `sinkRo`: these objects, with the round constants. `commitSinkSlot`: the `call` slot of the sink's vtable. That the
  slot is none of `sinkRo`, and `IN_TASK`'s byte neither, are two more fields.
- `ReadPlaced.start`, `ReadPlaced.got`, `ReadPlaced.statics`: the premises `ReadStart`, `ReadGot` and `ReadStatics`.

`CommitPre` gives a part, and `ReadPlaced` does not ask it: the `call_mut` slot is data memory (`slot_mapped`), and with
two threads or more the GOT slot of `__errno_location` is placed (`errno_start`), but not off the statics.

No theorem gives `ReadPlaced`. The code before directive 3267 has no run that ends in `CommitPre`, and `EntryPre` says
nothing of the read-only sections.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes of the region `r` are off what the run changes or shares**, at the start `m0`: `off` what the fragment
writes (`OffStart`), apart from the runtime's GOT slots (`got`), off the statics that a dispatch reads (`statics`). -/
structure ReadOff (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (r : BitVec 64 × Nat) : Prop where
  off : ∀ q, InRange r.1 r.2 q → OffStart S σ0 T pool wp sc m0 q
  got : GotApart r.1 r.2
  statics : ∀ q, InRange r.1 r.2 q → OffStatics cell q

/-- **What the sink's code only reads of the linked file**: `absorb`'s tables, the `call_mut` slot and the GOT slot of
`__errno_location`. -/
def sinkRo : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot, (gotAddr "__errno_location", 8)]

/-- The `call` slot of the sink's vtable, 8 bytes. -/
def commitSinkSlot : BitVec 64 × Nat := (addrOf commitSinkVtableLabel + BitVec.ofNat 64 vtableCall, 8)

/-- **The placement of the sink's read-only memory** at the start `m0`, one field for each object:

- `tab`: `absorb`'s tables other than the round constants, data memory and `ReadOff`;
- `slot`: the `call_mut` slot, `ReadOff`;
- `errno`: the GOT slot of `__errno_location` with one thread, data memory and `ReadOff`;
- `errnoStatics`: with two threads or more, that slot is off the statics that a dispatch reads;
- `sinkVt`: the `call` slot of the sink's vtable is in none of these objects;
- `inTask`: the dispatcher's `IN_TASK` byte is in none of them, and not in that slot. -/
structure ReadPlaced (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    Mapped m0.dmem (Kraken.label! t.1).toBitVec t.2.length ∧
      ReadOff S σ0 T pool wp cell sc m0 ((Kraken.label! t.1).toBitVec, t.2.length)
  slot : ReadOff S σ0 T pool wp cell sc m0 claimOnceSlot
  errno : T < 2 → Mapped m0.dmem (gotAddr "__errno_location") 8 ∧
    ReadOff S σ0 T pool wp cell sc m0 (gotAddr "__errno_location", 8)
  errnoStatics : 2 ≤ T → ∀ q, InRange (gotAddr "__errno_location") 8 q → OffStatics cell q
  sinkVt : ∀ q, InRange commitSinkSlot.1 8 q → ¬ InRegions sinkRo q
  inTask : ¬ InRegions (commitSinkSlot :: sinkRo) (sc.tbs 0 + addrOf inTaskDtpoffLabel)

variable {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {m0 : MachineData}

theorem ReadPlaced.start (h : ReadPlaced S σ0 T pool wp cell sc m0) : ReadStart S σ0 T pool wp sc m0 where
  tab t ht hl q hq := ⟨mapped_at (h.tab t ht hl).1 hq, (h.tab t ht hl).2.off q hq⟩
  slot := h.slot.off
  errno hT q hq := ⟨mapped_at (h.errno hT).1 hq, (h.errno hT).2.off q hq⟩

theorem ReadPlaced.got (h : ReadPlaced S σ0 T pool wp cell sc m0) : ReadGot T :=
  ⟨fun t ht hl ↦ (h.tab t ht hl).2.got, h.slot.got, fun hT ↦ (h.errno hT).2.got⟩

theorem ReadPlaced.statics (h : ReadPlaced S σ0 T pool wp cell sc m0) : ReadStatics cell :=
  ⟨fun t ht hl ↦ (h.tab t ht hl).2.statics, h.slot.statics, fun q hq ↦
    (Nat.lt_or_ge T 2).elim (fun hT ↦ (h.errno hT).2.statics q hq) fun hT ↦ h.errnoStatics hT q hq⟩

/-- **One more read-only region is placed by the clauses that `CommitPre` has for its own**: off the stack, none of the
runtime's and apart from its GOT slots (`Regions`), in no worker's scratch (`ScratchPre`), none of what a dispatch or a
worker uses (`SharedApart`), and off the frame. -/
theorem ReadOff.of_shared {r : BitVec 64 × Nat} (hS : S ≤ (rspOf m0).toNat) (hO : OffStack m0 S r.1 r.2)
    (ho : ∀ i < r.2, ¬ σ0.own (r.1 + BitVec.ofNat 64 i)) (hg : GotApart r.1 r.2)
    (hsc : ∀ q, InRange r.1 r.2 q → ¬ InRegions (sc.regions T) q)
    (hsh : ∀ q, DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q → ¬ InRange r.1 r.2 q)
    (hfr : ∀ q, InRange r.1 r.2 q → ¬ Fragment.InFrag m0 2888 q) :
    ReadOff S σ0 T pool wp cell sc m0 r where
  off q hq := by
    refine ⟨fun hs ↦ ?_, fun h ↦ ?_, hsc q hq, ?_, hfr q hq⟩
    · obtain ⟨hnw, hap⟩ := hO
      have hsub := Fragment.sub_toNat hS
      have hl := (rspOf m0).isLt
      have hs : InRange (rspOf m0 - BitVec.ofNat 64 S) S q := hs
      rw [inRange_iff (by rw [hsub]; omega)] at hs
      rw [inRange_iff hnw] at hq
      unfold Apart at hap
      omega
    · have h1 := ho _ hq
      rw [← eq_add_of_inRange hq] at h1
      exact h1 h
    · rintro (h | ⟨hT, h | ⟨i, -, hi, h⟩⟩)
      · exact hsh q (.inl (.inl h)) hq
      · exact hsh q (.inr (.inr ⟨hT, h⟩)) hq
      · exact hsh q (.inr (.inl ⟨i, hi, .inr h⟩)) hq
  got := hg
  statics q hq := by
    refine ⟨?_, fun h ↦ hsh q (.inl (.inr (.inr (.inr (.inr h))))) hq⟩
    rintro (h | h | h)
    · exact hsh q (.inl (.inr (.inl h))) hq
    · exact hsh q (.inl (.inr (.inr (.inl h)))) hq
    · exact hsh q (.inl (.inr (.inr (.inr (.inl h))))) hq

end

/-- The `call_mut` slot is data memory at the start: `CommitPre` has its word. -/
theorem slot_mapped [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : Mapped m0.dmem claimOnceSlot.1 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, hvt, -⟩ := h
  exact hvt.1.1

end

#guard_axioms ReadPlaced.start
#guard_axioms ReadPlaced.got
#guard_axioms ReadPlaced.statics
#guard_axioms ReadOff.of_shared
#guard_axioms slot_mapped

end ProverAsm.Commit.X64.Keep
