module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Args
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# What the states with two threads share

`TwoState.lean` has the memory, `Args.lean` the clauses of a call on arguments in `Area`. The states with live heap blocks (`Heap.lean`, `Near.lean`) and those of the Keccak prover take from here:

- `Read`: a region of the image that the program only reads, a GOT slot that the runtime does not use among them. `read_tables`, `read_vtables`, `read_jump`, `read_index`, `errno_read` give it
  for the image's objects; `still_tables`, `still_vtables`, `still_index` give the stronger `Still`, which no GOT slot meets;
- `CalmAt`, `HeapRegs`: a call's regions, at a runtime state `σ`;
- `scratchPre`, `scratch_off`: the threads' scratches are off such regions and off the stack.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- A byte of a call's data: no dispatch and no worker uses it, and the runtime does not own it. -/
def CalmAt (σ : RtState) (q : BitVec 64) : Prop := ¬ Busy q ∧ ¬ σ.own q ∧ 0x10000000 ≤ q.toNat ∧ q.toNat < 0x28000000

/-- **A call's regions**, off the stack from `lo` to the return address at `R`, pairwise apart. -/
structure HeapRegs (σ : RtState) (rs : List (BitVec 64 × Nat)) (lo R : Nat) : Prop where
  calm : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → CalmAt σ q
  place : ∀ r ∈ rs, 0x10000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧ (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- A region of the image that the program only reads, a GOT slot that the runtime does not use among them. -/
def Read [Kraken.Labels] (r : BitVec 64 × Nat) : Prop :=
  160 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x5000000 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ Busy q

end

public section

variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {L : List (BitVec 64 × Nat)} {m : MachineData} {S lo R : Nat}

/-! ## The image's objects -/

omit [Kraken.Labels] in
theorem tables_calm : ∀ t ∈ proveImageAll.tables, ∀ s ∈ busyStatics, s.1 ≠ t.1 := by decide +kernel

omit [Kraken.Labels] in
theorem slots_calm : ∀ v ∈ proveImageAll.slots, ∀ s ∈ busyStatics, s.1 ≠ v.1 := by decide +kernel

omit [Kraken.Labels] in
theorem jumps_calm : ∀ j ∈ proveImageAll.jumps, (∀ s ∈ busyStatics, s.1 ≠ j.1) ∧ 4 * j.2.length ≤ 0x4000 := by decide +kernel

omit [Kraken.Labels] in
theorem tls_calm : ∀ l ∈ proveImageAll.tls, ∀ s ∈ busyStatics, s.1 ≠ l := by decide +kernel

/-- A part of an object that is no static of the pool. -/
theorem still_part (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {o n : Nat}
    (hn : o + n ≤ 0x4000) : Still (addrOf l + BitVec.ofNat 64 o, n) := by
  obtain ⟨e, h3, h4⟩ := part_at hF hl hn
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun q h => ?_⟩
  have hw := win_of hF hl hn h
  have h1 := win_low hF hw
  exact ⟨h1, busy_win hq hw h1.2⟩

theorem still_obj (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {n : Nat}
    (hn : n ≤ 0x4000) : Still (addrOf l, n) := by
  have h := still_part hF hl hq (o := 0) (n := n) (by omega)
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

theorem still_tables (hF : HostFacts G C) {tb : List (Label × List UInt8)} (h : ∀ t ∈ tb, t ∈ proveImageAll.tables) :
    ∀ r ∈ tableRegions tb, Still r := fun r hr => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact still_obj hF (table_label (h t ht)) (tables_calm t (h t ht)) (prove_fits.tables t (h t ht))

theorem still_vtables (hF : HostFacts G C) {vs : List (Label × Label)}
    (h : ∀ v ∈ vs, (v.1, vtableCall, v.2) ∈ proveImageAll.slots) : ∀ r ∈ vtableRegions (dispatchVtables vs), Still r :=
  fun r hr => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  exact still_obj hF (slot_label (h v hv)) (slots_calm _ (h v hv)) (show vtableCall + 8 ≤ 0x4000 by decide)

theorem still_jump (hF : HostFacts G C) {j : Label × List Label} (h : j ∈ proveImageAll.jumps) :
    Still (addrOf j.1, 4 * j.2.length) := still_obj hF (jump_label h) (jumps_calm j h).1 (jumps_calm j h).2

theorem still_index (hF : HostFacts G C) {ls : List Label} (h : ∀ l ∈ ls, l ∈ proveImageAll.tls) :
    ∀ r ∈ tlsIndexRegions (ls.map addrOf), Still r := fun r hr => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
  exact still_obj hF (tls_label (h l hl)) (tls_calm l (h l hl)) (by decide)

theorem still_rc (hF : HostFacts G C) : Still (TranscriptTier.rcAddr, TranscriptTier.rcSize) :=
  still_obj hF (table_label rc_table) (tables_calm _ rc_table) (by decide)

/-- What is `Still` is only read. -/
theorem read_still (hF : HostFacts G C) {r : BitVec 64 × Nat} (h : Still r) : Read r :=
  ⟨Nat.le_trans (by decide) h.1, h.2.1, got_free hF fun q hq ↦ Nat.le_trans (by decide) (h.2.2 q hq).1.1, fun q hq ↦ (h.2.2 q hq).2⟩

theorem read_part (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {o n : Nat} (hn : o + n ≤ 0x4000) :
    Read (addrOf l + BitVec.ofNat 64 o, n) := read_still hF (still_part hF hl hq hn)

theorem read_obj (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {n : Nat} (hn : n ≤ 0x4000) : Read (addrOf l, n) :=
  read_still hF (still_obj hF hl hq hn)

theorem read_tables (hF : HostFacts G C) {tb : List (Label × List UInt8)} (h : ∀ t ∈ tb, t ∈ proveImageAll.tables) : ∀ r ∈ tableRegions tb, Read r := fun r hr ↦
  read_still hF (still_tables hF h r hr)

theorem read_vtables (hF : HostFacts G C) {vs : List (Label × Label)} (h : ∀ v ∈ vs, (v.1, vtableCall, v.2) ∈ proveImageAll.slots) :
    ∀ r ∈ vtableRegions (dispatchVtables vs), Read r := fun r hr ↦ read_still hF (still_vtables hF h r hr)

theorem read_jump (hF : HostFacts G C) {j : Label × List Label} (h : j ∈ proveImageAll.jumps) : Read (addrOf j.1, 4 * j.2.length) :=
  read_still hF (still_jump hF h)

theorem read_index (hF : HostFacts G C) {ls : List Label} (h : ∀ l ∈ ls, l ∈ proveImageAll.tls) : ∀ r ∈ tlsIndexRegions (ls.map addrOf), Read r := fun r hr ↦
  read_still hF (still_index hF h r hr)

/-- The GOT slot of `__errno_location`. -/
theorem errno_at (hF : HostFacts G C) : (gotAddr "__errno_location").toNat = G "__errno_location" ∧
    160 ≤ G "__errno_location" ∧ G "__errno_location" + 8 ≤ 4744 := by
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  rw [e, nat_ofNat (by omega)]
  exact ⟨rfl, h1, h2⟩

theorem errno_read (hF : HostFacts G C) : Read (gotAddr "__errno_location", 8) := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun l hl i hi h ↦ ?_, fun q hq hb ↦ ?_⟩
  · obtain ⟨e', h3, h4⟩ := hF.slot l (List.mem_append_right _ hl)
    have hne : ("__errno_location" : Label) ≠ l := fun h ↦ absurd hl (h ▸ by decide +kernel)
    have h5 := (hF.slots "__errno_location" (by decide +kernel) l (List.mem_append_right _ hl)).resolve_left hne
    have := (NativeRustcX64.Sym.inRange_iff (by dsimp only; omega)).mp h
    rw [e', nat_add (by omega)] at this
    dsimp only at this
    omega
  · have := (NativeRustcX64.Sym.inRange_iff (by dsimp only; omega)).mp hq
    dsimp only at this
    rcases hb with (hb | hb | hb | hb) | hb | ⟨s, -, hw⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := (win_low hF hw).1
      omega

/-! ## The scratches -/

/-- No scratch has a byte of regions that are calm, of `IN_TASK` or that are only read. -/
theorem scratchPre (hT : ThreadFacts C) (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ r = (itT, 1) ∨ Read r) : ScratchPre 2 (scW C) L := fun q hq ⟨r, h, hin⟩ ↦ by
  rcases hL r h with h | rfl | h
  · exact (h q hin).1 (scratch_busy hT hq)
  · obtain rfl : q = itT := byte_one hin
    exact it_scratch hT hq
  · exact h.2.2.2 q hin (scratch_busy hT hq)

/-- No scratch is on the stack. -/
theorem scratch_off (hT : ThreadFacts C) (hs : StackAt m S lo R) : ∀ r ∈ (scW C).regions 2, OffStack m S r.1 r.2 := fun r hr ↦ by
  have h1 := hs.low
  have h2 := hs.top
  have h3 := hs.room
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi : i < 2 := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · have h := local_block hT hi scratch_mem (q := tbE i + addrOf scratchDtpoffLabel) (by
      unfold InRange
      rw [BitVec.sub_self]
      decide)
    rw [← cell_eq hT] at h
    have h : (0x30000000 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x30000098) ∨
      (0x10000390 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x10000428) := h
    have hc : scratchCellBytes = 40 := rfl
    exact hs.off (by unfold NoWrap; dsimp only; omega) (by dsimp only; omega)
  · obtain rfl := List.mem_singleton.mp hr
    have hl : lineBlock ((scW C).lines i) = (0x40#64, 0) := rfl
    rw [hl]
    exact hs.off (by unfold NoWrap; decide) (.inl (by
      have : (0x40#64).toNat = 0x40 := rfl
      dsimp only
      omega))

/-- **The round constants**, in the memory with a call's data. -/
theorem rc_at [End] {es : List Ent} (hF : HostFacts G C) (hD : Data es) : TranscriptTier.RcAt (dT G C es) := ((file_at hF hD).table _ rc_table).1

end

#guard_axioms read_still
#guard_axioms errno_read
#guard_axioms scratchPre
#guard_axioms scratch_off

end ProverAsm.Witness.TwoState
