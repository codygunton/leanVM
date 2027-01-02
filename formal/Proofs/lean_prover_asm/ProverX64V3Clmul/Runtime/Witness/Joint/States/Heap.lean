module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Args
public import ProverX64V3Clmul.Runtime.Witness.Joint.Grants
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# Two threads, and a call whose blocks the library gave out

`TwoState.lean` has a state with a ready pool of two threads and free memory for a call's data. A call that takes heap blocks asks more: the blocks are live, and the runtime's invariant holds
with them. Here they are blocks of the model library itself:

- `Grown G C σ d bl`: the state of `TwoState.lean` after the allocations `bl`, with a call's data in `Area` and in these blocks. `grown` makes it, from the blocks' sizes and the data. So the
  invariant of the model library (`HeapInv`) holds, and its contracts speak of this state.
- `HeapRegs`: a call's regions, in `Area` or in the blocks.
- `Grown.rtPre`, `Grown.ready`, `Grown.regionsRo`, `Grown.shared`, `Grown.callees` and the others: the clauses of the contracts on such a state.

The host is a two-thread model: the C library is code on it, and the second thread is in the runtime's state. Nothing here uses where the library's code is.
-/

namespace ProverAsm.Witness.HeapState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (HeapInv bumpNext rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)

@[expose] public section

/-- The bump value of `TwoState.lean`'s heap. -/
abbrev bump0 : Nat := 0x10000510

/-- **The two-thread state after the allocations `bl`**, with a call's data. -/
structure Grown [Kraken.Labels] [End] (G C : Label → Nat) (σ : RtState) (d : DataMem) (bl : List (BitVec 64 × Nat)) : Prop where
  own' : ∀ q, σ.own q → sT.own q ∨ 0x40001000 ≤ q.toNat
  threads : SameThreads sT σ
  live : ∀ b, b ∈ σ.live ↔ b ∈ bl ∨ b ∈ sT.live
  apart : LiveApart σ d
  got : GotSlots σ d
  from' : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → sT.own q
  same : ∀ q, ¬ sT.own q → ¬ Area q → d.get? q = (dT G C []).get? q
  some : ∀ q : BitVec 64, q.toNat < 0x40001000 → (d.get? q).isSome

/-- A byte of a call's data: no dispatch and no worker uses it, and the runtime does not own it. -/
def CalmAt (σ : RtState) (q : BitVec 64) : Prop := ¬ Busy q ∧ ¬ σ.own q ∧ 0x10000000 ≤ q.toNat ∧ q.toNat < 0x28000000

/-- **A call's regions**, off the stack from `lo` to the return address at `R`, pairwise apart. -/
structure HeapRegs (σ : RtState) (rs : List (BitVec 64 × Nat)) (lo R : Nat) : Prop where
  calm : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → CalmAt σ q
  place : ∀ r ∈ rs, 0x10000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧ (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- A region that the program only reads. -/
def ReadOnly [Kraken.Labels] (r : BitVec 64 × Nat) : Prop := r.1.toNat + r.2 ≤ 0x5000000 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ Busy q

/-- The entry `e` is in the region `r`. -/
def Within (e r : BitVec 64 × Nat) : Prop := r.1.toNat ≤ e.1.toNat ∧ e.1.toNat + e.2 ≤ r.1.toNat + r.2

end

public section

/-! ## The state -/

theorem empty_data : Data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩, fun _ h ↦ absurd h List.not_mem_nil⟩

section
variable [Kraken.Labels] [End] {G C : Label → Nat}

/-- **The blocks of the sizes `ns`, and the data `es` in them and in `Area`.** -/
theorem grown (hF : HostFacts G C) {ns : List Nat} {es : List Ent} (h0 : ∀ n ∈ ns, 0 < n) (hn : nexts bump0 ns ≤ 0x1fffff00) (hlen : ∀ e ∈ es, e.2.2.length = e.2.1)
    (hlay : LayOk (es.map fun e ↦ (e.1, e.2.1)))
    (hp : ∀ e ∈ es, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨ ∃ b ∈ blocksAt bump0 ns, Within (e.1, e.2.1) b) :
    ∃ σ d, Grown G C σ d (blocksAt bump0 ns) ∧ HeapInv σ d (nexts bump0 ns) ∧ ∀ e ∈ es, HoldsAt d e.1 e.2.2 := by
  have hr := rtAt hF empty_data
  have hi : HeapInv sT (dT G C []) bump0 := (alloc_ok hF).2
  obtain ⟨σ, d, H⟩ := granted ns sT (dT G C []) bump0 hi hr.2.1 hr.2.2 h0 hn
  have bound : ∀ b ∈ blocksAt bump0 ns, b.1.toNat + b.2 ≤ 2 ^ 64 := fun b hb ↦ (H.apart.2.2 b ((H.live b).2 (.inl hb))).2.1
  -- a byte of an entry is in `Area` or in a block
  have ent : ∀ e ∈ es, ∀ q, InRange e.1 e.2.1 q → Area q ∨ ∃ b ∈ blocksAt bump0 ns, InRange b.1 b.2 q := fun e he q hq ↦ by
    rcases hp e he with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inl ⟨by omega, by omega⟩
    · have h3 := bound b hb
      dsimp only at h1 h2
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inr ⟨b, hb, (NativeRustcX64.Sym.inRange_iff h3).mpr (by omega)⟩
  have block : ∀ b ∈ blocksAt bump0 ns, ∀ q, InRange b.1 b.2 q → ¬ σ.own q ∧ sT.own q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact ⟨H.apart.1 b ((H.live b).2 (.inl hb)) i hi, H.from' b hb i hi⟩
  have out : ∀ q, (∀ e ∈ es, ¬ InRange e.1 e.2.1 q) → (storeAll d es).get? q = d.get? q := fun q h ↦ ProverAsm.Witness.Commit.get?_storeAll_out q es d fun e he i hi e' ↦ h e he (by
    rw [hlen e he] at hi
    exact e' ▸ ProverAsm.Runtime.inRange_add hi)
  have hown : ∀ q, σ.own q → (storeAll d es).get? q = d.get? q := fun q hq ↦ out q fun e he hx ↦ by
    rcases ent e he q hx with h | ⟨b, hb, h⟩
    · exact free_own hF (.inl h) (H.own q hq)
    · exact (block b hb q h).1 hq
  have hk : Kept d (storeAll d es) := storeAll_kept _ _ fun e he ↦ by
    rw [hlen e he]
    have h1 := hlay.1 (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    dsimp only at h1
    omega
  refine ⟨σ, storeAll d es, {
    own' := fun q hq ↦ .inl (H.own q hq)
    threads := H.threads
    live := H.live
    apart := ⟨H.apart.1, H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩
    got := ⟨fun l hl ↦ ⟨(H.got.1 l hl).1.of_agree fun i hi ↦ out _ fun e he hx ↦ ?_, (H.got.1 l hl).2⟩, H.got.2⟩
    from' := fun b hb q hq ↦ (block b hb q hq).2
    same := fun q hq ha ↦ (out q fun e he hx ↦ ?_).trans (H.same q hq)
    some := fun q hq ↦ hk q (H.kept q (dT_some empty_data hq)) }, H.inv.frame hown, holdsAt_storeAll es d hlen hlay⟩
  · obtain ⟨e', -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    have hq : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
      rw [e', nat_add (by omega)]
      omega
    rcases ent e he _ hx with h | ⟨b, hb, h⟩
    · unfold Area at h
      omega
    · have := own_at (block b hb _ h).2
      omega
  · rcases ent e he q hx with h | ⟨b, hb, h⟩
    · exact ha h
    · exact hq (block b hb q h).2

end

section
variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {d : DataMem} {S lo R : Nat} {bl rs ts L : List (BitVec 64 × Nat)} {m : MachineData} {q : BitVec 64}

theorem busy_low (hF : HostFacts G C) : ∀ l, Win l q → q.toNat < 0x5000000 := fun _ h ↦ (win_low hF h).2

theorem low_busy (hF : HostFacts G C) (h : Busy q) : q.toNat < 0x40001000 := by
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := win_low hF h
    omega

theorem tls_busy (hT : ThreadFacts C) {i : Nat} (hi : i < 2) (h : TlsByte (scW C) i q) : Busy q := by
  rcases h with h | h
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT] at h
    exact word_busy hT hi scratch_mem h
  · obtain ⟨l, hl, -, h⟩ := word_local h
    exact word_busy hT hi hl h

/-! ## What is only read -/

omit [Kraken.Labels] in
theorem tables_calm : ∀ t ∈ proveImageAll.tables, ∀ s ∈ busyStatics, s.1 ≠ t.1 := by decide +kernel

omit [Kraken.Labels] in
theorem slots_calm : ∀ v ∈ proveImageAll.slots, ∀ s ∈ busyStatics, s.1 ≠ v.1 := by decide +kernel

omit [Kraken.Labels] in
theorem callee_slots : ∀ v ∈ ProverAsm.Statement.Whir.X64.whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

omit [Kraken.Labels] in
theorem jumps_calm : ∀ j ∈ proveImageAll.jumps, (∀ s ∈ busyStatics, s.1 ≠ j.1) ∧ 4 * j.2.length ≤ 0x4000 := by decide +kernel

omit [Kraken.Labels] in
theorem tls_calm : ∀ l ∈ proveImageAll.tls, ∀ s ∈ busyStatics, s.1 ≠ l := by decide +kernel

/-- A part of an object that is no static of the pool. -/
theorem read_part (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {o n : Nat} (hn : o + n ≤ 0x4000) :
    ReadOnly (addrOf l + BitVec.ofNat 64 o, n) := by
  obtain ⟨e, h3, h4⟩ := part_at hF hl hn
  have win : ∀ q, InRange (addrOf l + BitVec.ofNat 64 o) n q → Win l q := fun q h ↦ win_of hF hl hn h
  exact ⟨by dsimp only; omega, got_free hF fun q h ↦ Nat.le_trans (by decide) (win_low hF (win q h)).1, fun q h ↦ busy_win hq (win q h) (win_low hF (win q h)).2⟩

theorem read_obj (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {n : Nat} (hn : n ≤ 0x4000) : ReadOnly (addrOf l, n) := by
  have h := read_part hF hl hq (o := 0) (n := n) (by omega)
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

theorem read_tables (hF : HostFacts G C) {tb : List (Label × List UInt8)} (h : ∀ t ∈ tb, t ∈ proveImageAll.tables) : ∀ r ∈ tableRegions tb, ReadOnly r := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact read_obj hF (table_label (h t ht)) (tables_calm t (h t ht)) (prove_fits.tables t (h t ht))

theorem read_vtables (hF : HostFacts G C) {vs : List (Label × Label)} (h : ∀ v ∈ vs, (v.1, vtableCall, v.2) ∈ proveImageAll.slots) :
    ∀ r ∈ vtableRegions (dispatchVtables vs), ReadOnly r := fun r hr ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  exact read_obj hF (slot_label (h v hv)) (slots_calm _ (h v hv)) (show vtableCall + 8 ≤ 0x4000 by decide)

theorem read_jump (hF : HostFacts G C) {j : Label × List Label} (h : j ∈ proveImageAll.jumps) : ReadOnly (addrOf j.1, 4 * j.2.length) :=
  read_obj hF (jump_label h) (jumps_calm j h).1 (jumps_calm j h).2

theorem read_index (hF : HostFacts G C) {ls : List Label} (h : ∀ l ∈ ls, l ∈ proveImageAll.tls) : ∀ r ∈ tlsIndexRegions (ls.map addrOf), ReadOnly r := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
  exact read_obj hF (tls_label (h l hl)) (tls_calm l (h l hl)) (by decide)

/-- The GOT slot of `__errno_location`. -/
theorem errno_at (hF : HostFacts G C) : (gotAddr "__errno_location").toNat = G "__errno_location" ∧ 160 ≤ G "__errno_location" ∧ G "__errno_location" + 8 ≤ 4744 := by
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  rw [e, nat_ofNat (by omega)]
  exact ⟨rfl, h1, h2⟩

theorem errno_read (hF : HostFacts G C) : ReadOnly (gotAddr "__errno_location", 8) := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨by dsimp only; omega, fun l hl i hi h ↦ ?_, fun q hq hb ↦ ?_⟩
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

/-- No scratch has a byte of regions that are calm, of `IN_TASK` or that are only read. -/
theorem scratchPre (hT : ThreadFacts C) (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ r = (itT, 1) ∨ ReadOnly r) : ScratchPre 2 (scW C) L := fun q hq ⟨r, h, hin⟩ ↦ by
  rcases hL r h with h | rfl | h
  · exact (h q hin).1 (scratch_busy hT hq)
  · obtain rfl : q = itT := byte_one hin
    exact it_scratch hT hq
  · exact h.2.2 q hin (scratch_busy hT hq)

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

/-! ## The clauses -/

variable [End]

theorem same_stack (hs : StackAt m S lo R) : StackAt { m with dmem := dT G C [] } S lo R := ⟨hs.rsp, hs.room, hs.low, hs.top⟩

section
variable (H : Grown G C σ d bl)
include H

omit H [End] in
theorem Grown.busy_off (hF : HostFacts G C) (hq : Busy q) : ¬ sT.own q ∧ ¬ Area q := ⟨busy_own hq (busy_low hF), busy_area (busy_low hF) hq⟩

/-- Below the hole the runtime owns what it owned. -/
theorem Grown.own (hl : q.toNat < 0x40001000) (ho : σ.own q) : sT.own q := (H.own' q ho).resolve_right (by omega)

theorem Grown.same_busy (hF : HostFacts G C) (hq : Busy q) : d.get? q = (dT G C []).get? q := H.same q (Grown.busy_off hF hq).1 (Grown.busy_off hF hq).2

theorem Grown.same_low (hq : q.toNat < 0x10000000) : d.get? q = (dT G C []).get? q :=
  H.same q (fun ho ↦ by have := own_at ho; omega) (by unfold Area; omega)

theorem Grown.same_high (hq : 0x28000000 ≤ q.toNat) : d.get? q = (dT G C []).get? q :=
  H.same q (fun ho ↦ by have := own_at ho; omega) (by unfold Area; omega)

/-- **Nothing is mapped from `0x40001000` on**: the hole is not. -/
theorem Grown.none (hq : 0x40001000 ≤ q.toNat) : d.get? q = Option.none := (H.same_high (by omega)).trans (dT_none empty_data hq)

theorem Grown.calm_area (hF : HostFacts G C) (hq : Area q) : CalmAt σ q :=
  ⟨free_busy hF (.inl hq), fun ho ↦ free_own hF (.inl hq) (H.own (by have := hq.2; omega) ho), Nat.le_trans (by decide) hq.1, hq.2⟩

theorem Grown.calm_block (hF : HostFacts G C) {b : BitVec 64 × Nat} (hb : b ∈ bl) (hq : InRange b.1 b.2 q) : CalmAt σ q := by
  have ho := H.from' b hb q hq
  have := own_at ho
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact ⟨fun hb ↦ busy_own hb (busy_low hF) ho, H.apart.1 b ((H.live b).2 (.inl hb)) i hi, by omega, by omega⟩

/-- **A call's regions**, each in `Area` or in a block. -/
theorem Grown.regs (hF : HostFacts G C) (h : ∀ r ∈ rs, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ bl, Within r b) ∧ (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat))
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : HeapRegs σ rs lo R := by
  have bound : ∀ b ∈ bl, b.1.toNat + b.2 ≤ 2 ^ 64 ∧ 0 < b.2 := fun b hb ↦ ⟨(H.apart.2.2 b ((H.live b).2 (.inl hb))).2.1, (H.apart.2.2 b ((H.live b).2 (.inl hb))).2.2.2.2.1⟩
  have ends : ∀ b ∈ bl, 0x10000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x20000000 := fun b hb ↦ by
    have h1 := bound b hb
    have h2 := own_at (H.from' b hb b.1 ((NativeRustcX64.Sym.inRange_iff h1.1).mpr (by omega)))
    have h3 := own_at (H.from' b hb (b.1 + BitVec.ofNat 64 (b.2 - 1)) (ProverAsm.Runtime.inRange_add (by omega)))
    have e : (b.1 + BitVec.ofNat 64 (b.2 - 1)).toNat = b.1.toNat + (b.2 - 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e] at h3
    omega
  refine ⟨fun r hr q hq ↦ ?_, fun r hr ↦ ?_, hp⟩
  · rcases (h r hr).1 with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact H.calm_area hF ⟨by omega, by omega⟩
    · have h3 := bound b hb
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact H.calm_block hF hb ((NativeRustcX64.Sym.inRange_iff h3.1).mpr (by omega))
  · obtain ⟨h1, h2⟩ := h r hr
    rcases h1 with ⟨h1, h3⟩ | ⟨b, hb, h1, h3⟩
    · exact ⟨by omega, by omega, h2⟩
    · have := ends b hb
      exact ⟨by omega, by omega, h2⟩

omit H in
/-- **The same state for a runtime that also owns bytes of the hole.** -/
theorem Grown.addOwn {U : BitVec 64 → Prop} (H : Grown G C σ d bl) (hU : ∀ q, U q → 0x40001000 ≤ q.toNat) : Grown G C { σ with own := fun q ↦ σ.own q ∨ U q } d bl := by
  have no : ∀ q, U q → ¬ (d.get? q).isSome := fun q hq hs ↦ by
    rw [H.none (hU q hq)] at hs
    cases hs
  exact { H with
    own' := fun q hq ↦ hq.elim (H.own' q) fun h ↦ .inr (hU q h)
    threads := H.threads
    apart := ⟨fun b hb i hi ho ↦ ho.elim (H.apart.1 b hb i hi) fun h ↦ no _ h ((H.apart.2.2 b hb).1 i hi), H.apart.2⟩
    got := ⟨fun l hl ↦ ⟨(H.got.1 l hl).1, (H.got.1 l hl).2.1, fun i hi ho ↦ ho.elim ((H.got.1 l hl).2.2 i hi) fun h ↦ no _ h ((H.got.1 l hl).1.1 i hi)⟩, H.got.2⟩ }

/-! ### The image -/

theorem Grown.fixed (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : d.get? q = (dT G C []).get? q :=
  H.same_low (by have := (fixed_off hF hr hq).1; omega)

theorem Grown.file (hF : HostFacts G C) : FileAt proveImageAll d := (file_at hF empty_data).of_same fun _ hr _ hq ↦ H.fixed hF hr hq

theorem Grown.loader (hF : HostFacts G C) (hm : m.dmem = d) : LoaderAt proveImageAll (C scratchDtpoffLabel) m :=
  (loader_at (m := { m with dmem := dT G C [] }) hF empty_data rfl).of_same fun _ hr _ hq ↦ by rw [hm]; exact H.fixed hF hr hq

theorem Grown.tables (hF : HostFacts G C) (hm : m.dmem = d) (hs : StackAt m S lo R) {ts : List (Label × List UInt8)} (ht : ∀ t ∈ ts, t ∈ proveImageAll.tables) : TablesAt m S ts :=
  fun t h ↦ by
  obtain ⟨-, h2, h3, h4⟩ := (same_stack (G := G) (C := C) hs).tables hF empty_data rfl ht t h
  refine ⟨by rw [hm]; exact (H.file hF).table t (ht t h), fun i hi ↦ ?_, h3, h4⟩
  rw [hm, H.same_low ?_]
  · exact h2 i hi
  · have h5 := (read_tables hF ht _ (List.mem_map.mpr ⟨t, h, rfl⟩)).1
    have h5 : (addrOf t.1).toNat + t.2.length ≤ 0x5000000 := h5
    have h6 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := addrOf t.1) hi)
    exact Nat.lt_of_lt_of_le h6.2 (by omega)

theorem Grown.slot (hF : HostFacts G C) {v : Label × Nat × Label} (hv : v ∈ proveImageAll.slots) : VtableSlotAt d (addrOf v.1) v.2.1 (Kraken.label! v.2.2) :=
  ⟨(H.file hF).slot v hv, (vtables_at (vs := [(v.1, v.2.2)]) (o := v.2.1) (v := (v.1, v.2.2)) hF empty_data (fun _ h ↦ by rw [List.mem_singleton.mp h]; exact hv) List.mem_cons_self).2⟩

theorem Grown.jump (hF : HostFacts G C) {j : Label × List Label} (hj : j ∈ proveImageAll.jumps) : JumpTab d j.1 j.2.length fun i ↦ j.2.getD i "" := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := (H.file hF).jump j hj i hi
  refine ⟨v, h1, ?_⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact h2

theorem Grown.index (hF : HostFacts G C) {l : Label} (hl : l ∈ proveImageAll.tls) : TlsIndexAt d (addrOf l) := by
  obtain ⟨h1, h2, -⟩ := index_at hF empty_data hl
  refine ⟨fun i hi ↦ H.some _ ?_, h2, (H.loader (m := { regs := {}, dmem := d }) hF rfl).tls l hl⟩
  have := win_low hF (win_of0 hF (tls_label hl) (n := 16) (by decide) (ProverAsm.Runtime.inRange_add hi))
  omega

theorem Grown.errno (hF : HostFacts G C) (hm : m.dmem = d) (hs : StackAt m S lo R) : OnceErrnoSlot S m := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun i hi h ↦ ?_⟩
  · rw [hm]
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := gotAddr "__errno_location") hi)
    exact H.some _ (by omega)
  · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := gotAddr "__errno_location") hi)
    have h3 := hs.area h
    unfold Area at h3
    omega

/-- `IN_TASK` is `0`. -/
theorem Grown.inTask (hF : HostFacts G C) (hT : ThreadFacts C) : ProverAsm.Runtime.WordAt d itT 1 0 :=
  (index_args hF hT empty_data).2.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    have := it_at hT
    exact H.same_high (by omega)

/-! ### The runtime and the pool -/

/-- **`RtPre`**, for each runtime whose invariant holds here. -/
theorem Grown.rtPre {rt : Runtime} (hF : HostFacts G C) (hi : rt.Inv σ d) (hm : m.dmem = d) (hs : StackAt m S lo R) : RtPre rt S σ m := by
  obtain ⟨⟨h1, h2, -⟩, -, -, h4, -, h6⟩ := (same_stack (G := G) (C := C) hs).rtPre hF empty_data rfl
  refine ⟨⟨h1, h2, fun i hi ↦ ?_⟩, by rw [hm]; exact hi, by rw [hm]; exact H.apart, fun q hq ho ↦ h4 q hq (H.own (by have := (hs.area hq).2; omega) ho), by rw [hm]; exact H.got, h6⟩
  rw [hm]
  have := hs.area (ProverAsm.Runtime.inRange_add hi)
  unfold Area at this
  exact H.some _ (by omega)

/-- The workers' array is as before. -/
theorem Grown.array (hq : InRange wE (workerBytes * 2) q) : d.get? q = (dT G C []).get? q := by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
  exact H.same q (fun ho ↦ by have := own_at ho; omega) (by unfold Area; omega)

theorem Grown.pool_back (hq : PoolMem pE wE 2 d q) : PoolMem pE wE 2 (dT G C []) q :=
  (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ _ h ↦ H.array h) q).mp hq

/-- What a dispatch reads and what the threads write are the bytes that they were. -/
theorem Grown.back (hq : DispatchReads pE wE 2 cellW d q ∨ WorkerMem σ wE 2 tbE d q) : DispatchReads pE wE 2 cellW (dT G C []) q ∨ WorkerMem sT wE 2 tbE (dT G C []) q := by
  rcases hq with (h | h) | ⟨i, hi, ⟨h2, h0, hw, -⟩ | h⟩ | ⟨h2, h⟩
  · exact .inl (.inl (H.pool_back h))
  · exact .inl (.inr h)
  · refine absurd (hw.of_agree fun j hj ↦ ?_) (once_kept (G := G) (C := C) (es := []) empty_data hi)
    have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
    have := ha i hi j hj
    exact (H.same _ (fun ho ↦ by have := own_at ho; omega) (by unfold Area; omega)).symm
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · unfold StartMem at h
    rw [H.threads.2] at h
    exact .inr (.inr ⟨h2, h⟩)

theorem Grown.busy (hF : HostFacts G C) (hT : ThreadFacts C) (hq : DispatchReads pE wE 2 cellW d q ∨ WorkerMem σ wE 2 tbE d q) : Busy q := busy_at hF hT empty_data (H.back hq)

/-- **`PoolReady`**, with two threads. -/
theorem Grown.ready (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σ 2 pE wE cellW (scW C) d := by
  refine PoolReady.of_agree_lines (pool_readyT hF hT empty_data) H.threads H.apart (fun i hi q hq ↦ H.some _ (low_busy hF (tls_busy hT hi (.inr hq)))) (fun q hq _ ↦ H.same_busy hF ?_)
    (fun _ _ _ h ↦ (H.live _).2 (.inr h)) (fun _ h _ ↦ (H.live _).2 (.inr h)) (fun q _ h ↦ (H.own' q h).imp_right fun h ↦ by rw [dT_none empty_data h]; rfl)
    (fun b hb ↦ ((H.live b).1 hb).symm.imp_right fun hb i hi q hq hx ↦ (H.calm_block hF hb hx).1 (tls_busy hT hi hq)) fun q ⟨i, _, hi, hx⟩ ↦ H.same_busy hF (tls_busy hT hi (.inr (.inl hx)))
  rcases hq with hq | ⟨i, hi, hq⟩
  · exact reads_busy hF hT empty_data hq
  · exact tls_busy hT hi (.inl hq)

/-! ### The regions -/

/-- **`RegionsRo`.** -/
theorem Grown.regionsRo (hF : HostFacts G C) (hr : HeapRegs σ rs lo R) (hts : ∀ t ∈ ts, ReadOnly t) (hs : StackAt m S lo R) : RegionsRo σ m S rs ts := by
  refine ⟨⟨fun r h ↦ ?_, hr.apart⟩, fun t ht ↦ ?_, fun t ht r h ↦ ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hr.place r h
    exact ⟨hs.off (by unfold NoWrap; omega) p3, fun _ hi ↦ (hr.calm r h _ (ProverAsm.Runtime.inRange_add hi)).2.1,
      got_free hF fun q hq ↦ Nat.le_trans (by decide) (hr.calm r h q hq).2.2.1⟩
  · obtain ⟨h1, h2, -⟩ := hts t ht
    refine ⟨hs.low_off h1, fun i hi ho ↦ ?_, h2⟩
    have h3 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := t.1) hi)
    have h4 : 0x10000000 ≤ (t.1 + BitVec.ofNat 64 i).toNat := (own_at (H.own (q := t.1 + BitVec.ofNat 64 i) (by omega) ho)).1.1
    omega
  · have h1 := (hts t ht).1
    have := (hr.place r h).1
    exact .inl (by omega)

/-- **`RodataSafe`.** -/
theorem Grown.rodata (hm : m.dmem = d) (hL : ∀ r ∈ L, r.1.toNat + r.2 ≤ 0x5000000) : RodataSafe σ pE wE 2 m.dmem L := fun r hr ↦ by
  have h1 := hL r hr
  have key : ∀ i < r.2, (r.1 + BitVec.ofNat 64 i).toNat < 0x5000000 := fun i hi ↦ by
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := r.1) hi)
    omega
  rw [hm]
  refine ⟨fun i hi ↦ H.some _ (by have := key i hi; omega), fun i hi ↦ ⟨fun ho ↦ ?_, fun hp ↦ ?_⟩⟩
  · have := key i hi
    have := (own_at (H.own (by omega) ho)).1
    omega
  · have := key i hi
    have := pool_at empty_data (H.pool_back hp)
    omega

/-- **`SharedApart`**, for calm regions, `IN_TASK`'s byte and regions that are only read. -/
theorem Grown.shared (hF : HostFacts G C) (hT : ThreadFacts C) (hm : m.dmem = d) (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ r = (itT, 1) ∨ r ∈ ts)
    (hts : ∀ t ∈ ts, ReadOnly t) (hs : StackAt m S lo R) : SharedApart σ S pE wE 2 cellW (scW C) L m ts := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := FreeRegs.shared (rs := []) hF hT empty_data rfl (fun _ h ↦ absurd h List.not_mem_nil) (same_stack (G := G) (C := C) hs)
  refine ⟨fun q hq ↦ s1 q (H.pool_back (hm ▸ hq)), s2, s3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hm] at hq
    have hq' := H.back hq
    obtain ⟨h1, h2, h3, h4⟩ := s4 q hq'
    have hb := H.busy hF hT hq
    refine ⟨h1, fun ho ↦ h2 (H.own (low_busy hF hb) ho), h3, fun ⟨r, h, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact h4 ⟨r, List.mem_append_left _ h, hin⟩
    rcases hL r h with h | rfl | h
    · exact (h q hin).1 hb
    · obtain rfl : q = itT := byte_one hin
      exact it_used hF hT empty_data hq'
    · exact (hts r h).2.2 q hin hb
  · obtain ⟨h1, h2, h3, h4, -⟩ := s5 h2 q hq
    obtain ⟨r0, hr0, hin0⟩ := ro_fixed hq
    have hlt := (fixed_off hF hr0 hin0).1
    refine ⟨h1, fun ho ↦ h2 (H.own (by omega) ho), h3, h4, fun r h hin ↦ ?_⟩
    rcases hL r h with h | rfl | h
    · have := (h q hin).2.2.1
      omega
    · obtain rfl : q = itT := byte_one hin
      have := it_at hT
      omega
    · exact h
  · have hl := H.loader hF hm
    have h1 := (H.file hF).slot _ start_slots.1
    have h3 := (H.file hF).slot _ start_slots.2
    have ha := start_apart (G := G) hF hT
    rw [hm]
    refine ⟨fun q hq ↦ ?_, ?_, ⟨fun l hm' ↦ hm ▸ hl.got l (got_syms l hm'), h1, h3, fun l hm' ↦ hm ▸ hl.tls l (thread_tls l hm')⟩⟩
    · rcases hq with hq | hq
      · unfold StartMem at hq
        rw [H.threads.2] at hq
        have hq : LateMem ProverAsm.Runtime.LibcWitness.Two.σ2 2 tbE q := .inl hq
        rcases late_at hT hq with h | ⟨l, hl, h⟩
        · exact H.some _ (by omega)
        · have := start_low hF hl h
          exact H.some _ (by omega)
      · obtain ⟨r, hr, h⟩ := ro_fixed hq
        have := (fixed_off hF hr h).1
        exact H.some _ (by omega)
    · unfold StartApart StartMem
      rw [H.threads.2]
      exact ha

set_option maxHeartbeats 1000000 in
/-- **`CalleesPre`**, for the read-only data `ts` of the image. -/
theorem Grown.callees {ts : List (Label × List UInt8)} (hF : HostFacts G C) (hT : ThreadFacts C) (hm : m.dmem = d) (hts : ∀ t ∈ ts ++ ProverAsm.Statement.Whir.X64.calleeTables, t ∈ proveImageAll.tables)
    (hr : HeapRegs σ rs lo R) (hs : StackAt m S lo R) :
    ProverAsm.Statement.Whir.X64.CalleesPre S σ 2 pE wE (tbE 0) cellW ts (rs ++ (scW C).regions 2) m := by
  have hst := read_tables hF hts
  have sh := H.shared (L := rs) (ts := []) hF hT hm (fun r h ↦ .inl (hr.calm r h)) (fun _ h ↦ absurd h List.not_mem_nil) hs
  have hx := H.index hF inTask_index
  have grind : (Statement.TranscriptTier.grindVtableLabel, vtableCall, Statement.TranscriptTier.grindClaimSym) ∈ proveImageAll.slots := by decide +kernel
  have hp := panic_low hF
  have cell : ∀ r ∈ (scW C).regions 2, ∀ t : BitVec 64 × Nat, t.1.toNat + t.2 ≤ 0x5000000 → 0x1000000 ≤ t.1.toNat → Apart r.1 r.2 t.1 t.2 := fun r hr t h1 h2 ↦ by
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
      exact .inr (by dsimp only; omega)
    · obtain rfl := List.mem_singleton.mp hr
      have h3 : lineBlock ((scW C).lines i) = (0x40#64, 0) := rfl
      rw [h3]
      exact .inl (Nat.le_trans (by decide) h2)
  unfold ProverAsm.Statement.Whir.X64.CalleesPre
  refine ⟨⟨hs.low_off hp.1, fun q ⟨r0, h0, hq⟩ ⟨r, h, hin⟩ ↦ ?_⟩, by rw [hm]; exact ((H.file hF).table _ rc_table).1, H.tables hF hm hs hts, fun r h t ht ↦ ?_,
    H.rodata hm fun r h ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp h0
    exact (sh.2.2.2.1 q (.inl (.inr (.inr (.inr (.inr hq)))))).2.2.2 ⟨r, List.mem_append.mpr (List.mem_append.mp h).symm, hin⟩
  · have h1 := (hst _ (List.mem_map.mpr ⟨t, ht, rfl⟩)).1
    have h2 := part_at hF (table_label (hts t ht)) (o := 0) (n := 0) (by decide)
    rw [BitVec.add_zero] at h2
    rcases List.mem_append.mp h with h | h
    · exact .inr (Nat.le_trans h1 (Nat.le_trans (by decide) (hr.place r h).1))
    · exact cell r h _ h1 (show 0x1000000 ≤ (addrOf t.1).toNat by omega)
  · rcases List.mem_append.mp h with h | h
    · exact (hst r h).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hp.1
      · exact (read_obj hF (table_label rc_table) (tables_calm _ rc_table) (n := Statement.TranscriptTier.rcSize) (by decide)).1
      · exact (read_obj hF (slot_label grind) (slots_calm _ grind) (n := 48) (by decide)).1
  · rw [hm]
    have h := H.slot hF grind
    exact h
  · rw [hm]
    intro v hv
    have h := H.slot hF (callee_slots v hv)
    exact h
  · rw [hm]
    exact hx.1
  · rw [hm]
    exact hx.2.2
  · rw [hm]
    exact H.inTask hF hT
  · rw [hm] at hq
    have hc : (DispatchReads pE wE 2 cellW d q ∨ WorkerMem σ wE 2 tbE d q) ∨ q = itT := by
      rcases hq with (h | h | h | h) | h | h
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr (.inl h)))
      · exact .inl (.inl (.inr (.inr (.inl h))))
      · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
      · exact .inl (.inl (.inr (.inr (.inr (.inr h)))))
      · exact .inr (byte_one h)
    rcases hc with h | rfl
    · have h1 := sh.2.2.2.1 q (hm.symm ▸ h)
      have hb := H.busy hF hT h
      refine ⟨fun ⟨r, h', hin⟩ ↦ ?_, h1.2.1⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · exact h1.1 hin
      rcases List.mem_append.mp h' with h' | h'
      · exact (hst r h').2.2 q hin hb
      · exact h1.2.2.2 ⟨r, List.mem_append.mpr (List.mem_append.mp h').symm, hin⟩
    · have hi := it_at hT
      refine ⟨fun ⟨r, h', hin⟩ ↦ ?_, fun ho ↦ by have := (own_at (H.own (by omega) ho)).1; omega⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · have := hs.area hin
        unfold Area at this
        omega
      rcases List.mem_append.mp h' with h' | h'
      · have h1 := (hst r h').1
        have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hin
        omega
      rcases List.mem_append.mp h' with h' | h'
      · have := (hr.calm r h' _ hin).2.2
        omega
      · exact it_scratch hT ⟨r, h', hin⟩

end

end

end

#guard_axioms grown
#guard_axioms Grown.ready
#guard_axioms Grown.regionsRo
#guard_axioms Grown.shared
#guard_axioms Grown.callees

end ProverAsm.Witness.HeapState
