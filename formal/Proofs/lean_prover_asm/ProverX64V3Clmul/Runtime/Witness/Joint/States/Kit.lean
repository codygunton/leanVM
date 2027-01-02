module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Args
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# What the states with two threads share

`Args.lean` has the clauses of a call on arguments in `Area`. The contracts of the bus and of the opening ask more:

- that heap blocks which the call takes are live (`withLive`, `Blocks`): blocks in `Area`, beside those of `sT`. The model
  allocator does not hand them out, so the runtime is the model's with an invariant that does not read the list of the live
  blocks (`rtB`);
- clauses on the image's objects: `still_tables`, `still_vtables`, `still_jumps`, `still_index`; and `Read`, which the GOT
  slot of `__errno_location` meets too.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The heap blocks of a call, in `Area`. -/
structure Blocks (L : List (BitVec 64 × Nat)) : Prop where
  place : ∀ b ∈ L, 0x20000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x28000000 ∧ 0 < b.2
  apart : L.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- The runtime's state: `sT` with the blocks `L` live. -/
def withLive (L : List (BitVec 64 × Nat)) : RtState := { sT with live := L ++ sT.live }

/-- The model's runtime, its invariant at the live blocks of `sT`. -/
def rtB : Runtime where
  budget := 64
  current := (wrt 64).current
  pre := (wrt 64).pre
  Inv σ d := (wrt 64).Inv { σ with live := sT.live } d
  inv_frame σ d d' h hs := (wrt 64).inv_frame { σ with live := sT.live } d d' h hs
  inv_rec σ d h := (wrt 64).inv_rec { σ with live := sT.live } d h
  inv_tls σ σ' d h h' := (wrt 64).inv_tls { σ with live := sT.live } { σ' with live := sT.live } d h h'

/-- A region that the program only reads, a GOT slot that the runtime does not use among them. -/
def Read [Kraken.Labels] (r : BitVec 64 × Nat) : Prop :=
  r.1.toNat + r.2 ≤ 0x5000000 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ Busy q

end

public section

variable [Kraken.Labels] {G C : Label → Nat} {es : List Ent} {rs ts L : List (BitVec 64 × Nat)} {m : MachineData}
  {S lo R : Nat}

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

theorem read_still (hF : HostFacts G C) {r : BitVec 64 × Nat} (h : Still r) : Read r :=
  ⟨h.2.1, got_free hF fun q hq => by have := (h.2.2 q hq).1; omega, fun q hq => (h.2.2 q hq).2⟩

/-- The GOT slot of `__errno_location`. -/
theorem errno_at (hF : HostFacts G C) : (gotAddr "__errno_location").toNat = G "__errno_location" ∧
    160 ≤ G "__errno_location" ∧ G "__errno_location" + 8 ≤ 4744 := by
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  rw [e, nat_ofNat (by omega)]
  exact ⟨rfl, h1, h2⟩

theorem errno_read (hF : HostFacts G C) : Read (gotAddr "__errno_location", 8) := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨by dsimp only; omega, fun l hl i hi h => ?_, fun q hq hb => ?_⟩
  · obtain ⟨e', h3, h4⟩ := hF.slot l (List.mem_append_right _ hl)
    have hne : ("__errno_location" : Label) ≠ l := fun h => absurd hl (h ▸ by decide +kernel)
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

/-! ## The clauses on regions -/

/-- **`RegionsRo`** for the arguments and `IN_TASK`'s byte, with regions that are only read. -/
theorem ArgRegs.regionsRead (hF : HostFacts G C) (hT : ThreadFacts C) (hr : ArgRegs rs lo R) (hts : ∀ t ∈ ts, Read t)
    (hs : StackAt m S lo R) : RegionsRo sT m S (rs ++ [(itT, 1)]) ts := by
  refine ⟨(hr.regions hF hT (ts := []) (fun _ h => absurd h List.not_mem_nil) hs).1, fun t ht => ?_, fun t ht r h => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hts t ht
    refine ⟨hs.low_off h1, fun i hi ho => ?_, h2⟩
    have h3 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := t.1) hi)
    have h4 : 0x10000000 ≤ (t.1 + BitVec.ofNat 64 i).toNat := (own_at ho).1.1
    omega
  · have h1 := (hts t ht).1
    have h2 := it_at hT
    rcases List.mem_append.mp h with h | h
    · have := (hr.place r h).1
      exact .inl (by omega)
    · obtain rfl := List.mem_singleton.mp h
      exact .inl (by dsimp only; omega)

/-- **`RegionsRo`** for the arguments alone. -/
theorem ArgRegs.regionsArgs (hF : HostFacts G C) (hT : ThreadFacts C) (hr : ArgRegs rs lo R) (hts : ∀ t ∈ ts, Read t)
    (hs : StackAt m S lo R) : RegionsRo sT m S rs ts :=
  (hr.regionsRead hF hT hts hs).mono (List.sublist_append_left _ _) fun _ h => h

/-- **`ScratchPre`** for calm regions, `IN_TASK`'s byte and regions that are only read. -/
theorem scratch_read (hT : ThreadFacts C)
    (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ Read r) : ScratchPre 2 (scW C) L :=
  fun q hq ⟨r, h, hin⟩ => by
  rcases hL r h with h | rfl | h
  · exact (h q hin).1 (scratch_busy hT hq)
  · obtain rfl : q = itT := byte_one hin
    exact it_scratch hT hq
  · exact h.2.2 q hin (scratch_busy hT hq)

/-- **No scratch is on the stack**, region by region. -/
theorem StackAt.scratch_off (hT : ThreadFacts C) (hs : StackAt m S lo R) : ∀ r ∈ (scW C).regions 2, OffStack m S r.1 r.2 :=
  fun r hr => by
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

variable [End]

/-- **`RodataSafe`** for regions below the heap. -/
theorem rodata_low (hD : Data es) (hm : m.dmem = dT G C es) (hL : ∀ r ∈ L, r.1.toNat + r.2 ≤ 0x5000000) :
    RodataSafe sT pE wE 2 m.dmem L := fun r hr => by
  have h1 := hL r hr
  have key : ∀ i < r.2, (r.1 + BitVec.ofNat 64 i).toNat < 0x5000000 := fun i hi => by
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := r.1) hi)
    omega
  rw [hm]
  refine ⟨fun i hi => dT_some hD (by have := key i hi; omega), fun i hi => ⟨fun ho => ?_, fun hp => ?_⟩⟩
  · have := key i hi
    have := (own_at ho).1
    omega
  · have := key i hi
    have := pool_at hD hp
    omega

omit [End] in
theorem panic_place (hF : HostFacts G C) : TranscriptTier.panicCountAddr.toNat + 8 ≤ 0x5000000 := (panic_low hF).1

/-- **The round constants.** -/
theorem rc_at (hF : HostFacts G C) (hD : Data es) : TranscriptTier.RcAt (dT G C es) := ((file_at hF hD).table _ rc_table).1

/-- **A jump table of the image.** -/
theorem jump_at (hF : HostFacts G C) (hD : Data es) {j : Label × List Label} (hj : j ∈ proveImageAll.jumps) :
    JumpTab (dT G C es) j.1 j.2.length fun i ↦ j.2.getD i "" := fun i hi => by
  obtain ⟨v, h1, h2⟩ := (file_at hF hD).jump j hj i hi
  refine ⟨v, h1, ?_⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact h2

/-- **`OnceErrnoSlot`.** -/
theorem StackAt.errno (hF : HostFacts G C) (hD : Data es) (hm : m.dmem = dT G C es) (hs : StackAt m S lo R) :
    OnceErrnoSlot S m := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun i hi h => ?_⟩
  · rw [hm]
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := gotAddr "__errno_location") hi)
    exact dT_some hD (by omega)
  · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := gotAddr "__errno_location") hi)
    have h3 := hs.area h
    unfold Area at h3
    omega

/-! ## Live blocks -/

/-- The blocks are live beside the others. -/
theorem live_blocks (hF : HostFacts G C) (hD : Data es) (hL : Blocks L) : LiveApart (withLive L) (dT G C es) := by
  obtain ⟨h1, h2, h3⟩ := (rtAt hF hD).2.1
  have area : ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → Area q := fun b hb q hq => by
    obtain ⟨p1, p2, -⟩ := hL.place b hb
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    exact ⟨by omega, by omega⟩
  refine ⟨fun b hb i hi => ?_, List.pairwise_append.mpr ⟨hL.apart, h2, fun b hb b' hb' => ?_⟩, fun b hb => ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact free_own hF (.inl (area b hb _ (ProverAsm.Runtime.inRange_add hi)))
    · exact h1 b hb i hi
  · obtain ⟨-, hw, -, -, hp, -⟩ := h3 b' hb'
    have hq := live_at hb' (ProverAsm.Runtime.inRange_add (a := b'.1) (show b'.2 - 1 < b'.2 by omega))
    have hlt := b'.1.isLt
    unfold NoWrap at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hq
    have := (hL.place b hb).1
    exact .inr (by omega)
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨p1, p2, p3⟩ := hL.place b hb
      refine ⟨fun i hi => dT_some hD ?_, by unfold NoWrap; omega, fun h => ?_, by omega, p3, by omega⟩
      · have := (area b hb _ (ProverAsm.Runtime.inRange_add hi)).2
        omega
      · rw [h] at p1
        exact absurd p1 (by decide)
    · exact h3 b hb

/-- **`RtPre`**, with the blocks live. -/
theorem StackAt.rtBlocks (hF : HostFacts G C) (hD : Data es) (hm : m.dmem = dT G C es) (hL : Blocks L)
    (hs : StackAt m S lo R) : RtPre rtB S (withLive L) m := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hs.rtPre hF hD hm
  refine ⟨h1, h2, by rw [hm]; exact live_blocks hF hD hL, h4, ⟨h5.1, fun b hb => ?_, h5.2.2⟩, h6⟩
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨p1, p2, -⟩ := hL.place b hb
    refine got_free hF fun q hq => ?_
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    omega
  · exact h5.2.1 b hb

/-- **`PoolReady`**, with the blocks live. -/
theorem ready_blocks (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) (hL : Blocks L) :
    PoolReady (withLive L) 2 pE wE cellW (scW C) (dT G C es) := by
  have byte : ∀ i < 2, ∀ q, TlsByte (scW C) i q → (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨
      (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun i hi q h => by
    rcases h with h | h
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
      rw [cell_eq hT] at h
      exact local_block hT hi scratch_mem h
    · obtain ⟨l, hl, -, h⟩ := word_local h
      exact local_block hT hi hl h
  refine ProverAsm.Runtime.PoolReady.of_agree_lines (pool_readyT hF hT hD) ⟨rfl, rfl⟩ (live_blocks hF hD hL)
    (fun i hi q hq => dT_some hD ?_) (fun _ _ _ => rfl) (fun _ _ h => absurd h (Nat.lt_irrefl 0))
    (fun b hb _ => List.mem_append_right _ hb) (fun _ _ h => .inl h) (fun b hb => ?_) fun _ _ => rfl
  · have := byte i hi q (.inr hq)
    omega
  · rcases List.mem_append.mp hb with hb | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      obtain ⟨p1, p2, -⟩ := hL.place b hb
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
      omega
    · exact .inl hb

end

#guard_axioms ArgRegs.regionsRead
#guard_axioms scratch_read
#guard_axioms rodata_low
#guard_axioms StackAt.rtBlocks
#guard_axioms ready_blocks
#guard_axioms jump_at

end ProverAsm.Witness.TwoState
