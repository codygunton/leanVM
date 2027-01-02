module

public import ProverAsm.Witness.TwoState
public import ProverAsm.Contract.Commit.CallerMem
import ProverAsm.Heavy

/-!
# A call's regions in the two-thread state

`TwoState.lean` has the memory `dT G C es` with a call's data `es`. Here a call has a list `rs` of regions (`CallRegs`):
each is in `Area` or in the window of a label that is no static of the pool and that no worker's start reads (`Free`).
Its stack is in `Area` (`StackAt`). From this come the clauses that the preconditions of the commitment's functions
share: `Regions`, `SharedApart`, `ScratchPre`, `PanicFree`, `RodataSafe`, `RtPre`, and the tables and vtables of the
image. The dispatcher's `IN_TASK` byte `itT` is `0`, and nothing that a dispatch or a thread uses.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables RodataSafe)
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The labels of the objects, GOT slots apart, that a worker's start only reads. -/
def roLabels : List Label := [startVtableLabel, handleVtableLabel] ++ threadTlsIndexes

/-- A label of the image that is no static of the pool and that no worker's start reads. -/
def Quiet (l : Label) : Prop := l ∈ proveLabels ∧ (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels

/-- A byte that a call can list among its regions. -/
def Free (q : BitVec 64) : Prop := Area q ∨ ∃ l, Quiet l ∧ Win l q

/-- Regions of free bytes. -/
def FreeRegs (rs : List (BitVec 64 × Nat)) : Prop := ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → Free q

/-- **The call's stack**: `S` bytes below RSP, which is `R`, and the return address, in `Area` from `lo` on. -/
structure StackAt (m : MachineData) (S lo R : Nat) : Prop where
  rsp : rspOf m = BitVec.ofNat 64 R
  room : lo + S ≤ R
  low : 0x20000000 ≤ lo
  top : R + 8 ≤ 0x28000000

/-- **The call's regions**: free bytes, off the stack from `lo` to the return address at `R`, pairwise apart. -/
structure CallRegs (rs : List (BitVec 64 × Nat)) (lo R : Nat) : Prop where
  free : FreeRegs rs
  noWrap : ∀ r ∈ rs, NoWrap r.1 r.2
  stack : ∀ r ∈ rs, r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- The dispatcher's `IN_TASK` byte. -/
abbrev itT [Kraken.Labels] : BitVec 64 := tbE 0 + addrOf inTaskDtpoffLabel

/-- The part of a label's object: `n` bytes from the offset `o`. -/
abbrev partOf [Kraken.Labels] (p : Label × Nat × Nat) : BitVec 64 × Nat := (addrOf p.1 + BitVec.ofNat 64 p.2.1, p.2.2)

end

public section

section
variable [Kraken.Labels] {G C : Label → Nat} {es : List Ent} {rs : List (BitVec 64 × Nat)} {m : MachineData}
  {S lo R : Nat}

/-! ## Free bytes -/

omit [Kraken.Labels] in
theorem table_label {t : Label × List UInt8} (h : t ∈ proveImageAll.tables) : t.1 ∈ proveLabels :=
  fixed_label (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, h, rfl⟩))))

omit [Kraken.Labels] in
theorem slot_label {s : Label × Nat × Label} (h : s ∈ proveImageAll.slots) : s.1 ∈ proveLabels :=
  fixed_label (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨s, h, rfl⟩))))

omit [Kraken.Labels] in
theorem jump_label {j : Label × List Label} (h : j ∈ proveImageAll.jumps) : j.1 ∈ proveLabels :=
  fixed_label (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, h, rfl⟩)))))

omit [Kraken.Labels] in
theorem read_label {l : Label × Nat} (h : l ∈ proveImageAll.reads) : l.1 ∈ proveLabels :=
  fixed_label (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨l, h, rfl⟩)))))

omit [Kraken.Labels] in
theorem tls_label {l : Label} (h : l ∈ proveImageAll.tls) : l ∈ proveLabels := fixed_label (List.mem_append_right _ h)

theorem free_own (hF : HostFacts G C) {q : BitVec 64} (h : Free q) : ¬ sT.own q := fun ho => by
  have := own_at ho
  rcases h with h | ⟨l, -, h⟩
  · unfold Area at h
    omega
  · have := win_low hF h
    omega

theorem free_got (hF : HostFacts G C) {q : BitVec 64} (h : Free q) : 4744 ≤ q.toNat := by
  rcases h with h | ⟨l, -, h⟩
  · unfold Area at h
    omega
  · have := win_low hF h
    omega

theorem free_busy (hF : HostFacts G C) {q : BitVec 64} (h : Free q) : ¬ Busy q := fun hb => by
  rcases h with h | ⟨l, hl, h⟩
  · exact busy_area (fun _ h => (win_low hF h).2) hb h
  · exact busy_win hl.2.1 h (win_low hF h).2 hb

/-- A byte that a worker's start only reads: of a GOT slot, or in the window of one of its labels. -/
theorem ro_at (hF : HostFacts G C) {q : BitVec 64} (h : ThreadRo q) : q.toNat < 4744 ∨ ∃ l ∈ roLabels, Win l q := by
  have hv : startVtableLabel ∈ proveLabels ∧ handleVtableLabel ∈ proveLabels :=
    ⟨read_label vtables_read.1, read_label vtables_read.2⟩
  rcases h with (⟨l, hl, h⟩ | h | h) | ⟨l, hl, h⟩
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_left _ (List.mem_append_left _ (got_syms l hl)))
    rw [e] at h
    have := rgN h (by omega)
    exact .inl (by omega)
  · exact .inr ⟨_, List.mem_cons_self, win_of0 hF hv.1 (by decide) h⟩
  · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, win_of0 hF hv.2 (by decide) h⟩
  · exact .inr ⟨l, List.mem_append_right _ hl, win_of0 hF (tls_label (thread_tls l hl)) (by decide) h⟩

theorem free_ro (hF : HostFacts G C) {q : BitVec 64} (h : Free q) : ¬ ThreadRo q := fun hr => by
  have hg := free_got hF h
  rcases ro_at hF hr with hr | ⟨l, hl, hw⟩
  · omega
  · rcases h with h | ⟨l', hl', h⟩
    · have := win_low hF hw
      unfold Area at h
      omega
    · exact hl'.2.2 (win_one h hw ▸ hl)

/-! ## The stack -/

omit [Kraken.Labels] in
theorem StackAt.sub (h : StackAt m S lo R) : (rspOf m - BitVec.ofNat 64 S).toNat = R - S := by
  have h1 := h.room
  have h2 := h.top
  rw [h.rsp, BitVec.toNat_sub, nat_ofNat (by omega), nat_ofNat (by omega)]
  omega

omit [Kraken.Labels] in
theorem StackAt.inside (h : StackAt m S lo R) {q : BitVec 64} (hq : scratchRet m S q) :
    lo ≤ q.toNat ∧ q.toNat < R + 8 := by
  have h1 := h.sub
  have h2 := h.room
  have h3 := h.top
  have := (NativeRustcX64.Sym.inRange_iff (by rw [h1]; omega)).mp hq
  rw [h1] at this
  omega

omit [Kraken.Labels] in
theorem StackAt.area (h : StackAt m S lo R) {q : BitVec 64} (hq : scratchRet m S q) : Area q := by
  have h1 := h.inside hq
  have h2 := h.low
  have h3 := h.top
  exact ⟨by omega, by omega⟩

omit [Kraken.Labels] in
theorem StackAt.off (h : StackAt m S lo R) {a : BitVec 64} {n : Nat} (hw : NoWrap a n)
    (ho : a.toNat + n ≤ lo ∨ R + 8 ≤ a.toNat) : OffStack m S a n := by
  refine ⟨hw, ?_⟩
  have h1 := h.room
  unfold Apart
  rw [h.sub]
  omega

omit [Kraken.Labels] in
/-- A region of the image is off the stack. -/
theorem StackAt.low_off (h : StackAt m S lo R) {a : BitVec 64} {n : Nat} (ho : a.toNat + n ≤ 0x5000000) :
    OffStack m S a n := h.off (by unfold NoWrap; omega) (.inl (by have := h.low; omega))

/-! ## The labels' objects -/

/-- A part of a label's object, by address. -/
theorem part_at (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) {o n : Nat} (hn : o + n ≤ 0x4000) :
    (addrOf l + BitVec.ofNat 64 o).toNat = idxAddr proveLabels l + o ∧ 0x1000000 ≤ idxAddr proveLabels l ∧
      idxAddr proveLabels l + o + n ≤ 0x5000000 := by
  have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl
  have hf := hF.few
  have hb : 0x1000000 ≤ idxAddr proveLabels l ∧ idxAddr proveLabels l + 0x4000 ≤ 0x5000000 := by
    unfold idxAddr
    omega
  rw [hF.data l hl, nat_add (by omega)]
  exact ⟨rfl, hb.1, by omega⟩

/-- **Parts of objects of different labels are regions of a call.** -/
theorem parts_regs (hF : HostFacts G C) {ps : List (Label × Nat × Nat)} (hq : ∀ p ∈ ps, Quiet p.1)
    (hn : ∀ p ∈ ps, p.2.1 + p.2.2 ≤ 0x4000) (hd : (ps.map (·.1)).Nodup) (hlo : 0x20000000 ≤ lo) :
    CallRegs (ps.map partOf) lo R where
  free r hr q h := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact .inr ⟨p.1, hq p hp, win_of hF (hq p hp).1 (hn p hp) h⟩
  noWrap r hr := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, -, h⟩ := part_at hF (hq p hp).1 (hn p hp)
    unfold NoWrap
    dsimp only
    rw [e]
    omega
  stack r hr := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, -, h⟩ := part_at hF (hq p hp).1 (hn p hp)
    refine .inl ?_
    dsimp only
    rw [e]
    omega
  apart := by
    rw [List.pairwise_map]
    refine (List.pairwise_map.mp hd).imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨e, -, h⟩ := part_at hF (hq a ha).1 (hn a ha)
    obtain ⟨e', -, h'⟩ := part_at hF (hq b hb).1 (hn b hb)
    have h1 := hn a ha
    have h2 := hn b hb
    have h3 := idxAddr_apart (hq a ha).1 (hq b hb).1 hab
    unfold Apart
    dsimp only
    rw [e, e']
    omega

omit [Kraken.Labels] in
/-- Regions given by numbers in `Area`. -/
theorem area_regs (h : ∀ r ∈ rs, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    CallRegs rs lo R where
  free r hr q hq := by
    obtain ⟨h1, h2, -⟩ := h r hr
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    exact .inl ⟨by omega, by omega⟩
  noWrap r hr := by
    have := h r hr
    unfold NoWrap
    omega
  stack r hr := (h r hr).2.2
  apart := hp

/-- Regions in `Area` and parts of the image's objects together. -/
theorem CallRegs.append (hF : HostFacts G C) {ps : List (Label × Nat × Nat)} (h : CallRegs rs lo R)
    (ha : ∀ r ∈ rs, 0x20000000 ≤ r.1.toNat) (h' : CallRegs (ps.map partOf) lo R)
    (hq : ∀ p ∈ ps, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000) : CallRegs (rs ++ ps.map partOf) lo R where
  free r hr := (List.mem_append.mp hr).elim (h.free r) (h'.free r)
  noWrap r hr := (List.mem_append.mp hr).elim (h.noWrap r) (h'.noWrap r)
  stack r hr := (List.mem_append.mp hr).elim (h.stack r) (h'.stack r)
  apart := List.pairwise_append.mpr ⟨h.apart, h'.apart, fun a hm b hb => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨e, -, h1⟩ := part_at hF (hq p hp).1.1 (hq p hp).2
    have h2 := ha a hm
    refine .inr ?_
    dsimp only
    rw [e]
    omega⟩

/-! ## The clauses on the regions -/

/-- **`Regions`.** -/
theorem CallRegs.regions (hF : HostFacts G C) (h : CallRegs rs lo R) (hs : StackAt m S lo R) : Regions sT m S rs :=
  ⟨fun r hr => ⟨hs.off (h.noWrap r hr) (h.stack r hr),
    fun _ hi => free_own hF (h.free r hr _ (ProverAsm.Runtime.inRange_add hi)),
    got_free hF fun q hq => free_got hF (h.free r hr q hq)⟩, h.apart⟩

theorem FreeRegs.not_busy (hF : HostFacts G C) (h : FreeRegs rs) {q : BitVec 64} (hq : InRegions rs q) :
    ¬ Busy q :=
  let ⟨r, hr, hq⟩ := hq
  free_busy hF (h r hr q hq)

/-- **`ScratchPre`.** -/
theorem FreeRegs.scratch (hF : HostFacts G C) (hT : ThreadFacts C) (h : FreeRegs rs) : ScratchPre 2 (scW C) rs :=
  fun _ hq hr => h.not_busy hF hr (scratch_busy hT hq)

/-- No scratch is on the stack. -/
theorem StackAt.scratch (hF : HostFacts G C) (hT : ThreadFacts C) (hs : StackAt m S lo R) {q : BitVec 64}
    (hq : InRegions ((scW C).regions 2) q) : ¬ scratchRet m S q :=
  fun h => busy_area (fun _ h => (win_low hF h).2) (scratch_busy hT hq) (hs.area h)

/-- A scratch's byte is in a thread's block. -/
theorem scratch_at (hT : ThreadFacts C) {q : BitVec 64} (h : InRegions ((scW C).regions 2) q) :
    ∃ i < 2, InRange (tbE i + addrOf scratchDtpoffLabel) scratchCellBytes q := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT i] at h
    exact ⟨i, List.mem_range.mp hi, h⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact absurd h (no_line (i := i))

/-- `GLOBAL_PANIC_COUNT`'s label is the pool's. -/
theorem panic_addr : ProverAsm.Statement.TranscriptTier.panicCountAddr = addrOf globalPanicCountLabel := rfl

theorem panic_low (hF : HostFacts G C) : (addrOf globalPanicCountLabel).toNat + 8 ≤ 0x5000000 ∧
    0x1000000 ≤ (addrOf globalPanicCountLabel).toNat := by
  obtain ⟨e, h1, h2, -⟩ := static_at hF (busy_labels _ dispatch_mem.2.2)
  dsimp only at e h1 h2
  rw [e, nat_ofNat (by omega)]
  omega

/-- **`PanicFree`**, with the scratches among the regions. -/
theorem FreeRegs.panic (hF : HostFacts G C) (hT : ThreadFacts C) (h : FreeRegs rs) (hs : StackAt m S lo R) :
    PanicFree S (rs ++ (scW C).regions 2) m := by
  rw [PanicFree, panic_addr]
  obtain ⟨p1, p2⟩ := panic_low hF
  refine ⟨hs.low_off p1, fun q hq hr => ?_⟩
  obtain ⟨r, hr', hq⟩ := hq
  obtain rfl := List.mem_singleton.mp hr'
  have hq : InRange (addrOf globalPanicCountLabel) 8 q := hq
  obtain ⟨r, hr, hin⟩ := hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h.not_busy hF ⟨r, hr, hin⟩ (.inr (.inr (static_win hF dispatch_mem.2.2 hq)))
  · obtain ⟨i, hi, h1⟩ := scratch_at hT ⟨r, hr, hin⟩
    have h2 := local_block hT hi scratch_mem h1
    have h3 := panic_at hF hq
    omega

section
variable [End]

theorem free_some (hF : HostFacts G C) (hD : Data es) {q : BitVec 64} (h : Free q) :
    ((dT G C es).get? q).isSome := by
  refine dT_some hD ?_
  rcases h with h | ⟨l, -, h⟩
  · unfold Area at h
    omega
  · have := win_low hF h
    omega

/-- **`RtPre`.** -/
theorem StackAt.rtPre (hF : HostFacts G C) (hD : Data es) (hm : m.dmem = dT G C es) (hs : StackAt m S lo R) :
    RtPre (wrt 64) S sT m := by
  have hr := rtAt hF hD
  have h1 := hs.room
  have h2 := hs.top
  refine ⟨⟨by rw [hs.rsp, nat_ofNat (by omega)]; omega, by rw [hs.rsp, nat_ofNat (by omega)]; omega, fun i hi => ?_⟩,
    by rw [hm]; exact hr.1, by rw [hm]; exact hr.2.1, fun q hq => free_own hF (.inl (hs.area hq)),
    by rw [hm]; exact hr.2.2, fun l hl i hi hq => ?_⟩
  · rw [hm]
    exact free_some hF hD (.inl (hs.area (ProverAsm.Runtime.inRange_add hi)))
  · obtain ⟨e, h3, h4⟩ := hF.slot l (List.mem_append_right _ hl)
    have h5 := hs.area hq
    unfold Area at h5
    rw [e, nat_add (by omega)] at h5
    omega

/-- **`RodataSafe`** for objects of the image. -/
theorem rodata_safe (hD : Data es) {rl : List (BitVec 64 × Nat)}
    (h : ∀ r ∈ rl, ∀ q, InRange r.1 r.2 q → 4744 ≤ q.toNat ∧ q.toNat < 0x5000000) :
    RodataSafe sT pE wE 2 (dT G C es) rl := fun r hr =>
  ⟨fun i hi => dT_some hD (by have := h r hr _ (ProverAsm.Runtime.inRange_add hi); omega), fun i hi =>
    ⟨fun ho => by
      have h1 := h r hr _ (ProverAsm.Runtime.inRange_add hi)
      have h2 := own_at ho
      omega, fun hp => by
      have h1 := h r hr _ (ProverAsm.Runtime.inRange_add hi)
      have h2 := pool_at hD hp
      omega⟩⟩

/-- **What a dispatch reads, and what the threads write, is in no scratch.** -/
theorem reads_cell (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64}
    (h : DispatchReads pE wE 2 cellW (dT G C es) q ∨ WorkerMem sT wE 2 tbE (dT G C es) q) :
    ¬ InRegions ((scW C).regions 2) q := fun hc => by
  obtain ⟨i, hi, hc⟩ := scratch_at hT hc
  have hb := local_block hT hi scratch_mem hc
  have word : ∀ {j : Nat}, j < 2 → ∀ {l : Label × Nat}, l ∈ warmLocals → l ≠ (scratchDtpoffLabel, scratchCellBytes) →
      ¬ InRange (tbE j + addrOf l.1) l.2 q := fun {_} hj {_} hl hne h => local_ne hT hj hi hl scratch_mem hne h hc
  have late : ¬ LateMem sT 2 tbE q := fun h => by
    rcases h with (⟨j, h0, hj, h | ⟨l, hl, h⟩⟩ | ⟨l, hl, h⟩) | ⟨j, h0, hj, h⟩
    · obtain rfl : j = 1 := by omega
      have := rgN (A := 0x10000350) (n := 48) h (by decide)
      omega
    · exact word hj (start_mem hl) (locals_diff l hl).1 h
    · have h1 := static_rg hF (start_statics l hl) h
      have h2 := static_at hF (start_statics l hl)
      omega
    · exact word hj worker_mem scratch_worker h
  rcases h with (h | h | h | h | h) | ⟨j, hj, ⟨-, -, h, -⟩ | h⟩ | ⟨-, h⟩
  · have := pool_at hD h
    omega
  · have h1 := static_win hF dispatch_mem.1 (Nat.lt_of_lt_of_le h (by decide))
    obtain ⟨s, -, h1⟩ := h1
    have := win_low hF h1
    omega
  · have h1 := static_win hF dispatch_mem.2.1 (Nat.lt_of_lt_of_le h (by decide))
    obtain ⟨s, -, h1⟩ := h1
    have := win_low hF h1
    omega
  · rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h
    exact word (by decide) worker_mem scratch_worker h
  · have := panic_at hF h
    omega
  · exact absurd h (once_kept hD hj)
  · exact word hj worker_mem scratch_worker h
  · exact late (.inl h)

theorem busy_at (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64}
    (h : DispatchReads pE wE 2 cellW (dT G C es) q ∨ WorkerMem sT wE 2 tbE (dT G C es) q) : Busy q :=
  h.elim (reads_busy hF hT hD) (worker_busy hF hT hD)

omit [End] in
/-- A byte of the image that the program only reads is off the GOT slots of the runtime. -/
theorem fixed_got (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : GotApart q 1 := fun l hl i hi h => by
  have e := byte_one h
  exact (link_ok hF).got r (List.mem_append_left _ hr) l hl i hi (by rw [e]; exact hq)

omit [End] in
theorem busy_got (hF : HostFacts G C) {q : BitVec 64} (h : Busy q) : GotApart q 1 := by
  refine got_byte hF ?_
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := win_low hF h
    omega

/-- **`SharedApart`**: what a dispatch reads, and what the threads use, is off all that the call writes. -/
theorem FreeRegs.shared (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) (hm : m.dmem = dT G C es)
    (h : FreeRegs rs) (hs : StackAt m S lo R) : SharedApart sT S pE wE 2 cellW (scW C) rs m [] := by
  have hw : ∀ l q, Win l q → q.toNat < 0x5000000 := fun _ _ h => (win_low hF h).2
  have hlow : ∀ l ∈ dispatchStatics, NoWrap (addrOf l.1) l.2 := fun l hl => by
    obtain ⟨e, h1, h2, h3⟩ := static_at hF (dispatch_statics l hl)
    unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  unfold SharedApart
  rw [hm]
  refine ⟨fun q hq => ?_,
    Nat.le_trans (Nat.add_le_add_left (by decide) _) (hlow (topologyLabel, 24) List.mem_cons_self),
    Nat.le_trans (Nat.add_le_add_left (by decide) _)
      (hlow (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun q hq => ?_, fun _ q hq => ?_, start_ready hF hT hD⟩
  · obtain ⟨h1, h2⟩ := ((pool_readyT hF hT hD).1.2.1 (Nat.le_refl _)).statics q hq
    rintro (h | h | h | h)
    · exact h1 (.inl h)
    · exact h1 (.inr (.inl h))
    · exact h1 (.inr (.inr h))
    · exact h2 h
  · have hb := busy_at hF hT hD hq
    refine ⟨fun h => busy_area (fun l => hw l q) hb (hs.area h), busy_own hb fun l => hw l q, busy_got hF hb, ?_⟩
    rintro ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact reads_cell hF hT hD hq ⟨r, hr, hin⟩
    · exact h.not_busy hF ⟨r, hr, hin⟩ hb
  · obtain ⟨r, hr, hin⟩ := ro_fixed hq
    have hlt := (fixed_off hF hr hin).1
    refine ⟨fun h => ?_, fun h => ?_, fixed_got hF hr hin, fun h => ?_, fun r hr h' => ?_⟩
    · have := hs.area h
      unfold Area at this
      omega
    · have := own_at h
      omega
    · obtain ⟨i, hi, h1⟩ := scratch_at hT h
      have := local_block hT hi scratch_mem h1
      omega
    · exact absurd hq (free_ro hF (h r hr q h'))

/-! ## `IN_TASK` -/

omit [End] in
theorem it_at (hT : ThreadFacts C) : 0x30000000 ≤ itT.toNat ∧ itT.toNat < 0x30000098 := by
  have := task_at hT
  unfold itT
  omega

/-- It is `0`. -/
theorem it_clear (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) : (dT G C es).get? itT = some 0 := by
  have hi := it_at hT
  rw [dT_off hD (by unfold Area; omega) (by omega) (by omega)]
  have h : ProverAsm.Runtime.WordAt (dW G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 := (ready hF hT).inTask
  rw [tb_eq] at h
  obtain ⟨hm, hw⟩ := h
  have hm := hm 0 (by decide)
  have e0 : tbE 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = itT := BitVec.add_zero _
  rw [e0] at hm
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm
  rw [hb]
  have hw : (((dW G C).get? (tbE 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0)).getD 0).toNat * 256 ^ 0 + 0 = 0 :=
    hw
  rw [e0, hb] at hw
  have hw : b.toNat = 0 := by simpa using hw
  exact congrArg some (UInt8.toNat_inj.mp hw)

omit [End] in
theorem it_self {n : Nat} (hn : 0 < n) : InRange itT n itT := by
  have h := ProverAsm.Runtime.inRange_add (a := itT) (n := n) (i := 0) hn
  rwa [BitVec.add_zero] at h

omit [End] in
/-- It is in no scratch. -/
theorem it_scratch (hT : ThreadFacts C) : ¬ InRegions ((scW C).regions 2) itT := fun h => by
  obtain ⟨i, hi, h⟩ := scratch_at hT h
  exact local_ne hT (i := i) (j := 0) hi (by decide) scratch_mem inTask_mem
    (Ne.symm (locals_diff _ List.mem_cons_self).1) h (it_self (by decide))

/-- **No thread of the pool writes it**, before its start or after. -/
theorem it_late (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) : ¬ LateMem sT 2 tbE itT :=
  ((pool_readyT hF hT hD).2.2.2.1 (Nat.le_refl _)).1

/-- **No dispatch reads it, and no thread of the pool uses it.** -/
theorem it_used (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) :
    ¬ (DispatchReads pE wE 2 cellW (dT G C es) itT ∨ WorkerMem sT wE 2 tbE (dT G C es) itT) := by
  have hq := it_at hT
  have hr := pool_readyT hF hT hD
  have hp := hr.1.2.1 (Nat.le_refl _)
  have word : ∀ {j : Nat}, j < 2 → ¬ InRange (tbE j + addrOf workerIdDtpoffLabel) 8 itT := fun {_} hj h =>
    local_ne hT hj (j := 0) (by decide) worker_mem inTask_mem (Ne.symm (locals_diff _ List.mem_cons_self).2) h
      (it_self (by decide))
  have stat : ∀ {s : Label × Nat}, s ∈ busyStatics → ¬ InRange (addrOf s.1) s.2 itT := fun {_} hm h => by
    obtain ⟨s, -, h⟩ := static_win hF hm h
    have := win_low hF h
    omega
  rintro ((h | h | h | h | h) | ⟨j, hj, ⟨-, -, h, -⟩ | h⟩ | ⟨-, h⟩)
  · exact hp.itApart h
  · exact stat dispatch_mem.1 (Nat.lt_of_lt_of_le h (by decide))
  · exact stat dispatch_mem.2.1 (Nat.lt_of_lt_of_le h (by decide))
  · rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h
    exact word (by decide) h
  · exact stat dispatch_mem.2.2 h
  · exact absurd h (once_kept hD hj)
  · exact word hj h
  · exact it_late hF hT hD (.inl h)

/-! ## The image's tables -/

/-- **The tables of the image.** -/
theorem StackAt.tables (hF : HostFacts G C) (hD : Data es) (hm : m.dmem = dT G C es) (hs : StackAt m S lo R)
    {ts : List (Label × List UInt8)} (ht : ∀ t ∈ ts, t ∈ proveImageAll.tables) : TablesAt m S ts := fun t h => by
  obtain ⟨A, e, h1⟩ := region_at hF (List.mem_append_left _ (table_fixed (ht t h)))
  have e : addrOf t.1 = BitVec.ofNat 64 A := e
  have h1 : A + t.2.length ≤ 0x5000000 := h1
  have ho : OffStack m S (addrOf t.1) t.2.length := hs.low_off (by rw [e, nat_ofNat (by omega)]; exact h1)
  refine ⟨by rw [hm]; exact (file_at hF hD).table t (ht t h), fun i hi => ?_, ho.1, ho.2⟩
  rw [hm]
  refine dT_some hD ?_
  show (addrOf t.1 + BitVec.ofNat 64 i).toNat < _
  rw [e, nat_add (by omega)]
  omega

/-- **A `tls_index` of the image.** -/
theorem index_at (hF : HostFacts G C) (hD : Data es) {l : Label} (hl : l ∈ proveImageAll.tls) :
    ProverAsm.Statement.TlsIndexAt (dT G C es) (addrOf l) := by
  have h := part_at hF (tls_label hl) (o := 0) (n := 16) (by decide)
  have e0 : (addrOf l).toNat = idxAddr proveLabels l + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  refine ⟨fun i hi => dT_some hD ?_, ?_,
    (loader_at (m := { mW G C with dmem := dT G C es }) hF hD rfl).tls l hl⟩
  · have := win_low hF (win_of0 hF (tls_label hl) (n := 16) (by decide) (ProverAsm.Runtime.inRange_add hi))
    omega
  · unfold NoWrap
    omega

/-- **The jump table of the gathered pass.** -/
theorem pass_table (hF : HostFacts G C) (hD : Data es) : ProverAsm.Contract.Commit.PassTableAt (dT G C es) := by
  have h := part_at hF (l := ".LJTI627_0") (jump_label runClosure_jump) (o := 0) (n := 16) (by decide)
  have e0 : (addrOf ProverAsm.Contract.Commit.passTable).toNat = idxAddr proveLabels ".LJTI627_0" + 0 :=
    (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_⟩
  obtain ⟨v, h1, h2⟩ := (file_at hF hD).jump _ runClosure_jump i hi
  refine ⟨v.toNat, h1, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  exact h2

/-- **The vtables of the image.** -/
theorem vtables_at (hF : HostFacts G C) (hD : Data es) {vs : List (Label × Label)} {o : Nat}
    (ho : ∀ v ∈ vs, (v.1, o, v.2) ∈ proveImageAll.slots) {v : Label × Label} (hv : v ∈ vs) :
    VtableSlotAt (dT G C es) (addrOf v.1) o (Kraken.label! v.2) := by
  have hw : ProverAsm.Runtime.WordAt (dT G C es) (addrOf v.1 + BitVec.ofNat 64 o) 8 (addrOf v.2).toNat :=
    (file_at hF hD).slot (v.1, o, v.2) (ho v hv)
  refine ⟨hw, ?_⟩
  have hn : o + 8 ≤ 0x4000 := prove_fits.slots (v.1, o, v.2) (ho v hv)
  have hl : v.1 ∈ proveLabels := slot_label (ho v hv)
  obtain ⟨e, -, h⟩ := part_at hF hl (o := 0) (n := 0) (by decide)
  have e : (addrOf v.1).toNat = idxAddr proveLabels v.1 + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans e
  unfold NoWrap
  omega

end

end

end

#guard_axioms CallRegs.regions
#guard_axioms FreeRegs.shared
#guard_axioms FreeRegs.panic
#guard_axioms StackAt.rtPre
#guard_axioms StackAt.tables
#guard_axioms vtables_at

end ProverAsm.Witness.TwoState
