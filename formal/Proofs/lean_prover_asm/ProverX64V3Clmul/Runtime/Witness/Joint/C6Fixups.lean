import ProverX64V3Clmul.Execute.SegRun.Top.FixupTarget
import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.First
import ProverX64V3Clmul.Runtime.Witness.Joint.Args
import ProverX64V3Clmul.Runtime.Witness.Joint.Cells1216
import ProverX64V3Clmul.Runtime.Witness.Joint.C1211Outer
import ProverX64V3Clmul.Runtime.Witness.Joint.ReadyHead
import ProverAsm.Heavy

/-!
# C6.03: its premises on one host

`c603_joint`: on `hostS`, with the runtime of 64 bytes, all premises of `FinishMemoryFixup` hold together at one state at directive 3625 of `segments::run`: the placed code, the
pool's contract, `FinPre`, `FixPre`, the counts apart and their sums below `2 ^ 32`.

- The pool has two threads, and is that of `TwoState.lean`.
- The heap has one more block, 3584 bytes at `qF`. It holds two outputs and what they point to. Each output has one row of `XOR`, two fixups, on the row's first two counts, and an
  overlay with the delta `3 + j`.
- The frame, `steps` (empty), the `RowSet` (empty) and the run's state are in the call's free bytes.

**What it does not show**: that a run of the prover comes to this state. Two outputs are one task, which the code runs in place, so the state is not one that dispatches on the pool.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Fixups

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll)
open ProverAsm.Witness.TwoState (Area Win Busy Quiet Free Data sT itT StackAt)
open ProverAsm.Witness.WarmProve (scW cellW)
open ProverAsm.Statement.Commit.X64 (PoolReady SharedApart)
open ProverAsm.Model.Segments (Segment)
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts)
open ProverX64V3Clmul.Runtime.Witness.Joint.Cells1216 (wf part_at)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The bytes -/

/-- The block. -/
abbrev qF : BitVec 64 := 0x10000520#64

/-- What output `j` points to. -/
def itA (j : Nat) : Nat := 0x10000B20 + 0x400 * j

/-- Output `j`'s words, by offset in the block: its offsets, its `XOR` table's chunks, its fixups, its overlay's table. -/
def outL (j : Nat) : List (Nat × Nat) :=
  [(32, itA j), (40, 1), (48, 1), (56, itA j + 0x40), (64, 1), (72, 1), (320, itA j + 0x100), (328, 2), (408, itA j + 0x1A0), (416, 1), (432, 1)].map fun x ↦ (584 * j + x.1, x.2)

/-- What it points to: its count of the pc, its chunks' `Vec`, its row's counts (`4`, `6`), the second fixup's field, the overlay's table. -/
def itemL (j : Nat) : List (Nat × Nat) :=
  [(0, 2), (0x40, 1), (0x48, itA j + 0x80), (0x50, 1), (0x88, 4 + 6 * 2 ^ 32), (0x90, 2 ^ 32), (0x110, 2 ^ 32), (0x198, (3 + j) * 2 ^ 32), (0x1A0, 2 ^ 64 - 2 ^ 8),
    (0x1A8, 2 ^ 64 - 1), (0x1B0, 2 ^ 16 - 1)].map fun x ↦ (0x600 + 0x400 * j + x.1, x.2)

/-- The block's words. -/
def blkW (i : Nat) : BitVec 64 := BitVec.ofNat 64 (((outL 0 ++ outL 1 ++ itemL 0 ++ itemL 1).lookup (8 * i)).getD 0)

/-- The frame's words; `it`: the address of `IN_TASK`. -/
def frW (it : BitVec 64) (i : Nat) : BitVec 64 :=
  if i = 8 then it else BitVec.ofNat 64 (([(16, 2), (24, 0x10000520), (104, 0x10000520 + 584 * 2), (120, 0x20002100), (272, 0x20002000), (984, 2 ^ 55 - 2), (992, 0x20002040)].lookup (8 * i)).getD 0)

/-- The words of the call's data: `steps` and the `RowSet`, empty, the run's count, `0`, at `0x180`, and its `Vec` in the run's state at `0x100`. -/
def qW (i : Nat) : BitVec 64 := if i = 36 then 0x20002180#64 else if i = 37 then 1 else 0

/-- The call's data: 512 bytes for `steps`, the `RowSet` and the run's state and count, and the frame. -/
def esF (it : BitVec 64) : List Ent :=
  [(0x20002000#64, 0x200, (List.range 0x200).map (wf qW)), (0x20100000#64, 2448, (List.range 2448).map (wf (frW it)))]

/-- The allocation's words: the bump word and the block's header. -/
def hdrF : List Ent := [(0x10000000#64, 8, (List.range 8).map (wf fun _ ↦ 0x10001320#64)), (0x10000518#64, 8, (List.range 8).map (wf fun _ ↦ 0xE00#64))]

/-- The block's content. -/
def blkF : List Ent := [(qF, 0xE00, (List.range 0xE00).map (wf blkW))]

/-- The runtime's state: one more block. -/
def σF : RtState := grant sT qF 0xE00

section
variable [End]

/-- The state's memory before the allocation. -/
abbrev dT0 : DataMem := TwoState.dT slotOf (startOf cellsAt) (esF itT)

/-- The memory with the allocation. -/
@[irreducible] def dA : DataMem := storeAll dT0 hdrF

/-- **The memory.** -/
@[irreducible] def dF : DataMem := storeAll dA blkF

/-- The entry's machine whose stack of 3016 bytes is the frame and the callees' stack. -/
def m0F (d : DataMem) : MachineData where
  regs := { rsp := 0x20100988 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

/-- What `RowSet::append` reads: an empty `RowSet`, two outputs with one row of `XOR` and one offset. -/
def aF : ASrc where
  start _ := 0
  hc0 _ := ⟨0#64, 0#64⟩
  c0 _ := 0
  cp0 _ _ := 0#64
  op j := BitVec.ofNat 64 (itA j)
  ol _ := 1
  cp tb j := if tb = .xor then BitVec.ofNat 64 (itA j + 0x40) else 0#64
  nc tb _ := if tb = .xor then 1 else 0
  cl _ _ _ := 1
  src _ j _ := BitVec.ofNat 64 (itA j + 0x80)
  Bs := [(qF, 0xE00)]

/-- Output `j`'s fixups: the addresses of two counts of one row, and the delta of each. -/
def fxF (j : Nat) : List (BitVec 64 × Nat) := [(BitVec.ofNat 64 (itA j + 0x88), 3 + j), (BitVec.ofNat 64 (itA j + 0x8C), 3 + j)]

/-- **The values at `finish`'s first block.** -/
def fF [End] : FinG where
  m0 := m0F dF
  S0 := 3016
  R := 0x20100000#64
  sv := 0x20002000#64
  h0 := ⟨0#64, 0#64⟩
  len0 := 0
  B0 := []
  base := qF
  L := 2
  ln _ := 0#64
  nl _ := 0
  rows := 0x20002040#64
  A := aF
  T := 2
  p := pE
  wp := wE
  cell := cellW
  tbs := tbE
  off := startOf cellsAt scratchDtpoffLabel
  lines := (scW (startOf cellsAt)).lines
  σ := σF
  fx := fxF
  tot := 0x20002180#64
  seg j := BitVec.ofNat 64 (itA j)
  P := 1
  S := 568
  Sr := 568
  Sm := 568
  Sa := 568
  Sap := 336
  Sw := 0
  Sd := 208

/-! ## The memory -/

/-- A region whose ends are numbers. -/
theorem rgB {a q : BitVec 64} {n lo hi : Nat} (h : InRange a n q) (hc : a.toNat + n ≤ 2 ^ 64 ∧ lo ≤ a.toNat ∧ a.toNat + n ≤ hi) : lo ≤ q.toNat ∧ q.toNat < hi := by
  have := (ProverX64V3Clmul.Runtime.inRange_iff hc.1).1 h
  omega

/-- A word of a region that holds the words `w`, by its address. -/
theorem rd {d : DataMem} {b a : BitVec 64} {w : Nat → BitVec 64} {N n v : Nat} (h : ∀ i < N, d.get? (b + BitVec.ofNat 64 i) = some (wf w i))
    (hc : (a - b).toNat % 8 + n ≤ 8 ∧ 8 * ((a - b).toNat / 8) + 8 ≤ N ∧ (w ((a - b).toNat / 8)).toNat / 256 ^ ((a - b).toNat % 8) % 256 ^ n = v) : WordAt d a n v := by
  have := part_at h (j := (a - b).toNat / 8) (o := (a - b).toNat % 8) hc.1 hc.2.1 hc.2.2
  rwa [Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem holds_fn {d : DataMem} {b : BitVec 64} {w : Nat → BitVec 64} {N : Nat} (h : XmssAsm.Witness.HoldsAt d b ((List.range N).map (wf w))) :
    ∀ i < N, d.get? (b + BitVec.ofNat 64 i) = some (wf w i) := fun i hi ↦ by
  have := h i (by rwa [List.length_map, List.length_range])
  rwa [List.getElem_map, List.getElem_range] at this

/-- The bytes of a region that was written. -/
theorem holds_mem {d : DataMem} {l : List Ent} {b : BitVec 64} {w : Nat → BitVec 64} {N : Nat} (hl : ∀ e ∈ l, e.2.2.length = e.2.1) (hp : LayOk (l.map fun e ↦ (e.1, e.2.1)))
    (hm : (b, N, (List.range N).map (wf w)) ∈ l) : ∀ i < N, (storeAll d l).get? (b + BitVec.ofNat 64 i) = some (wf w i) := holds_fn (holdsAt_storeAll l d hl hp _ hm)

theorem dataF (it : BitVec 64) : Data (esF it) where
  len e he := by
    simp only [esF, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [List.length_map, List.length_range]
  lay := by
    simp only [esF, List.map_cons, List.map_nil]
    decide
  area e he := by
    simp only [esF, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide, by show (0x20002000#64).toNat + 0x200 ≤ _; decide⟩
    · exact ⟨by show _ ≤ (0x20100000#64).toNat; decide, by show (0x20100000#64).toNat + 2448 ≤ _; decide⟩

theorem hdr_len : ∀ e ∈ hdrF, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 := fun e he ↦ by
  simp only [hdrF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact ⟨by simp only [List.length_map, List.length_range], by decide⟩

theorem blk_len : ∀ e ∈ blkF, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 := fun e he ↦ by
  obtain rfl := List.mem_singleton.1 he
  exact ⟨by simp only [List.length_map, List.length_range], by decide⟩

section
variable [End] {q : BitVec 64}

theorem dA_off (h : (q.toNat < 0x10000000 ∨ 0x10000008 ≤ q.toNat) ∧ (q.toNat < 0x10000518 ∨ 0x10000520 ≤ q.toNat)) : dA.get? q = dT0.get? q := by
  unfold dA
  exact TwoState.storeAll_off fun e he ↦ by
    refine ⟨(hdr_len e he).1, (hdr_len e he).2, ?_⟩
    simp only [hdrF, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2

theorem dF_dA (h : q.toNat < 0x10000520 ∨ 0x10001320 ≤ q.toNat) : dF.get? q = dA.get? q := by
  unfold dF
  exact TwoState.storeAll_off fun e he ↦ by
    refine ⟨(blk_len e he).1, (blk_len e he).2, ?_⟩
    obtain rfl := List.mem_singleton.1 he
    exact h

/-- **Off the allocation's words and the block the memory is the two-thread state's.** -/
theorem dF_off (h : q.toNat < 0x10000000 ∨ (0x10000008 ≤ q.toNat ∧ q.toNat < 0x10000518) ∨ 0x10001320 ≤ q.toNat) : dF.get? q = dT0.get? q :=
  (dF_dA (by omega)).trans (dA_off (by omega))

theorem dA_kept : Kept dT0 dA := by
  unfold dA
  exact TwoState.storeAll_kept _ _ fun e he ↦ by have := hdr_len e he; omega

theorem dF_kept : Kept dA dF := by
  unfold dF
  exact TwoState.storeAll_kept _ _ fun e he ↦ by have := blk_len e he; omega

theorem dF_some (h : q.toNat < 0x40001000) : (dF.get? q).isSome := dF_kept q (dA_kept q (TwoState.dT_some (dataF _) h))

theorem holdsB : ∀ i < 0xE00, dF.get? (qF + BitVec.ofNat 64 i) = some (wf blkW i) := by
  unfold dF
  exact holds_mem (fun e he ↦ (blk_len e he).1) (by simp only [blkF, List.map_cons, List.map_nil]; decide) (List.mem_singleton_self _)

theorem holdsQ : ∀ i < 0x200, dF.get? (0x20002000#64 + BitVec.ofNat 64 i) = some (wf qW i) := fun i hi ↦ by
  rw [dF_off (by rw [show (0x20002000#64 + BitVec.ofNat 64 i).toNat = 0x20002000 + i by bv_omega]; omega)]
  exact holds_mem (dataF itT).len (dataF itT).lay List.mem_cons_self i hi

theorem holdsR : ∀ i < 2448, dF.get? (0x20100000#64 + BitVec.ofNat 64 i) = some (wf (frW itT) i) := fun i hi ↦ by
  rw [dF_off (by rw [show (0x20100000#64 + BitVec.ofNat 64 i).toNat = 0x20100000 + i by bv_omega]; omega)]
  exact holds_mem (dataF itT).len (dataF itT).lay (List.mem_cons_of_mem _ List.mem_cons_self) i hi

end

/-- A word of the block, at an address without variables. -/
macro "b_at" : tactic => `(tactic| exact rd holdsB (by decide +kernel))

/-- A word of the call's data. -/
macro "q_at" : tactic => `(tactic| exact rd holdsQ (by decide +kernel))

theorem m0_mem (d : DataMem) : (m0F d).dmem = d := rfl

theorem scr_mem {d d' : DataMem} {n : Nat} {q : BitVec 64} : scratchRet (m0F d) n q ↔ scratchRet (m0F d') n q := Iff.rfl

theorem two {j : Nat} (h : j < 2) : j = 0 ∨ j = 1 := by omega

/-! ## The runtime -/

section
variable [End] {q : BitVec 64}

omit [End] in
theorem own_sub (h : σF.own q) : sT.own q := h.1

omit [End] in
theorem own_block (h : 0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320) : ¬ σF.own q := fun ho ↦ ho.2.1 (rgN' (A := 0x10000520) (n := 0xE00) h (by decide))

omit [End] in
theorem live_cases {b : BitVec 64 × Nat} (hb : b ∈ σF.live) (h : InRange b.1 b.2 q) :
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10000510) ∨
      (0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320) := by
  rcases List.mem_cons.1 hb with rfl | hb
  · have := rgN (A := 0x10000520) (n := 0xE00) h (by decide)
    omega
  · have := TwoState.live_at hb h
    omega

/-- **The runtime is at `σF`.** -/
theorem rtF : RtAt (wrt 64) σF dF := by
  have h0 := TwoState.rtAt factsS (dataF itT)
  obtain ⟨⟨h, hi⟩, hl, hg⟩ := h0
  have e : h = 0x10000510 := by
    refine hi.bump.2.symm.trans ((TwoState.alloc_ok factsS).2.bump.of_agree fun i h8 ↦ TwoState.dT_heap (dataF itT) ?_).2
    have : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := by
      show (0x10000000#64 + BitVec.ofNat 64 i).toNat = _
      bv_omega
    unfold Area
    omega
  subst e
  have hp : LayOk (hdrF.map fun e ↦ (e.1, e.2.1)) := by simp only [hdrF, List.map_cons, List.map_nil]; decide
  have h1 : ∀ i < 8, dA.get? (0x10000000#64 + BitVec.ofNat 64 i) = some (wf (fun _ ↦ 0x10001320#64) i) := by
    unfold dA
    exact holds_mem (fun e he ↦ (hdr_len e he).1) hp List.mem_cons_self
  have h2 : ∀ i < 8, dA.get? (0x10000518#64 + BitVec.ofNat 64 i) = some (wf (fun _ ↦ 0xE00#64) i) := by
    unfold dA
    exact holds_mem (fun e he ↦ (hdr_len e he).1) hp (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hA, hI⟩ := HeapInv.alloc (m := m0F dT0) (d := dA) (h := 0x10000510) (n := 0xE00) (by rw [m0_mem]; exact hi) (by rw [m0_mem]; exact hl) (by rw [m0_mem]; exact hg) (by decide) (by decide) (rd h1 (by decide +kernel)) (rd h2 (by decide +kernel))
    (fun p h1 h2 ↦ by rw [m0_mem]; exact dA_off ⟨by omega, by omega⟩) (by rw [m0_mem]; exact dA_kept)
  refine ⟨(wrt 64).inv_frame _ _ _ ⟨_, hI⟩ fun p hp ↦ dF_dA ?_, LibcWitness.LiveApart.kept hA.apart dF_kept, LibcWitness.GotSlots.frame hA.got fun l hl i hi ↦ dF_dA ?_⟩
  · have : ¬ (0x10000520 ≤ p.toNat ∧ p.toNat < 0x10001320) := fun h ↦ own_block h hp
    omega
  · obtain ⟨e, h3, h4⟩ := factsS.slot l (List.mem_append_right _ hl)
    rw [e, EntryLoaded.nat_add (by omega)]
    omega

/-! ## The pool and the threads -/

omit [End] in
theorem busy_lt' (h : Busy q) : q.toNat < 0x10000428 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) := by
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := (TwoState.win_low factsS h).2
    omega

omit [End] in
theorem busy_hi (h : Busy q) : 0x1000000 ≤ q.toNat ∧ (q.toNat < 0x5000000 ∨ 0x10000080 ≤ q.toNat) := by
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := TwoState.win_low factsS h
    omega

/-- A byte that a dispatch or a thread uses is as in the two-thread state. -/
theorem busy_same (h : Busy q) : dF.get? q = dT0.get? q := dF_off (by have := busy_lt' h; have := busy_hi h; omega)

theorem arr_same (h : InRange wE (workerBytes * 2) q) : dF.get? q = dT0.get? q := dF_off (by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le h (by decide)) (by decide)
  omega)

theorem onceF {i : Nat} (hi : i < 2) : ¬ WordAt dF (onceAddr wE i) 4 0 := fun h ↦ by
  have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
  exact TwoState.once_kept (dataF itT) hi (h.of_agree fun j hj ↦ (dF_off (by have := ha i hi j hj; omega)).symm)

theorem pool_same (h : PoolMem pE wE 2 dF q) : PoolMem pE wE 2 dT0 q := (poolMem_congr_of (fun _ _ hq ↦ arr_same hq) q).1 h

/-- **What a dispatch and the threads use is as in the two-thread state.** -/
theorem use_same (h : DispatchReads pE wE 2 cellW dF q ∨ WorkerMem σF wE 2 tbE dF q) : DispatchReads pE wE 2 cellW dT0 q ∨ WorkerMem sT wE 2 tbE dT0 q := by
  rcases h with (h | h) | ⟨i, hi, ⟨-, -, h, -⟩ | h⟩ | h
  · exact .inl (.inl (pool_same h))
  · exact .inl (.inr h)
  · exact absurd h (onceF hi)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact .inr (.inr h)

theorem busyF (h : DispatchReads pE wE 2 cellW dF q ∨ WorkerMem σF wE 2 tbE dF q) : Busy q := TwoState.busy_at factsS threadsS (dataF itT) (use_same h)

omit [End] in
theorem lateF (h : LateMem σF 2 tbE q) : Busy q := TwoState.late_busy factsS threadsS h

omit [End] in
theorem scrF (h : ProverAsm.Statement.Commit.X64.InRegions ((scW (startOf cellsAt)).regions 2) q) : Busy q := TwoState.scratch_busy threadsS h

omit [End] in
theorem scratch_regs {i : Nat} (hi : i < 2) (h : InScratch (scratchCell (tbE i) (startOf cellsAt scratchDtpoffLabel)) ((scW (startOf cellsAt)).lines i) q) :
    ProverAsm.Statement.Commit.X64.InRegions ((scW (startOf cellsAt)).regions 2) q :=
  h.elim (fun h ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩) fun h ↦ absurd h (WarmProve.no_line (i := i))

omit [End] in
theorem itA_at : 0x30000000 ≤ itT.toNat ∧ itT.toNat < 0x30000098 := TwoState.it_at threadsS

omit [End] in
theorem wordLow {i : Nat} (hi : i < 2) (h : TlsByte (scW (startOf cellsAt)) i q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  rcases h with h | h
  · replace h : InRange (scratchCell (tbE i) (startOf cellsAt scratchDtpoffLabel)) scratchCellBytes q := h
    rw [WarmProve.cell_eq threadsS] at h
    exact WarmProve.local_block threadsS hi WarmProve.scratch_mem h
  · obtain ⟨l, hl, -, h⟩ := WarmProve.word_local h
    exact WarmProve.local_block threadsS hi hl h

/-- **The pool is ready**, with two threads. -/
theorem readyF : PoolReady σF 2 pE wE cellW (scW (startOf cellsAt)) dF := by
  refine ProverAsm.Runtime.PoolReady.of_agree_lines (TwoState.pool_readyT factsS threadsS (dataF itT)) ⟨rfl, rfl⟩ rtF.2.1 (fun i hi q hq ↦ dF_some ?_) (fun q hq _ ↦ ?_)
    (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0)) (fun b hb _ ↦ List.mem_cons_of_mem _ hb) (fun _ _ h ↦ .inl (own_sub h)) (fun b hb ↦ ?_)
    fun q ⟨i, _, hi, hx⟩ ↦ dF_off (by have := wordLow hi (.inr (.inl hx)); omega)
  · have := wordLow hi (.inr hq)
    omega
  · rcases hq with h | ⟨i, hi, h⟩
    · exact busy_same (TwoState.reads_busy factsS threadsS (dataF itT) h)
    · exact dF_off (by have := wordLow hi (.inl h); omega)
  · rcases List.mem_cons.1 hb with rfl | hb
    · refine .inr fun i hi q hq h ↦ ?_
      have h1 := wordLow hi hq
      have h2 := rgN (A := 0x10000520) (n := 0xE00) h (by decide)
      omega
    · exact .inl hb

/-- The image is as loaded. -/
theorem fixedF {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : dF.get? q = dT0.get? q :=
  dF_off (by have := (WarmProve.fixed_off factsS hr hq).1; omega)

theorem roF (h : ThreadRo q) : q.toNat < 0x5000000 ∧ dF.get? q = dT0.get? q := by
  obtain ⟨r, hr, hin⟩ := WarmProve.ro_fixed h
  exact ⟨(WarmProve.fixed_off factsS hr hin).1, fixedF hr hin⟩

theorem fileF : FileAt proveImageAll dF := (TwoState.file_at factsS (dataF itT)).of_same fun _ hr _ hq ↦ fixedF hr hq

theorem startF : StartReady σF 2 tbE dF := fun h2 ↦ by
  obtain ⟨h1, h2, w1, w2, w3, w4⟩ := TwoState.start_ready factsS threadsS (dataF itT) h2
  refine ⟨fun q hq ↦ dF_kept q (dA_kept q (h1 q hq)), h2, fun l hl ↦ (w1 l hl).of_agree fun i hi ↦ (roF ?_).2, w2.of_agree fun i hi ↦ (roF ?_).2, w3.of_agree fun i hi ↦ (roF ?_).2,
    fun l hl ↦ (w4 l hl).of_agree fun i hi ↦ (roF ?_).2⟩
  · exact .inl (.inl ⟨l, hl, ProverAsm.Runtime.inRange_add hi⟩)
  · exact .inl (.inr (.inl (inRange_word (N := 32) (o := 24) (by decide) (by omega))))
  · exact .inl (.inr (.inr (inRange_word (N := 40) (o := 32) (by decide) (by omega))))
  · exact .inr ⟨l, hl, inRange_word (N := 16) (o := 8) (by decide) (by omega)⟩

/-! ## The places -/

omit [End] in
theorem stackF (d : DataMem) : StackAt (m0F d) 3016 0x200FFDC0 0x20100988 := ⟨rfl, by decide, by decide, by decide⟩

theorem scr_at (h : scratchRet (m0F dF) 3016 q) : 0x200FFDC0 ≤ q.toNat ∧ q.toNat < 0x20100990 := (stackF dF).inside h

omit [End] in
theorem stk_at (h : stk 0x20100000#64 568 q) : 0x200FFDC0 ≤ q.toNat ∧ q.toNat < 0x20100990 := rgB h (by decide)

omit [End] in
theorem quiet_low (h : ∃ l, Quiet l ∧ Win l q) : 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  obtain ⟨l, -, h⟩ := h
  exact TwoState.win_low factsS h

/-- The bytes of the state: the block's, the call's zero bytes, the image's. -/
def Cal (q : BitVec 64) : Prop := (0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320) ∨ (0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002200) ∨ ∃ l, Quiet l ∧ Win l q

omit [End] in
theorem cal_low (h : Cal q) : (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320) ∨ (0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002200) :=
  h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr h)) fun h ↦ .inl (quiet_low h)

omit [End] in
theorem cal_free (h : Cal q) : ¬ Busy q ∧ ¬ σF.own q := by
  rcases h with h | h | h
  · exact ⟨fun hb ↦ by have := busy_lt' hb; omega, own_block h⟩
  · have ha : Free q := .inl ⟨by omega, by omega⟩
    exact ⟨TwoState.free_busy factsS ha, fun ho ↦ TwoState.free_own factsS ha (own_sub ho)⟩
  · exact ⟨TwoState.free_busy factsS (.inr h), fun ho ↦ TwoState.free_own factsS (.inr h) (own_sub ho)⟩

/-- **Such a byte is none of the runtime's, the pool's, the threads' or the stack's.** -/
theorem still (h : Cal q) : (fF).Still q := by
  have hl := cal_low h
  obtain ⟨hb, ho⟩ := cal_free h
  exact
  { m := dF_some (by omega)
    off := ⟨ho, WarmProve.got_byte factsS (by omega), fun i hi hs ↦ hb (scrF (scratch_regs hi hs))⟩
    stk := fun hs ↦ by have := stk_at hs; omega
    it := fun hi ↦ by
      obtain rfl : q = itT := WarmProve.byte_one hi
      have := itA_at
      omega
    pool := fun _ ↦ ⟨fun hp ↦ hb (busyF (.inl (.inl hp))), fun hp ↦ hb (lateF hp)⟩ }

theorem no_steps : ¬ ProverAsm.Statement.TranscriptTier.InRegions ((fF).h0.block 200) q := fun ⟨b, hb, _⟩ ↦ by
  rw [show (fF).h0.block 200 = [] from rfl] at hb; cases hb

theorem sv_at (h : InRange (fF).sv 24 q) : 0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002018 := rgB (a := 0x20002000#64) h (by decide)

theorem firm (h : Cal q) (hs : q.toNat < 0x20002000 ∨ 0x20002018 ≤ q.toNat) : (fF).Firm q where
  toStill := still h
  steps := no_steps
  sv := fun h' ↦ by have := sv_at h'; omega

/-- The bytes that a pass writes. -/
def PassAt (n : Nat) : Prop :=
  (0x20002180 ≤ n ∧ n < 0x20002184) ∨ (0x10000B20 ≤ n ∧ n < 0x10000B24) ∨ (0x10000F20 ≤ n ∧ n < 0x10000F24) ∨ (0x10000BA8 ≤ n ∧ n < 0x10000BB0) ∨ (0x10000FA8 ≤ n ∧ n < 0x10000FB0)

omit [End] in
theorem seg_at {j : Nat} (hj : j < 2) (h : segReg fxF j q) : itA j + 0x88 ≤ q.toNat ∧ q.toNat < itA j + 0x90 := by
  obtain ⟨x, hx, hq⟩ := h
  simp only [fxF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases two hj with rfl | rfl <;> rcases hx with rfl | rfl <;> exact rgB hq (by decide)

theorem pass_at (h : (fF).PassW q) : PassAt q.toNat := by
  unfold PassAt
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, x, -, hx, -, hq⟩
  · have := seg_at hk h
    unfold itA at this
    rcases two hk with rfl | rfl <;> omega
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    have hx : x < 3 := hx
    replace hq : InRange (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x) 4 q := hq
    obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    · exact .inl (rgB hq (by decide))
    · exact .inr (.inl (rgB hq (by decide)))
    · exact .inr (.inr (.inl (rgB hq (by decide))))

omit [End] in
theorem not_pass {n : Nat} (h : n < 0x10000B20 ∨ (0x10000B24 ≤ n ∧ n < 0x10000BA8) ∨ (0x10000BB0 ≤ n ∧ n < 0x10000F20) ∨ (0x10000F24 ≤ n ∧ n < 0x10000FA8) ∨
    (0x10000FB0 ≤ n ∧ n < 0x20002180) ∨ 0x20002184 ≤ n) : ¬ PassAt n := by
  unfold PassAt
  omega

/-- The regions that `finish` writes or gives back. -/
theorem rs_at (h : ProverAsm.Statement.Commit.X64.InRegions (fF).rs0 q) :
    (0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002200) ∨ q = itT ∨ (0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320) := by
  obtain ⟨r, hr, hin⟩ := h
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (rgB (a := 0x20002000#64) (n := 24) hin (by decide))
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inl (WarmProve.byte_one hin))
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (rgB (a := 0x20002040#64) (n := 192) hin (by decide))
  · have hr : r ∈ [(qF, 0xE00)] := hr
    obtain rfl := List.mem_singleton.1 hr
    exact .inr (.inr (rgB (a := qF) (n := 0xE00) hin (by decide)))

omit [End] in
theorem vt_quiet' (tb : Tbl) : Quiet tb.vtLabel ∧ (tb.vtLabel, vtableCall, tb.kind.trampoline) ∈ proveImageAll.slots := by
  have key : ∀ tb ∈ Tbl.all, (tb.vtLabel ∈ ImageWindows.proveLabels ∧ (∀ s ∈ TwoState.busyStatics, s.1 ≠ tb.vtLabel) ∧ tb.vtLabel ∉ TwoState.roLabels) ∧
      (tb.vtLabel, vtableCall, tb.kind.trampoline) ∈ proveImageAll.slots := by decide +kernel
  exact key tb (by cases tb <;> decide)

omit [End] in
/-- A label's first bytes do not wrap around. -/
theorem lab_nw {l : Label} (hl : l ∈ ImageWindows.proveLabels) {n : Nat} (hn : n ≤ 0x4000) : NoWrap (addrOf l) n := by
  have h := TwoState.part_at factsS hl (o := 0) (n := n) (by omega)
  have e : (addrOf l).toNat = ImageWindows.idxAddr ImageWindows.proveLabels l + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  unfold NoWrap
  omega

omit [End] in
theorem vt_win' (tb : Tbl) (h : InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) : ∃ l, Quiet l ∧ Win l q :=
  ⟨_, (vt_quiet' tb).1, TwoState.win_of factsS (vt_quiet' tb).1.1 (o := vtableCall) (n := 8) (by decide) h⟩

/-! ## The entry -/

theorem sharedF : SharedApart σF 3016 pE wE 2 cellW (scW (startOf cellsAt)) (fF).rs0 (m0F dF) [] := by
  have s := TwoState.args_shared (L := [(0x20002000#64, 0x200), (itT, 1)]) (ts := []) factsS threadsS (dataF itT) (m := m0F dT0) (m0_mem _) (fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine .inl fun q hq ↦ TwoState.calm_area factsS ?_
      have := rgN (A := 0x20002000) (n := 0x200) hq (by decide)
      exact ⟨by omega, by omega⟩
    · exact .inr (.inl rfl)) (fun _ h ↦ absurd h List.not_mem_nil) (stackF dT0)
  unfold SharedApart at s ⊢
  rw [m0_mem] at s ⊢
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := s
  refine ⟨fun q hq ↦ s1 q (pool_same hq), s2, s3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, startF⟩
  · have hb := busyF hq
    obtain ⟨h1, h2, h3, h4⟩ := s4 q (use_same hq)
    refine ⟨fun h ↦ h1 (scr_mem.1 h), fun h ↦ h2 (own_sub h), h3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
    rcases rs_at ⟨r, hr, hin⟩ with h | rfl | h
    · have := busy_lt' hb; omega
    · exact h4 ⟨(itT, 1), List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), TwoState.it_self (by decide)⟩
    · have := busy_lt' hb; omega
  · obtain ⟨h1, h2, h3, h4, -⟩ := s5 h2 q hq
    refine ⟨fun h ↦ h1 (scr_mem.1 h), fun h ↦ h2 (own_sub h), h3, h4, fun r hr hin ↦ ?_⟩
    have h0 := (roF hq).1
    rcases rs_at ⟨r, hr, hin⟩ with h | rfl | h
    · omega
    · have := itA_at; omega
    · omega

theorem rtPreF : RtPre (wrt 64) 3016 σF (m0F dF) := by
  obtain ⟨-, -, -, h4, -, h6⟩ := (stackF dT0).rtPre factsS (dataF itT) (m0_mem _)
  refine ⟨⟨by show 3016 ≤ (0x20100988#64).toNat; decide, by show (0x20100988#64).toNat + 8 ≤ _; decide, fun i hi ↦ ?_⟩, by rw [m0_mem]; exact rtF.1, by rw [m0_mem]; exact rtF.2.1,
    fun q hq ho ↦ h4 q (scr_mem.1 hq) (own_sub ho), by rw [m0_mem]; exact rtF.2.2, fun l hl i hi h ↦ h6 l hl i hi (scr_mem.1 h)⟩
  rw [m0_mem]
  refine dF_some ?_
  have := scr_at (ProverAsm.Runtime.inRange_add hi)
  omega

/-- **What a function that dispatches asks at its entry.** -/
theorem entryF (tb : Tbl) : EntryOk (wrt 64) 3016 σF 2 pE wE cellW (fF).sc (fF).rs0 tb.vt (m0F dF) where
  rt := rtPreF
  ready := readyF
  shared := sharedF
  scr q hq := (stackF dF).scratch factsS threadsS hq
  given q hq := by
    have hi := itA_at
    have h : (0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002200) ∨ 0x30000000 ≤ q.toNat ∨ (0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320) :=
      (rs_at hq).imp_right fun h ↦ h.imp_left fun h ↦ by rw [h]; exact hi.1
    exact ⟨fun hs ↦ by have := scr_at hs; omega, WarmProve.got_byte factsS (by omega)⟩
  ro h2 q hq h := by
    obtain ⟨r, hr, hin⟩ := h
    exact absurd ((sharedF.2.2.2.2.1 h2 q hq).2.2.2.2 r hr hin) List.not_mem_nil
  vt q hq := by
    have hw := vt_win' tb hq
    have hl := quiet_low hw
    have hc : Cal q := .inr (.inr hw)
    refine ⟨dF_some (by omega), (cal_free hc).2, fun hs ↦ by have := scr_at hs; omega, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact (cal_free hc).1 (scrF ⟨r, hr, hin⟩)
    · have hi := itA_at
      rcases rs_at ⟨r, hr, hin⟩ with h | rfl | h <;> omega

/-! ## `FinPre` -/

omit [End] in
theorem live_at' (h : InLive σF q) : 0x10000080 ≤ q.toNat ∧ q.toNat < 0x10001320 := by
  obtain ⟨b, hb, h⟩ := h
  have := live_cases hb h
  omega

theorem stat_off (h : Statics q ∨ InRange cellW 8 q) : DispatchReads pE wE 2 cellW dF q :=
  h.elim (fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))) fun h ↦ .inr (.inr (.inr (.inl h)))

omit [End] in
/-- The statics that a dispatch reads, by address. -/
theorem stat_at (h : Statics q ∨ InRange cellW 8 q) : (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) := by
  rcases h with (h | h | h) | h
  · exact WarmProve.statics_at factsS threadsS (.inl h)
  · exact WarmProve.statics_at factsS threadsS (.inr (.inl h))
  · have := WarmProve.panic_at factsS h
    omega
  · exact WarmProve.statics_at factsS threadsS (.inr (.inr h))

theorem stat_firm (h : Statics q ∨ InRange cellW 8 q) : (fF).Firm q ∧ ¬ (fF).PassW q := by
  have hr := stat_off h
  obtain ⟨h1, h2, h3, h4⟩ := sharedF.2.2.2.1 q (.inl hr)
  have hl := stat_at h
  refine ⟨⟨⟨dF_some (by omega), ⟨h2, h3, fun i hi hs ↦ ?_⟩, fun hs ↦ by have := stk_at hs; omega, fun hi ↦ ?_, fun _ ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩, no_steps,
    fun hs ↦ by have := sv_at hs; omega⟩, fun hp ↦ not_pass (by omega) (pass_at hp)⟩
  · obtain ⟨r, hr, hin⟩ := scratch_regs hi hs
    exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
  · exact h4 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hi⟩
  · refine sharedF.1 q hp ?_
    rcases h with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  · obtain ⟨-, -, l3, l4⟩ := readyF.2.2.1 (Nat.le_refl 2) q hp
    rcases h with (h | h | h) | h
    · exact l3 (.inl h)
    · exact l3 (.inr (.inl h))
    · exact l4 h
    · exact l3 (.inr (.inr h))

theorem finStack : (fF).FinStack where
  frame := ⟨by show 568 + 8 ≤ (0x20100000#64).toNat; decide, by show (0x20100000#64).toNat + 2448 ≤ _; decide⟩
  align := by show (0x20100000#64).toNat % 16 = 0; decide
  sr := Nat.le_refl _
  sm := Nat.le_refl _
  sa := Nat.le_refl _
  sap := by show 336 + 232 ≤ 568; decide
  sw := Nat.zero_le _
  sd := by show 208 + drainFrame ≤ 336; decide
  L55 := by show 2 < 2 ^ 55; decide
  low q hq := by
    have h := stk_at hq
    show InRange (0x20100988#64 - BitVec.ofNat 64 3016) (3016 + 8) q
    rw [show 0x20100988#64 - BitVec.ofNat 64 3016 = BitVec.ofNat 64 0x200FFDC0 by decide]
    exact rgN' (by omega) (by decide)
  noLive q hq h := by have := stk_at hq; have := live_at' h; omega
  wL := by show WordAt dF (0x20100000#64 + BitVec.ofNat 64 16) 8 2; exact Cells1216.word_off holdsR (v := 2#64) (by decide) (by decide) rfl
  wBase := by show WordAt dF (0x20100000#64 + BitVec.ofNat 64 24) 8 qF.toNat; exact Cells1216.word_off holdsR (by decide) (by decide) rfl
  wEnd := by show WordAt dF (0x20100000#64 + BitVec.ofNat 64 104) 8 (outA qF 2).toNat; exact Cells1216.word_off holdsR (by decide) (by decide) rfl
  wSv := by show WordAt dF (0x20100000#64 + BitVec.ofNat 64 272) 8 (0x20002000#64).toNat; exact Cells1216.word_off holdsR (by decide) (by decide) rfl
  wMask := by show WordAt dF (0x20100000#64 + BitVec.ofNat 64 984) 8 (BitVec.ofNat 64 (2 ^ 55 - 2)).toNat; exact Cells1216.word_off holdsR (by decide) (by decide) rfl
  wRows := by show WordAt dF (0x20100000#64 + BitVec.ofNat 64 992) 8 (0x20002040#64).toNat; exact Cells1216.word_off holdsR (by decide) (by decide) rfl

theorem finPool : (fF).FinPool (wrt 64) where
  entry := entryF
  pub :=
    { topo := readyF.1.1
      inTask := wordAt_of_digits (by decide) fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        have := itA_at
        show dF.get? (itT + BitVec.ofNat 64 0) = _
        rw [BitVec.add_zero, dF_off (by omega), TwoState.it_clear factsS threadsS (dataF itT)]
        rfl
      cellW := readyF.1.2.2.1
      w0 := by show 0 < 2; decide
      topoNw := topo_nw
      poolNw := pool_nw
      panicNw := panic_nw
      itStatics := it_statics
      itCell := it_cell
      itOwn := fun h ↦ it_own (own_sub h)
      itGot := it_got }
  tlt := by show 2 < 2 ^ 64; decide
  itM := dF_some (show itT.toNat < _ by have := itA_at; omega)
  itOff := ⟨fun h ↦ it_own (own_sub h), it_got, fun i hi hs ↦ TwoState.it_scratch threadsS (scratch_regs hi hs)⟩
  roPass _ q hq h := not_pass (by have := (roF hq).1; omega) (pass_at h)

theorem finSteps : (fF).FinSteps where
  hdr := ⟨by show WordAt dF 0x20002000#64 8 0; q_at, by show WordAt dF (0x20002000#64 + 8#64) 8 0; q_at, by show WordAt dF (0x20002000#64 + 16#64) 8 0; q_at, Nat.zero_le _⟩
  cap63 := by show 200 * 0 < 2 ^ 63; decide
  bytes i hi := absurd hi (Nat.not_lt_zero _)
  B0len := rfl
  blen := Nat.zero_le _
  blk b hb := by rw [show (fF).h0.block 200 = [] from rfl] at hb; cases hb
  svNw := by show NoWrap 0x20002000#64 24; unfold NoWrap; decide
  outNw := by show qF.toNat + 584 * 2 < 2 ^ 64; decide
  outLn j hj := by show WordAt dF (outA qF j + 568#64) 8 0; rcases two hj with rfl | rfl <;> b_at
  outNl j hj := by show WordAt dF (outA qF j + 576#64) 8 0; rcases two hj with rfl | rfl <;> b_at
  lnNw _ _ := by show NoWrap 0#64 (200 * 0); unfold NoWrap; decide
  lanes _ _ _ hq := absurd hq (Nat.not_lt_zero _)
  svOff q hq := by
    have := sv_at hq
    exact ⟨still (.inr (.inl (by omega))), fun hp ↦ not_pass (by omega) (pass_at hp), no_steps⟩
  stepsOff _ hq := absurd hq no_steps

theorem nc_xor {tb : Tbl} {j c : Nat} (h : c < (fF).A.nc tb j) : tb = .xor ∧ c = 0 := by
  replace h : c < if tb = .xor then 1 else 0 := h
  split at h
  · exact ⟨by assumption, by omega⟩
  · omega

theorem finRows : (fF).FinRows where
  sfNw := by show NoWrap 0x20002040#64 192; unfold NoWrap; decide
  vec tb := by
    show ProverAsm.Statement.RawVec.RawVecAt dF (0x20002040#64 + BitVec.ofNat 64 tb.H) ⟨0#64, 0#64⟩
    unfold ProverAsm.Statement.RawVec.RawVecAt
    cases tb <;> exact ⟨by q_at, by q_at⟩
  clen tb := by show WordAt dF (0x20002040#64 + BitVec.ofNat 64 tb.H + 16#64) 8 0; cases tb <;> q_at
  len tb := by show WordAt dF (0x20002040#64 + BitVec.ofNat 64 (tb.H + 24)) 8 0; cases tb <;> q_at
  c0cap _ := Nat.le_refl _
  cap63 _ := by show 24 * 0 < 2 ^ 63; decide
  c0le _ := Nat.zero_le _
  ptrs _ c hc := absurd hc (Nat.not_lt_zero _)
  op j hj := by show WordAt dF (outA qF j + 32#64) 8 (BitVec.ofNat 64 (itA j)).toNat; rcases two hj with rfl | rfl <;> b_at
  ol j hj := by show WordAt dF (outA qF j + 40#64) 8 1; rcases two hj with rfl | rfl <;> b_at
  cp tb j hj := by
    show WordAt dF (outA qF j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 8 (aF.cp tb j).toNat
    rcases two hj with rfl | rfl <;> cases tb <;> b_at
  nc tb j hj := by
    show WordAt dF (outA qF j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8 (aF.nc tb j)
    rcases two hj with rfl | rfl <;> cases tb <;> b_at
  cl tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_xor hc
    show WordAt dF ((aF.Q qF 2 0 .xor).vec j 0 + 16#64) 8 1
    rcases two hj with rfl | rfl <;> b_at
  srcW tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_xor hc
    show WordAt dF ((aF.Q qF 2 0 .xor).vec j 0 + 8#64) 8 (BitVec.ofNat 64 (itA j + 0x80)).toNat
    rcases two hj with rfl | rfl <;> b_at
  tasks tb := by show 32 * (aF.Q qF 2 0 tb).chunksBefore 2 < 2 ^ 62; cases tb <;> decide +kernel
  rowsLt tb := by show aF.start tb + (aF.Q qF 2 0 tb).rowsBefore 2 0 < 2 ^ 62; cases tb <;> decide +kernel

theorem finBlks : (fF).FinBlks where
  live b hb := by
    have hb : b ∈ [(qF, 0xE00)] := hb
    obtain rfl := List.mem_singleton.1 hb
    exact List.mem_cons_self
  steps b _ h := by rw [show (fF).h0.block 200 = [] from rfl] at h; cases h
  lines b hb i _ h := by
    have hb : b ∈ [(qF, 0xE00)] := hb
    obtain rfl := List.mem_singleton.1 hb
    exact absurd (congrArg Prod.snd h) (by show (0xE00 : Nat) ≠ 0; decide)
  sfApart _ _ _ b hb := by cases hb
  chunkNe _ c hc := absurd hc (Nat.not_lt_zero _)
  chunkInj _ c _ hc := absurd hc (Nat.not_lt_zero _)
  bsOther b _ h := by cases h
  rsNw tb j hj := by
    show NoWrap (outA qF j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
    unfold NoWrap
    rcases two hj with rfl | rfl <;> cases tb <;> decide +kernel
  vecNw tb j hj := by
    show NoWrap (aF.cp tb j) (24 * aF.nc tb j + 8)
    unfold NoWrap
    rcases two hj with rfl | rfl <;> cases tb <;> decide +kernel
  rsB tb j hj := by
    refine ⟨(qF, 0xE00), List.mem_singleton_self _, ?_⟩
    show InBlock (qF, 0xE00) (outA qF j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
    unfold InBlock
    rcases two hj with rfl | rfl <;> cases tb <;> decide +kernel
  vecB tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_xor hc
    refine ⟨(qF, 0xE00), List.mem_singleton_self _, ?_⟩
    show InBlock (qF, 0xE00) ((aF.Q qF 2 0 .xor).vec j 0 + 8#64) 16
    unfold InBlock
    rcases two hj with rfl | rfl <;> decide +kernel
  srcB tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_xor hc
    refine ⟨(qF, 0xE00), List.mem_singleton_self _, ?_⟩
    show InBlock (qF, 0xE00) (BitVec.ofNat 64 (itA j + 0x80)) (Tbl.xor.kind.size * 1)
    unfold InBlock
    rcases two hj with rfl | rfl <;> decide +kernel
  offsB tb j hj c hc := by
    refine ⟨(qF, 0xE00), List.mem_singleton_self _, ?_⟩
    show InBlock (qF, 0xE00) (BitVec.ofNat 64 (itA j)) (4 * 1)
    unfold InBlock
    rcases two hj with rfl | rfl <;> decide +kernel

theorem rows_at' (h : InRange (fF).rows 192 q) : 0x20002040 ≤ q.toNat ∧ q.toNat < 0x20002100 := rgB (a := 0x20002040#64) h (by decide)

omit [End] in
theorem tlsld_quiet : Quiet inTaskTlsld := by
  unfold TwoState.Quiet
  decide +kernel

omit [End] in
theorem tlsld_win (h : InRange (addrOf inTaskTlsld) 16 q) : ∃ l, Quiet l ∧ Win l q := ⟨_, tlsld_quiet, TwoState.win_of0 factsS tlsld_quiet.1 (by decide) h⟩

theorem bytes_reads (hq : (fF).Reads q) : (fF).Firm q ∧ ¬ (fF).PassW q := by
  rcases hq with h | ⟨tb, c, hc, -⟩ | ⟨tb, h⟩ | h | h | h | ⟨tb, j, hj, c, hc, h⟩ | h
  · have := rows_at' h
    exact ⟨firm (.inr (.inl (by omega))) (by omega), fun hp ↦ not_pass (by omega) (pass_at hp)⟩
  · exact absurd hc (Nat.not_lt_zero _)
  · have hw := vt_win' tb h
    have := quiet_low hw
    exact ⟨firm (.inr (.inr hw)) (by omega), fun hp ↦ not_pass (by omega) (pass_at hp)⟩
  · have hw := tlsld_win h
    have := quiet_low hw
    exact ⟨firm (.inr (.inr hw)) (by omega), fun hp ↦ not_pass (by omega) (pass_at hp)⟩
  · exact stat_firm (.inl h)
  · exact stat_firm (.inr h)
  · obtain ⟨rfl, rfl⟩ := nc_xor hc
    replace h : InRange ((aF.Q qF 2 0 .xor).vec j 0 + 8#64) 16 q := h
    have : itA j + 0x48 ≤ q.toNat ∧ q.toNat < itA j + 0x58 := by rcases two hj with rfl | rfl <;> exact rgB h (by decide +kernel)
    unfold itA at this
    rcases two hj with rfl | rfl <;> exact ⟨firm (.inl (by omega)) (by omega), fun hp ↦ not_pass (by omega) (pass_at hp)⟩
  · have : 0x10000520 ≤ q.toNat ∧ q.toNat < 0x100009B0 := rgB (a := qF) (n := 584 * 2) h (by decide)
    exact ⟨firm (.inl (by omega)) (by omega), fun hp ↦ not_pass (by omega) (pass_at hp)⟩

theorem bytes_srcs (hq : (fF).SrcReads q) : (fF).Firm q := by
  obtain ⟨tb, j, hj, c, hc, h⟩ := hq
  obtain ⟨rfl, rfl⟩ := nc_xor hc
  have : 0x10000520 ≤ q.toNat ∧ q.toNat < 0x10001320 := by
    rcases h with h | h
    · replace h : InRange (BitVec.ofNat 64 (itA j + 0x80)) (Tbl.xor.kind.size * 1) q := h
      rcases two hj with rfl | rfl <;> exact rgB h (by decide +kernel)
    · replace h : InRange (BitVec.ofNat 64 (itA j)) (4 * 1) q := h
      rcases two hj with rfl | rfl <;> exact rgB h (by decide +kernel)
  exact firm (.inl this) (by omega)

theorem bytes_pc (tb : Tbl) {j : Nat} (hj : j < 2) {c : Nat} (hc : c < (fF).A.nc tb j) {i : Nat} (hi : i < 1) {b : Nat} (hb : b < 4) :
    ¬ (fF).PassW ((fF).A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 tb.kind.pcOff + BitVec.ofNat 64 b) := fun hp ↦ by
  obtain ⟨rfl, rfl⟩ := nc_xor hc
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  have hn : ∀ j < 2, ∀ b < 4, itA j + 0x80 ≤ (BitVec.ofNat 64 (itA j + 0x80) + BitVec.ofNat 64 (Tbl.xor.kind.size * 0) + BitVec.ofNat 64 Tbl.xor.kind.pcOff + BitVec.ofNat 64 b).toNat ∧
      (BitVec.ofNat 64 (itA j + 0x80) + BitVec.ofNat 64 (Tbl.xor.kind.size * 0) + BitVec.ofNat 64 Tbl.xor.kind.pcOff + BitVec.ofNat 64 b).toNat < itA j + 0x84 := by decide +kernel
  have h := hn j hj b hb
  refine not_pass ?_ (show PassAt (BitVec.ofNat 64 (itA j + 0x80) + BitVec.ofNat 64 (Tbl.xor.kind.size * 0) + BitVec.ofNat 64 Tbl.xor.kind.pcOff + BitVec.ofNat 64 b).toNat from pass_at hp)
  generalize (BitVec.ofNat 64 (itA j + 0x80) + BitVec.ofNat 64 (Tbl.xor.kind.size * 0) + BitVec.ofNat 64 Tbl.xor.kind.pcOff + BitVec.ofNat 64 b).toNat = N at h ⊢
  unfold itA at h
  rcases two hj with rfl | rfl <;> omega

theorem bytes_dead (hq : InRange (fF).rows 192 q ∨ (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange (fF).it 1 q ∨ InRange (fF).cell 8 q ∨
    InRange (addrOf inTaskTlsld) 16 q) (h : InLive σF q) : False := by
  have := live_at' h
  have hi := itA_at
  rcases hq with hq | ⟨tb, hq⟩ | hq | hq | hq | hq
  · have := rows_at' hq; omega
  · have := quiet_low (vt_win' tb hq); omega
  · have := stat_at (.inl hq); omega
  · obtain rfl : q = itT := WarmProve.byte_one hq; omega
  · have := stat_at (.inr hq); omega
  · have := quiet_low (tlsld_win hq); omega

theorem bytes_hdr (hq : InRange (fF).rows 192 q) : ¬ (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∧ ¬ Statics q ∧ ¬ InRange (fF).cell 8 q ∧
    ¬ InRange (addrOf inTaskTlsld) 16 q := by
  have := rows_at' hq
  exact ⟨fun ⟨tb, h⟩ ↦ by have := quiet_low (vt_win' tb h); omega, fun h ↦ by have := stat_at (.inl h); omega, fun h ↦ by have := stat_at (.inr h); omega,
    fun h ↦ by have := quiet_low (tlsld_win h); omega⟩

/-- A word of a vtable of the image. -/
theorem slot_word {a b : Label} {o : Nat} (h : (a, o, b) ∈ proveImageAll.slots) : WordAt dF ((Kraken.label! a).toBitVec + BitVec.ofNat 64 o) 8 (Kraken.label! b).toBitVec.toNat :=
  fileF.slot (a, o, b) h

theorem vt_word' (tb : Tbl) : WordAt dF (tb.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! tb.kind.trampoline).toBitVec.toNat := by
  unfold Tbl.vt
  exact slot_word (vt_quiet' tb).2

omit [End] in
theorem tlsld_mem : inTaskTlsld ∈ proveImageAll.tls := by decide +kernel

theorem xtls_word : WordAt dF (addrOf inTaskTlsld + 8#64) 8 0 := by
  have h := (TwoState.index_at factsS (dataF itT) tlsld_mem).2.2
  refine h.of_agree fun i hi ↦ dF_off ?_
  have := quiet_low (tlsld_win (inRange_word (N := 16) (o := 8) (i := i) (by decide) (by omega)))
  have e : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [e]
  omega

theorem finBytes : (fF).FinBytes where
  reads _ hq := bytes_reads hq
  srcs _ hq := bytes_srcs hq
  pcKeep tb _ hj _ hc _ hi _ hb := bytes_pc tb hj hc hi hb
  noLive _ hq h := bytes_dead hq h
  hdrApart _ hq := bytes_hdr hq
  vt tb := vt_word' tb
  vtNw tb := lab_nw (vt_quiet' tb).1.1 (by decide)
  xtlsNw := lab_nw tlsld_quiet.1 (by decide)
  xtlsOff := xtls_word

/-- **What holds at `finish`'s first block.** -/
theorem finPre : (fF).FinPre (wrt 64) := ⟨finStack, finPool, finSteps, finRows, finBlks, finBytes⟩

/-! ## The fixups -/

/-- Output `j`'s segment: two fixups, of the first two counts of its row, on the overlay's cell. -/
noncomputable def segF (j : Nat) : Segment := { WitnessTwo.segment j with fixups := #[⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩] }

/-- What the fixups read of it. -/
abbrev fpF (j : Nat) : BitVec 64 := BitVec.ofNat 64 (itA j + 0x100)
abbrev ctF (j : Nat) : BitVec 64 := BitVec.ofNat 64 (itA j + 0x1A0)
def cpF (j t : Nat) : BitVec 64 := if t = 0 then BitVec.ofNat 64 (itA j + 0x40) else 0#64

def sbF (q : BitVec 64) : Prop := ∃ j < 2, SegFixupsReads (outA qF j) (fpF j) (ctF j) 2 1 (cpF j) WitnessTwo.nch q

theorem ctrlF {j i : Nat} (hj : j < 2) (hi : i < 17) : dF.get? (ctF j + BitVec.ofNat 64 i) = some (if i = 0 then 0 else 0xFF) := by
  have key : ∀ j < 2, ∀ i < 17, ctF j + BitVec.ofNat 64 i = qF + BitVec.ofNat 64 (0x7A0 + 0x400 * j + i) ∧ wf blkW (0x7A0 + 0x400 * j + i) = if i = 0 then 0 else 0xFF := by decide +kernel
  obtain ⟨h1, h2⟩ := key j hj i hi
  rw [h1, holdsB _ (by omega), h2]

theorem segFixups {j : Nat} (hj : j < 2) :
    SegFixupsAt dF (outA qF j) (segF j) (fpF j) (ctF j) (WitnessTwo.table j) (cpF j) WitnessTwo.nch (fun i ↦ BitVec.ofNat 64 (itA j + 0x88 + 4 * i)) (fxF j) where
  vecPtr := by rcases two hj with rfl | rfl <;> b_at
  vecLen := by show WordAt dF (outA qF j + 328#64) 8 2; rcases two hj with rfl | rfl <;> b_at
  fpLow := by show (fpF j).toNat + 12 * 2 < 2 ^ 64; rcases two hj with rfl | rfl <;> decide
  fixup i hi := by
    have hi : i < 2 := hi
    rcases two hj with rfl | rfl <;> rcases two hi with rfl | rfl
    · exact ⟨by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 1 0; b_at, by show WordAt dF _ 1 0; b_at, by show 0 < 6; decide⟩
    · exact ⟨by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 1 1; b_at, by show WordAt dF _ 1 0; b_at, by show 0 < 6; decide⟩
    · exact ⟨by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 1 0; b_at, by show WordAt dF _ 1 0; b_at, by show 0 < 6; decide⟩
    · exact ⟨by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 4 0; b_at, by show WordAt dF _ 1 1; b_at, by show WordAt dF _ 1 0; b_at, by show 0 < 6; decide⟩
  table :=
    { ptr := by rcases two hj with rfl | rfl <;> b_at
      mask := by show WordAt dF (outA qF j + 408#64 + 8#64) 8 1; rcases two hj with rfl | rfl <;> b_at
      items := by show WordAt dF (outA qF j + 408#64 + 24#64) 8 1; rcases two hj with rfl | rfl <;> b_at
      ctrlBytes := fun _ i hi ↦ ctrlF hj hi
      emptyCtrl := fun h ↦ absurd (show (1 : Nat) = 0 from h) (by decide)
      key := fun i _ hf ↦ by
        obtain rfl := WitnessTwo.full_zero hf
        rw [Nat.zero_and]
        show WordAt dF (bucketAt (ctF j) 0) 4 0
        rcases two hj with rfl | rfl <;> b_at
      delta := fun i _ hf ↦ by
        obtain rfl := WitnessTwo.full_zero hf
        rw [Nat.zero_and]
        show WordAt dF (bucketAt (ctF j) 0 + 44#64) 4 ((3 + j) % 2 ^ 32)
        rcases two hj with rfl | rfl <;> b_at }
  rep := WitnessTwo.table_rep j
  chunks t ht := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    all_goals rcases two hj with rfl | rfl <;> exact ⟨by b_at, by b_at⟩
  count i hi := by
    have hi : i < 2 := hi
    rcases two hi with rfl | rfl
    · refine ⟨by show 0 / 2 ^ 14 < WitnessTwo.nch 0; decide, by show FieldOk 0 0; unfold FieldOk; decide, itA j + 0x80, 1, ?_, ?_, by show 0 % 2 ^ 14 < 1; decide, rfl⟩
      · show WordAt dF (cpF j 0 + BitVec.ofNat 64 (24 * (0 / 2 ^ 14) + 8)) 8 _
        rcases two hj with rfl | rfl <;> b_at
      · show WordAt dF (cpF j 0 + BitVec.ofNat 64 (24 * (0 / 2 ^ 14) + 16)) 8 _
        rcases two hj with rfl | rfl <;> b_at
    · refine ⟨by show 0 / 2 ^ 14 < WitnessTwo.nch 0; decide, by show FieldOk 0 1; unfold FieldOk; decide, itA j + 0x80, 1, ?_, ?_, by show 0 % 2 ^ 14 < 1; decide, rfl⟩
      · show WordAt dF (cpF j 0 + BitVec.ofNat 64 (24 * (0 / 2 ^ 14) + 8)) 8 _
        rcases two hj with rfl | rfl <;> b_at
      · show WordAt dF (cpF j 0 + BitVec.ofNat 64 (24 * (0 / 2 ^ 14) + 16)) 8 _
        rcases two hj with rfl | rfl <;> b_at
  cell i hi := by
    have hi : i < 2 := hi
    rcases two hi with rfl | rfl <;> rfl
  list := by
    show fxF j = [(BitVec.ofNat 64 (itA j + 0x88 + 4 * 0), (3 + j) % 2 ^ 32), (BitVec.ofNat 64 (itA j + 0x88 + 4 * 1), (3 + j) % 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl

/-- What the trampoline reads of the outputs, by address. -/
def SegAt (n : Nat) : Prop :=
  (0x10000520 ≤ n ∧ n < 0x100009B0) ∨ (0x10000B68 ≤ n ∧ n < 0x10000B78) ∨ (0x10000C20 ≤ n ∧ n < 0x10000CE0) ∨ (0x10000F68 ≤ n ∧ n < 0x10000F78) ∨ (0x10001020 ≤ n ∧ n < 0x100010E0)

omit [End] in
theorem sb_at (h : sbF q) : SegAt q.toNat := by
  obtain ⟨j, hj, h⟩ := h
  have pick : ((0x10000520 ≤ q.toNat ∧ q.toNat < 0x100009B0) ∨ (itA j + 0x48 ≤ q.toNat ∧ q.toNat < itA j + 0x58) ∨ (itA j + 0x100 ≤ q.toNat ∧ q.toNat < itA j + 0x1C0)) → SegAt q.toNat := by
    unfold SegAt itA
    rcases two hj with rfl | rfl <;> omega
  refine pick ?_
  rcases h with h | h | ⟨t, ht, h⟩ | ⟨i, hi, h⟩ | ⟨-, i, hi, rfl⟩ | ⟨-, i, hi, h | h⟩ | ⟨t, ht, c, hc, h⟩
  · exact .inl (by rcases two hj with rfl | rfl <;> exact rgB h (by decide))
  · exact .inl (by rcases two hj with rfl | rfl <;> exact rgB h (by decide))
  · exact .inl (rgB h ((show ∀ j < 2, ∀ t < 6, (outA qF j + BitVec.ofNat 64 (56 + 32 * t)).toNat + 16 ≤ 2 ^ 64 ∧ 0x10000520 ≤ (outA qF j + BitVec.ofNat 64 (56 + 32 * t)).toNat ∧
      (outA qF j + BitVec.ofNat 64 (56 + 32 * t)).toNat + 16 ≤ 0x100009B0 by decide +kernel) j hj t ht))
  · exact .inr (.inr (by rcases two hj with rfl | rfl <;> rcases two hi with rfl | rfl <;> exact rgB h (by decide)))
  · exact .inr (.inr ((show ∀ j < 2, ∀ i < 1 + 16, itA j + 0x100 ≤ (ctF j + BitVec.ofNat 64 i).toNat ∧ (ctF j + BitVec.ofNat 64 i).toNat < itA j + 0x1C0 by decide +kernel) j hj i hi))
  · exact .inr (.inr (by rcases two hj with rfl | rfl <;> rcases two (Nat.lt_succ_of_le hi) with rfl | rfl <;> exact rgB h (by decide)))
  · exact .inr (.inr (by rcases two hj with rfl | rfl <;> rcases two (Nat.lt_succ_of_le hi) with rfl | rfl <;> exact rgB h (by decide)))
  · obtain rfl : t = 0 := by unfold WitnessTwo.nch at hc; split at hc <;> omega
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    exact .inr (.inl (by rcases two hj with rfl | rfl <;> exact rgB h (by decide)))

omit [End] in
theorem jt_quiet : Quiet fixupsJT ∧ (fixupsJT, (List.range 6).map fixupsArm) ∈ proveImageAll.jumps := by
  unfold TwoState.Quiet
  decide +kernel

omit [End] in
theorem fixvt_quiet : Quiet Fix.fixVt ∧ (Fix.fixVt, vtableCall, finishFixupsTrampoline) ∈ proveImageAll.slots := by
  unfold TwoState.Quiet
  decide +kernel

omit [End] in
theorem jt_win (h : InRange (addrOf fixupsJT) 24 q) : ∃ l, Quiet l ∧ Win l q := ⟨_, jt_quiet.1, TwoState.win_of0 factsS jt_quiet.1.1 (by decide) h⟩

theorem fixReads_at (h : (fF).FixReads sbF q) : SegAt q.toNat ∨ ∃ l, Quiet l ∧ Win l q := by
  rcases h with h | h | h
  · exact .inl (.inl (rgB (a := qF) (n := 584 * 2) h (by decide)))
  · exact .inl (sb_at h)
  · exact .inr (jt_win h)

theorem fixWrites_at (h : (fF).FixWrites q) : (0x10000BA8 ≤ q.toNat ∧ q.toNat < 0x10000BB0) ∨ (0x10000FA8 ≤ q.toNat ∧ q.toNat < 0x10000FB0) := by
  obtain ⟨k, hk, h⟩ := h
  have := seg_at hk h
  unfold itA at this
  rcases two hk with rfl | rfl <;> omega

theorem job_cal (h : (fF).FixReads sbF q ∨ (fF).FixWrites q) : Cal q := by
  rcases h with h | h
  · exact (fixReads_at h).imp (fun h ↦ by unfold SegAt at h; omega) .inr
  · exact .inl (by have := fixWrites_at h; omega)

theorem fix_jt {i : Nat} (hi : i < 6) : JTEntryAt dF i := by
  obtain ⟨v, w1, w2⟩ := fileF.jump _ jt_quiet.2 i (by simpa using hi)
  refine ⟨v.toNat, w1, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  simpa using w2

omit [End] in
theorem fix_apart {k k' : Nat} (hk : k < 2) (hk' : k' < 2) (hn : k ≠ k') (h : segReg fxF k q) (h' : segReg fxF k' q) : False := by
  have := seg_at hk h
  have := seg_at hk' h'
  unfold itA at *
  omega

theorem fix_reads (h : (fF).FixReads sbF q) (h' : (fF).FixWrites q) : False := by
  have hw := fixWrites_at h'
  rcases fixReads_at h with h | h
  · unfold SegAt at h
    omega
  · have := quiet_low h
    omega

theorem fix_vt (h : InRange (addrOf Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 q) : (fF).Still q ∧ ¬ (fF).PassW q ∧ ¬ scratchRet (fF).m0 (fF).S0 q := by
  have hw : ∃ l, Quiet l ∧ Win l q := ⟨_, fixvt_quiet.1, TwoState.win_of factsS fixvt_quiet.1.1 (o := vtableCall) (n := 8) (by decide) h⟩
  have := quiet_low hw
  exact ⟨still (.inr (.inr hw)), fun hp ↦ not_pass (by omega) (pass_at hp), fun hs ↦ by have := scr_at hs; omega⟩

theorem it_word' : WordAt dF (0x20100000#64 + BitVec.ofNat 64 64) 8 itT.toNat := Cells1216.word_off holdsR (by decide) (by decide) rfl

theorem fix_segs {k : Nat} (hk : k < 2) : ∃ s fp ctrl t cp nch addr, SegFixupsAt dF (qF + BitVec.ofNat 64 (584 * k)) s fp ctrl t cp nch addr (fxF k) ∧
    ∀ q, SegFixupsReads (qF + BitVec.ofNat 64 (584 * k)) fp ctrl s.fixups.size t.mask cp nch q → (fF).FixSegs sbF q :=
  ⟨segF k, fpF k, ctF k, WitnessTwo.table k, cpF k, WitnessTwo.nch, _, segFixups hk, fun _ hq ↦ .inr ⟨k, hk, hq⟩⟩

theorem fix_low (h : (fF).FixReads sbF q ∨ (fF).FixWrites q) : q.toNat + 1 < 2 ^ 64 := by
  have := cal_low (job_cal h)
  omega

theorem fix_pool (h : (fF).FixReads sbF q ∨ (fF).FixWrites q) (h' : PoolBytes σF 2 pE wE cellW tbE dF q) : False := (cal_free (job_cal h)).1 (busyF h')

theorem fixvt_word : WordAt dF (addrOf Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! finishFixupsTrampoline).toBitVec.toNat := by
  unfold addrOf
  exact slot_word fixvt_quiet.2

/-- **What the fixups' pass needs** besides `FinPre`. -/
theorem fixPre : (fF).FixPre sbF where
  wIt := it_word'
  outLow := by show qF.toNat + 584 * 2 < 2 ^ 64; decide
  segs _ hk := fix_segs hk
  jtNw := lab_nw jt_quiet.1.1 (by decide)
  jt _ hi := fix_jt hi
  apart _ _ hk hk' hn _ h h' := fix_apart hk hk' hn h h'
  reads _ h h' := fix_reads h h'
  still q h := still (job_cal h)
  low _ h := fix_low (h.imp_left (·.imp_right .inl))
  pool _ _ h h' := fix_pool h h'
  vt := fixvt_word
  vtNw := lab_nw fixvt_quiet.1.1 (by decide)
  vtOff _ h := fix_vt h

omit [End] in
/-- Each output's two counts are apart. -/
theorem fx_apart {j : Nat} (hj : j < 2) : (fxF j).Pairwise fun f g ↦ Apart f.1 4 g.1 4 := by
  unfold Apart
  rcases two hj with rfl | rfl <;> decide

/-- No count reaches `2 ^ 32` with its delta: the counts are `4` and `6`. -/
theorem fx_sum {j : Nat} (hj : j < 2) : ∀ f ∈ fxF j, wordOf dF f.1 4 + f.2 < 2 ^ 32 := fun f hf ↦ by
  have h1 : WordAt dF (BitVec.ofNat 64 (itA j + 0x88)) 4 4 := by rcases two hj with rfl | rfl <;> b_at
  have h2 : WordAt dF (BitVec.ofNat 64 (itA j + 0x8C)) 4 6 := by rcases two hj with rfl | rfl <;> b_at
  simp only [fxF, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · show wordOf dF (BitVec.ofNat 64 (itA j + 0x88)) 4 + (3 + j) < _
    rw [h1.2]; omega
  · show wordOf dF (BitVec.ofNat 64 (itA j + 0x8C)) 4 + (3 + j) < _
    rw [h2.2]; omega

end

/-- The machine at directive 3625. -/
def m567 [End] : MachineData where
  regs := { rsp := 0x20100000 }
  dmem := dF
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem placed_closure02 : ∃ k, NativeRustcX64.Placed ExecuteRunClosure02.code k :=
  placedS (f := Place.Execute3.fExecuteRunClosure02) (Place.Lists.in_Execute3 (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))) (by decide +kernel)

/-- **C6.03 (`FinishMemoryFixup`): its premises hold together on one host**, with two threads, two outputs, and two fixups in each. -/
theorem c603_joint : ∃ (_ : Host) (F : FinG) (rt : Runtime) (k kt : Nat) (sb : BitVec 64 → Prop) (st : MachineState),
    (F.T = 2 ∧ F.L = 2 ∧ ∀ i < F.L, (F.fx i).length = 2) ∧
    NativeRustcX64.Placed SegmentsRun.code k ∧ NativeRustcX64.Placed ExecuteRunClosure02.code kt ∧ ClaimDrains rt F.Sd F.cell F.off ∧ 208 ≤ F.Sd ∧ rt.budget ≤ F.Sd ∧ F.FinPre rt ∧
      F.FixPre sb ∧ st.pc = Host.addrOf (k + 3625) ∧ reg st.data .rsp = F.R ∧ st.data.df = false ∧ st.data.dmem = F.d ∧
      (∀ i < F.L, (F.fx i).Pairwise fun f g ↦ Apart f.1 4 g.1 4) ∧ ∀ i < F.L, ∀ f ∈ F.fx i, wordOf F.d f.1 4 + f.2 < 2 ^ 32 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_segments
  obtain ⟨kt, hkt⟩ := placed_closure02
  obtain ⟨-, hD, -⟩ := stand_contracts (B := 64) (S := 64) (Nat.le_refl _) 208
  exact ⟨_, fF, wrt 64, k, kt, sbF, ⟨m567, Host.addrOf (k + 3625)⟩, ⟨rfl, rfl, fun _ _ ↦ rfl⟩, hk, hkt, (hD 208 (by decide) (Nat.le_refl _)).claims, Nat.le_refl _,
    by show 64 ≤ 208; decide, finPre, fixPre, rfl, rfl, rfl, rfl, fun _ h ↦ fx_apart h, fun _ h ↦ fx_sum h⟩

#guard_axioms c603_joint

end ProverX64V3Clmul.Runtime.Witness.Joint.Fixups
