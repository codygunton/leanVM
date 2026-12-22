module

public import Bridge.ProverAsm.Statement.Glue.Announce
public import ProverAsm.Witness.Commit
public import ProverAsm.Heavy

/-!
# The transcript prologue's precondition holds

`announce_pre`: one entry state `sA` on which `AnnouncePre` holds at `proveAnnounceLoc`, so none of its hypotheses
is vacuous: `prove_execution`'s `2888`-byte frame at RSP `0x200000` with `512` bytes of stack below it, the IV's four
words `184` bytes into the `Program` at RBP, the public input's two halves, two placements (`Some(3)`, `None`), the
memory's log-size `20`, six row counts and the rate `1`.

The runtime is one whose invariant always holds, owning nothing, no block live; the pool is one started thread
(as `ProverAsm.Witness.Commit`'s, at the same addresses); the labels (`labelTab`) put `TOPOLOGY`, `POOL`,
`GLOBAL_PANIC_COUNT`, the round constants and `committed_size`'s three constants apart, `.LCPI325_2` 16-aligned as
`tableAlign` asks, the runtime's GOT slots from `0x91000`. The memory is the bytes of a list of apart regions
(`entsA`, checked once by `layOkA`), irreducible (`dmA_eq` unfolds it).
-/

@[expose] public section

namespace ProverAsm.Witness.Announce

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue
open ProverAsm.Witness.Commit XmssAsm.Witness LeanVM.Protocol.KeccakHash

set_option maxRecDepth 100000

/-! ## The labels -/

/-- Where the labels the fragment reads are. -/
def labelTab : List (Label × Int64) :=
  [(topologyLabel, 0x2000), (poolLabel, 0x3000), (globalPanicCountLabel, 0x3800),
    (TranscriptTier.panicCountLabel, 0x3800), (Keccak.rcLabel, 0x3900),
    (".LCPI325_2", 0x80000), (".LCPI325_3", 0x80010), (".LCPI325_4", 0x80018)]

/-- The labels of `labelTab`, every other at `0x90000`; the GOT slot of the `j`-th of `runtimeSyms` at
`0x91000 + 8 j`, holding `0x90000`. -/
instance (priority := high) labelsA : Kraken.Labels where
  label? l := some <| if l ∈ gotLabels then Int64.ofNat (0x91000 + 8 * gotLabels.idxOf l)
    else (labelTab.lookup l).getD 0x90000

theorem addrA_topology : addrOf topologyLabel = (0x2000 : BitVec 64) := by decide

theorem addrA_pool : addrOf poolLabel = (0x3000 : BitVec 64) := by decide

/-! ## The state -/

/-- The GOT's 13 words, each `0x90000`. -/
def gotA : List UInt8 := (List.replicate 13 (w 0x90000)).flatten

/-- The entry's RSP (`512` bytes of stack below it), the `Program` (RBP), the public input, the placements. -/
abbrev rspA : BitVec 64 := 0x200000
abbrev rbpA : BitVec 64 := 0x10000
abbrev piA : BitVec 64 := 0x11000
abbrev plA : BitVec 64 := 0x12000

/-- The IV, the public input, the placements. -/
def ivD : Digest256 := #v[1, 2, 3, 4]
def piD : Digest256 := #v[5, 6, 7, 8]
def plD : List (Option Nat) := [some 3, none]

/-- The frame's `2888` bytes: the rate at `136`, the public input's address at `472`, the placements' buffer and
length at `1976`, the row counts from `2056`, the memory's log-size at `2104`. -/
def frameA : List UInt8 :=
  z 136 ++ w 1 ++ z 328 ++ w piA.toNat ++ z 1496 ++ w plA.toNat ++ w 2 ++ z 64 ++
    w 4 ++ w 5 ++ w 6 ++ w 7 ++ w 8 ++ w 9 ++ w 20 ++ z 776

/-- The regions. -/
def entsA : List Ent := [
  -- `TOPOLOGY`, `POOL`, the pool and its worker, `WORKER_ID`, as `ProverAsm.Witness.Commit`'s: 0 to 7.
  (0x2000, 8, w 1), (0x2000 + 8#64, 8, w 0), (0x2000 + 16#64, 4, z 4),
  (0x3000, 8, w 0x4000), (0x3000 + 8#64, 4, z 4),
  (0x4000, 640, z 576 ++ w 0x5000 ++ w 1 ++ z 48),
  (0x5000, 24, z 8 ++ [1, 0, 0, 0] ++ z 12),
  (0x6000, 8, w 0),
  -- `GLOBAL_PANIC_COUNT`, the round constants: 8, 9.
  (0x3800, 8, w 0), (0x3900, 192, Keccak.rcBytes),
  -- The scratch's cell, its lines empty: 10 to 14.
  (sc, 8, w 0), (off sc 8, 8, w 0), (off sc 16, 8, w 0x40), (off sc 24, 8, w 0), (off sc 32, 8, z 8),
  -- `committed_size`'s constants: 15 to 17.
  (0x80000, 16, wordBytes 0x600000000 ++ wordBytes 4), (0x80010, 8, wordBytes 63), (0x80018, 8, wordBytes 1),
  -- The runtime's 13 GOT slots: 18.
  (0x91000, 104, gotA),
  -- The IV, the public input, the placements: 19 to 21.
  (rbpA + 184#64, 32, w 1 ++ w 2 ++ w 3 ++ w 4), (piA, 48, w 5 ++ w 6 ++ w 0 ++ w 7 ++ w 8 ++ w 0),
  (plA, 48, w 1 ++ w 3 ++ w 0 ++ w 0 ++ w 0 ++ w 0),
  -- The stack and the frame: 22.
  (rspA - BitVec.ofNat 64 512, 512 + 2888, z 512 ++ frameA)]

theorem layOkA : LayOk (entsA.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem entsA_len : ∀ e ∈ entsA, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. Irreducible: unifying a state's memory with it would unfold `storeAll`; `dmA_eq` opens it. -/
@[irreducible] def dmA : DataMem := storeAll {} entsA

theorem dmA_eq : dmA = storeAll {} entsA := by unfold dmA; rfl

theorem holdA (i : Nat) (h : i < entsA.length) : HoldsAt dmA entsA[i].1 entsA[i].2.2 := by
  rw [dmA_eq]; exact holdsAt_storeAll entsA {} entsA_len layOkA _ (List.getElem_mem h)

theorem holdM (e : Ent) (he : e ∈ entsA) : HoldsAt dmA e.1 e.2.2 := by
  rw [dmA_eq]; exact holdsAt_storeAll entsA {} entsA_len layOkA _ he

theorem wordA (i : Nat) (hi : i < entsA.length) (j n : Nat) (hj : j + n ≤ entsA[i].2.2.length) :
    wordOf dmA (entsA[i].1 + BitVec.ofNat 64 j) n =
      ((List.range n).map fun k ↦ (entsA[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum :=
  wordOf_at (holdA i hi) j n hj

theorem word0A (i : Nat) (hi : i < entsA.length) (n : Nat) (hn : n ≤ entsA[i].2.2.length) :
    wordOf dmA entsA[i].1 n = ((List.range n).map fun k ↦ (entsA[i].2.2.getD k 0).toNat * 256 ^ k).sum :=
  wordOf_base (holdA i hi) n hn

/-- Byte `j` of region `i` on, `n` bytes, as a word. -/
theorem wordAtA (i : Nat) (hi : i < entsA.length) (j : Nat) {a : BitVec 64} {v : Nat}
    (ha : entsA[i].1 + BitVec.ofNat 64 j = a) (hj : j + 8 ≤ entsA[i].2.2.length)
    (hv : ((List.range 8).map fun k ↦ (entsA[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum = v) :
    WordAt dmA a 8 v := by
  rw [← ha]
  exact ⟨mapped_at (holdA i hi) j 8 hj, (wordA i hi j 8 hj).trans hv⟩

/-- The entry state: RSP `rspA`, RBP the `Program`. -/
def sA : MachineData := { regs := { rsp := UInt64.ofBitVec rspA, rbp := UInt64.ofBitVec rbpA }, dmem := dmA }

theorem rsp_sA : rspOf sA = rspA := rfl

/-- The frame word `k` of `sA`, from the frame's bytes. -/
theorem frameWord_sA (k : Nat) (hk : k + 8 ≤ 2888) :
    frameWord sA k = ((List.range 8).map fun i ↦ (frameA.getD (k + i) 0).toNat * 256 ^ i).sum := by
  have hi : 22 < entsA.length := by decide
  have hlen : entsA[22].2.2.length = 512 + 2888 := by revert hi; decide +kernel
  have h := wordA 22 hi (512 + k) 8 (by rw [hlen]; omega)
  have ha : entsA[22].1 + BitVec.ofNat 64 (512 + k) = off rspA k := by
    show rspA - BitVec.ofNat 64 512 + BitVec.ofNat 64 (512 + k) = rspA + BitVec.ofNat 64 k
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [ha] at h
  rw [frameWord, rsp_sA, show sA.dmem = dmA from rfl, h]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi := List.mem_range.mp hi
  show ((z 512 ++ frameA).getD (512 + k + i) 0).toNat * 256 ^ i = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_replicate]; omega),
    List.length_replicate, show 512 + k + i - 512 = k + i by omega]

theorem fw136 : frameWord sA 136 = 1 := by rw [frameWord_sA 136 (by decide)]; decide
theorem fw472 : frameWord sA 472 = 0x11000 := by rw [frameWord_sA 472 (by decide)]; decide
theorem fw1976 : frameWord sA 1976 = 0x12000 := by rw [frameWord_sA 1976 (by decide)]; decide
theorem fw1984 : frameWord sA 1984 = 2 := by rw [frameWord_sA 1984 (by decide)]; decide

/-- What the fragment reads beyond the frame: the IV, the public input, the placements, the round constants. -/
theorem reads_sA : proveAnnounceLoc.reads sA =
    [(rbpA + 184#64, 32), (piA, 48), (plA, 48), (0x3900, 192)] := by
  simp only [AnnounceLoc.reads, proveAnnounceLoc, fw472, fw1976, fw1984]
  rfl

/-! ## The runtime, the pool, the scratch -/

/-- The runtime: it owns nothing, no block is live. -/
def σA : RtState := ⟨fun _ ↦ False, []⟩

theorem gotSlotsA : GotSlots σA dmA := by
  have h := holdM (0x91000, 104, gotA) (by decide +kernel)
  exact gotSlots_at (g := 0x91000) (v := 0x90000) (by decide +kernel) (by decide +kernel)
    (gotWords_of h (by decide) (by decide +kernel)) (by decide) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)

theorem stackOkA : StackOk sA 512 :=
  ⟨by decide, by decide, mapped_of (holdA 22 (by decide)) (512 + 8) (by decide +kernel)⟩

theorem rtPreA : RtPre rt 512 σA sA :=
  ⟨stackOkA, trivial, ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩,
    fun _ _ h ↦ h, gotSlotsA, by unfold GotOffStack scratchRet InRange; decide +kernel⟩

/-- The scratch: its cell at `sc`, its lines empty. -/
theorem tlsScratchA : TlsScratch σA 1 scr.tbs scr.off scr.lines dmA := by
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨?_, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij, fun _ _ h ↦ h⟩
  rw [show scratchCell (scr.tbs 0) scr.off = sc by decide]
  exact ⟨⟨mapped_of (holdA 10 (by decide)) 8 (by decide), (word0A 10 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (holdA 11 (by decide)) 8 (by decide), (word0A 11 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (holdA 12 (by decide)) 8 (by decide), (word0A 12 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨0, ⟨mapped_of (holdA 13 (by decide)) 8 (by decide), (word0A 13 (by decide) 8 (by decide)).trans (by decide)⟩,
      le_refl _⟩,
    ⟨0, ⟨mapped_of (holdA 14 (by decide)) 1 (by decide), (word0A 14 (by decide) 1 (by decide)).trans (by decide)⟩,
      Or.inl rfl⟩, by decide, noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mapped_cell fun k hk ↦ by
      interval_cases k
      · exact mapped_of (holdA 10 (by decide)) 8 (by decide)
      · exact mapped_of (holdA 11 (by decide)) 8 (by decide)
      · exact mapped_of (holdA 12 (by decide)) 8 (by decide)
      · exact mapped_of (holdA 13 (by decide)) 8 (by decide)
      · exact mapped_of (holdA 14 (by decide)) 8 (by decide)⟩

/-- The pool's worker's thread is not started: no parker word is the pool's memory. -/
theorem no_parker {q : BitVec 64} (h : ∃ i < 1, WordAt dmA (0x5000 + BitVec.ofNat 64 (workerBytes * i + workerOnce)) 4 0 ∧
    InRange (BitVec.ofNat 64 (wordOf dmA (0x5000 + BitVec.ofNat 64 (workerBytes * i)) 8) +
      BitVec.ofNat 64 threadParker) 4 q) : False := by
  obtain ⟨i, hi, ⟨-, hz⟩, -⟩ := h
  obtain rfl : i = 0 := by omega
  have := (wordA 6 (by decide) 8 4 (by decide)).symm.trans hz
  exact absurd this (by decide)

/-- The pool: one started thread, at `0x4000`, its worker at `0x5000`; `WORKER_ID` at `0x6000`. -/
theorem poolReadyA : PoolReady σA 1 0x4000 0x5000 0x6000 scr dmA := by
  refine ⟨⟨1, 0, ?_, ?_, ?_, rfl, le_refl _⟩, ?_, ⟨0, mapped_of (holdA 7 (by decide)) 8 (by decide),
    (word0A 7 (by decide) 8 (by decide)).trans (by decide)⟩, tlsScratchA⟩
  · rw [addrA_topology]
    exact ⟨mapped_of (holdA 0 (by decide)) 8 (by decide), (word0A 0 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addrA_topology]
    exact ⟨mapped_of (holdA 1 (by decide)) 8 (by decide), (word0A 1 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addrA_topology]
    exact ⟨mapped_of (holdA 2 (by decide)) 4 (by decide), (word0A 2 (by decide) 4 (by decide)).trans (by decide)⟩
  · unfold PoolAt
    rw [addrA_pool]
    have hp := mapped_of (holdA 5 (by decide)) 640 (by decide)
    have hw := mapped_of (holdA 6 (by decide)) 24 (by decide)
    refine ⟨⟨mapped_of (holdA 3 (by decide)) 8 (by decide), (word0A 3 (by decide) 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_of (holdA 4 (by decide)) 4 (by decide), (word0A 4 (by decide) 4 (by decide)).trans (by decide)⟩,
      hp, noWrap_of (by decide),
      ⟨mapped_at (holdA 5 (by decide)) 536 5 (by decide), (wordA 5 (by decide) 536 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdA 5 (by decide)) 544 5 (by decide), (wordA 5 (by decide) 544 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdA 5 (by decide)) 552 8 (by decide), (wordA 5 (by decide) 552 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdA 5 (by decide)) 576 8 (by decide), (wordA 5 (by decide) 576 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdA 5 (by decide)) 584 8 (by decide), (wordA 5 (by decide) 584 8 (by decide)).trans (by decide)⟩,
      hw, noWrap_of (by decide), ?_, ?_⟩
    · rintro q (hq | hq | h)
      · exact mapped_inRange hp hq
      · exact mapped_inRange hw hq
      · exact (no_parker h).elim
    · rw [NoPanic, show addrOf globalPanicCountLabel = (0x3800 : BitVec 64) by decide]
      exact ⟨mapped_of (holdA 8 (by decide)) 8 (by decide), (word0A 8 (by decide) 8 (by decide)).trans (by decide)⟩

/-- A byte of the pool's memory is the pool's or its worker's. -/
theorem poolMem_in {q : BitVec 64} (h : PoolMem 0x4000 0x5000 1 dmA q) :
    InRange 0x4000 640 q ∨ InRange 0x5000 24 q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact (no_parker h).elim

/-- Regions apart from the pool and its worker are none of the runtime's or the pool's. -/
theorem rodataSafeA (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x4000 ∨ 0x4000 + 640 ≤ r.1.toNat) ∧
      (r.1.toNat + r.2 ≤ 0x5000 ∨ 0x5000 + 24 ≤ r.1.toNat)) : RodataSafe σA 0x4000 0x5000 1 dmA rs := by
  intro r hr i hi
  obtain ⟨hno, hp, hw⟩ := h r hr
  refine ⟨fun h ↦ h, fun hq ↦ ?_⟩
  rcases poolMem_in hq with hq | hq
  · simp only [InRange] at hq; bv_omega
  · simp only [InRange] at hq; bv_omega

/-! ## The fragment's arguments -/

theorem tablesAtA : TablesAt sA 512 announceTables := by
  have hd : ∀ t ∈ announceTables, ((Kraken.label! t.1).toBitVec, t.2.length, t.2) ∈ entsA ∧
      Apart (Kraken.label! t.1).toBitVec t.2.length (stackOf sA 512) (512 + 8) ∧
      (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
    unfold Apart stackOf; decide +kernel
  intro t ht
  obtain ⟨hm, hs, hal⟩ := hd t ht
  have hh := holdM _ hm
  have hno := layOkA.1 _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  exact ⟨hh, ⟨mapped_of hh _ (le_refl _), hno, hs⟩, hal⟩

theorem rcAtA : TranscriptTier.RcAt dmA := by
  have hrc : TranscriptTier.rcAddr = (0x3900 : BitVec 64) := by decide
  unfold TranscriptTier.RcAt; rw [hrc]; exact holdA 9 (by decide)

theorem ivAtA : IvAt sA.dmem (proveAnnounceLoc.iv sA) ivD := by
  intro i hi
  show WordAt dmA (off (rbpA + 184#64) (8 * i)) 8 _
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · show WordAt dmA (off (rbpA + 184#64) (8 * 0)) 8 1
    exact wordAtA 19 (by decide) 0 (by decide) (by decide) (by decide)
  · show WordAt dmA (off (rbpA + 184#64) (8 * 1)) 8 2
    exact wordAtA 19 (by decide) 8 rfl (by decide) (by decide)
  · show WordAt dmA (off (rbpA + 184#64) (8 * 2)) 8 3
    exact wordAtA 19 (by decide) 16 rfl (by decide) (by decide)
  · show WordAt dmA (off (rbpA + 184#64) (8 * 3)) 8 4
    exact wordAtA 19 (by decide) 24 rfl (by decide) (by decide)

theorem piAtA : PublicInputAt sA.dmem (proveAnnounceLoc.publicInput sA) piD := by
  show PublicInputAt dmA (BitVec.ofNat 64 (frameWord sA 472)) piD
  rw [fw472]
  exact ⟨wordAtA 20 (by decide) 0 (by decide) (by decide) (by decide),
    wordAtA 20 (by decide) 8 rfl (by decide) (by decide), wordAtA 20 (by decide) 16 rfl (by decide) (by decide),
    wordAtA 20 (by decide) 24 rfl (by decide) (by decide), wordAtA 20 (by decide) 32 rfl (by decide) (by decide),
    wordAtA 20 (by decide) 40 rfl (by decide) (by decide)⟩

theorem plAtA : PlacementsAt sA.dmem (proveAnnounceLoc.placements sA) plD := by
  show PlacementsAt dmA (BitVec.ofNat 64 (frameWord sA 1976)) plD
  rw [fw1976]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [plD] at hi; omega
  · refine ⟨?_, fun v hv ↦ ?_⟩
    · show WordAt dmA (off 0x12000 (24 * 0)) 8 1
      exact wordAtA 21 (by decide) 0 (by decide) (by decide) (by decide)
    · obtain rfl : v = 3 := by simpa [plD] using hv.symm
      exact wordAtA 21 (by decide) 8 rfl (by decide) (by decide)
  · refine ⟨?_, fun v hv ↦ by simp [plD] at hv⟩
    show WordAt dmA (off 0x12000 (24 * 1)) 8 0
    exact wordAtA 21 (by decide) 24 rfl (by decide) (by decide)

/-! ## The frame -/

/-- **The enclosing frame**: `prove_execution`'s `2888` bytes from RSP, the return slot below them, none of the
runtime's, the pool's or the scratch's, `TOPOLOGY` apart from them and from the stack, the GOT slots apart. -/
theorem fragmentFrameA : FragmentFrame σA 0x4000 0x5000 1 scr 512 2888 runtimeSyms sA := by
  have hsafe := rodataSafeA [(rspA - BitVec.ofNat 64 8, 2888 + 8), (0x2000, 20)] (by decide)
  refine ⟨by decide, noWrap_of (by decide), mapped_at (holdA 22 (by decide)) 512 2888 (by decide +kernel), fun j hj ↦
      ⟨fun h ↦ h, (hsafe _ (List.mem_cons_self ..) j hj).2,
        regionsApart_of [(rspA - BitVec.ofNat 64 8, 2888 + 8)] _ (by decide) _
          ⟨_, List.mem_singleton_self _, ?_⟩⟩, ?_, fun j hj ↦ ?_, ?_, ?_⟩
  · simp only [InRange, off, rsp_sA]
    bv_omega
  · rw [addrA_topology]; unfold OffStack NoWrap Apart; decide
  · rw [addrA_topology]
    exact ⟨fun h ↦ h, (hsafe _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) j hj).2⟩
  · rw [addrA_topology]; unfold Apart; decide
  · unfold Apart; decide +kernel

/-- No byte of the pool, `POOL`, `GLOBAL_PANIC_COUNT`, `WORKER_ID` or the scratch is on the stack or in the
frame. -/
theorem poolApartA : PoolApart σA 0x4000 0x5000 1 0x6000 scr 512 2888 sA := by
  intro p hp
  refine ⟨fun h ↦ h, fun hs ↦ ?_⟩
  rw [rsp_sA] at hs
  simp only [InRange] at hs
  rcases hp with hp | hp | hp | hp | ⟨r, hr, hp⟩
  · rcases poolMem_in hp with hp | hp <;> simp only [InRange] at hp <;> bv_omega
  · rw [addrA_pool] at hp; simp only [InRange] at hp; bv_omega
  · rw [show addrOf globalPanicCountLabel = (0x3800 : BitVec 64) by decide] at hp
    simp only [InRange] at hp; bv_omega
  · simp only [InRange] at hp; bv_omega
  · have : r = (scratchCell sc 0, scratchCellBytes) ∨ r = (0x40, 0) := by
      simpa [Scratches.regions, scr, lineBlock] using hr
    rw [show scratchCell sc 0 = sc by decide] at this
    rcases this with rfl | rfl <;> simp only [InRange, scratchCellBytes] at hp <;> bv_omega

/-! ## The precondition -/

/-- **`AnnouncePre` holds** at `sA`, with `512` bytes of stack: the IV `1, 2, 3, 4`, the public input
`5, 6, 7, 8`, the placements `Some(3)`, `None`. -/
theorem announce_pre : AnnouncePre rt 512 σA 1 0x4000 0x5000 0x6000 scr proveAnnounceLoc ivD piD plD sA := by
  have hrc : TranscriptTier.rcAddr = (0x3900 : BitVec 64) := by decide
  refine ⟨rfl, by decide, fragmentFrameA, rtPreA, poolReadyA, poolApartA, tablesAtA, rcAtA, ivAtA, piAtA,
    fw1984, plAtA, ?_, ?_, fun _ _ h ↦ h, rodataSafeA _ ?_⟩
  · rw [reads_sA]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨mapped_of (holdA 19 (by decide)) 32 (by decide), noWrap_of (by decide)⟩
    · exact ⟨mapped_of (holdA 20 (by decide)) 48 (by decide), noWrap_of (by decide)⟩
    · exact ⟨mapped_of (holdA 21 (by decide)) 48 (by decide), noWrap_of (by decide)⟩
    · exact ⟨mapped_of (holdA 9 (by decide)) 192 (by decide), noWrap_of (by decide)⟩
  · rw [reads_sA, rsp_sA]
    unfold TranscriptTier.Disjoint NoWrap Apart
    decide +kernel
  · rw [hrc]; decide +kernel

#guard_axioms announce_pre

end ProverAsm.Witness.Announce

end
