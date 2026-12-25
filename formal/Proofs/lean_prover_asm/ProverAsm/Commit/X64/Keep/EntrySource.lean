module

public import ProverAsm.Contract.Commit.CommitEntry
public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.Fragment

/-!
# Where `commit_keeping`'s two entry facts come from

`CommitEntry` holds what `commit_keeping`'s proof needs of `cpu::prove_execution`'s state at directive `3267` beyond
`CommitPre`. This file proves both fields from facts that the caller has.

**The message is not at address `0`** (`msgNz`). The message is the stacked witness, whose `Vec` is at `1824(%rsp)`:
its capacity, its buffer at `1832(%rsp)`, its length. The code sets the buffer to `malloc`'s result, which it tests, or
to the dangling `8` for no byte (lines 100775 to 100783 and 100820 to 100822 of the pinned assembly), and copies it to
`1832(%rsp)` (lines 102921, 102922). So the field holds of an empty message too, and needs no weaker form; and
`CommitPre` rules an empty message out (`msg_pos`: one lane at least).
- `msgNz_of_live`: from a live block at the message's address;
- `msgNz_of_build`: from the build fragment's post (directive `2656`), which makes the buffer a live block, and the word
  at `1832(%rsp)` kept from there on. The value alone is enough: the block need not stay live for this field.

**The jump table is in place** (`table`). `.LJTI627_0` is a relocated table (`.data.rel.ro`), four words of 32 bits,
each an arm's address less the table's.
- `gatheredJt_data`: its bytes, from those four words (the shape the loaded image's relocated tables have);
- `TableSource`: what the caller has of a table's region, `tableInPlace`: `TableInPlace` from it and `CommitPre`.

`commitEntry_of_sources` puts them together.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m : MachineData} {jt : Label × List UInt8}

/-! ## The message -/

/-- **The message is not empty**: one lane at least, of `2^(log_n - 6)` words. -/
theorem msg_pos {loc : CommitLoc} (h : CommitPre rt S σ T pool wp cell sc loc msg m) : 0 < msg.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨n, hn, h1, -⟩, -⟩ := id h
  rw [hn]
  exact Nat.mul_pos h1 (Nat.two_pow_pos _)

/-- **A message at a live block is not at address `0`.** -/
theorem msgNz_of_live {loc : CommitLoc} (h : CommitPre rt S σ T pool wp cell sc loc msg m) {n : Nat}
    (hb : (loc.msg m, n) ∈ σ.live) : loc.msg m ≠ 0 :=
  (h.2.2.2.1.2.2.1.2.2 _ hb).2.2.1

/-- **The message is not at address `0`, from the build fragment** (directives `118` to `2656` of
`cpu::prove_execution`), from `m1` to `m2`: it makes the stacked witness's buffer a live block, and the word that holds
its address, at `1832(%rsp)`, is at `m` as at `m2`. -/
theorem msgNz_of_build {S1 : Nat} {σ1 : RtState} {pool1 wp1 cell1 tb : BitVec 64} {sc1 : Scratches}
    {a : ProverAsm.Contract.Layout.BuildArgs} {m1 m2 : MachineData}
    (hB : ProverAsm.Contract.Layout.BuildPost rt S1 σ1 T pool1 wp1 cell1 tb sc1 ProverAsm.Contract.Layout.proveBuildLoc
      a m1 m2) (hw : frameWord m 1832 = frameWord m2 1832) : proveCommitLoc.msg m ≠ 0 := by
  obtain ⟨σ', _, -, hrsp, -, -, -, ⟨_, hrt⟩, -, -, -, -, hblk, -⟩ := hB
  have hb := (hblk _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self)))).2
  have h0 := (hrt.1.2.1.2.2 _ hb).2.2.1
  have e : off (ProverAsm.Contract.Layout.proveBuildLoc.witness m1) 8 = off (rspOf m2) 1832 := by
    show rspOf m1 + BitVec.ofNat 64 1824 + BitVec.ofNat 64 8 = rspOf m2 + BitVec.ofNat 64 1832
    rw [hrsp, BitVec.add_assoc]
    rfl
  show BitVec.ofNat 64 (frameWord m 1832) ≠ 0
  rw [hw]
  show BitVec.ofNat 64 (wordOf m2.dmem (off (rspOf m2) 1832) 8) ≠ 0
  rw [← e]
  exact h0

/-! ## The jump table -/

/-- The gathered passes' jump table is `16` bytes. -/
theorem gatheredJt_length : gatheredJt.2.length = 16 := by
  simp [gatheredJt, gatheredArms]

/-- **The jump table's bytes from its four words**, each an arm's address less the table's, of 32 bits: the shape in
which the loaded image gives a relocated table (`.long arm - table`). -/
theorem gatheredJt_data {d : DataMem} (h : ∀ i < 4, ProverAsm.Runtime.WordAt d
      ((Kraken.label! ".LJTI627_0").toBitVec + BitVec.ofNat 64 (4 * i)) 4 (gatheredJtOff i).toNat) :
    TableDataAt d gatheredJt := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [gatheredJt_length] at hn
    have hb := (h (n / 4) (by omega)).byte (Nat.mod_lt n (by decide : 0 < 4))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hb
    refine hb.trans ?_
    simp only [gatheredJt, List.getElem_map, List.getElem_range, Option.some.injEq]
    apply UInt8.toNat.inj
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  · show _ % tableAlign ".LJTI627_0" = 0
    rw [show tableAlign ".LJTI627_0" = 1 by decide]
    exact Nat.mod_one _

/-- The bytes a dispatch reads besides the pool's memory: `TOPOLOGY`, `POOL`, `WORKER_ID` at `cell` and
`GLOBAL_PANIC_COUNT` (`DispatchReads`). -/
def staticRegions (cell : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), (cell, 8), (addrOf globalPanicCountLabel, 8)]

/-- `CommitPre`'s regions of the image and of thread-local storage, besides the tables: the vtables, the round
constants, the claims' `call_mut` slot, `IN_TASK`'s byte and the `tls_index`es. -/
def imageRw (sc : Scratches) : List (BitVec 64 × Nat) :=
  vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

/-- **What `commit_keeping`'s caller has of the table `jt`** at the fragment's start `m`, a table of the program's
image: its bytes (`data`), in an address range that does not wrap; off the live heap blocks and the GOT slots; off
`prove_execution`'s frame and the `S` bytes below it; data no call writes (`rodata`: mapped, none of the runtime's or
the pool's); in no worker's scratch; and apart from the statics a dispatch reads and from the image's other regions
(`image`). -/
structure TableSource (jt : Label × List UInt8) (cell : BitVec 64) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) (m : MachineData) : Prop where
  data : TableDataAt m.dmem jt
  noWrap : NoWrap (Kraken.label! jt.1).toBitVec jt.2.length
  offLive : ∀ b ∈ σ.live, ∀ i < jt.2.length, ¬ InRange b.1 b.2 ((Kraken.label! jt.1).toBitVec + BitVec.ofNat 64 i)
  got : GotApart (Kraken.label! jt.1).toBitVec jt.2.length
  stack : Apart (Kraken.label! jt.1).toBitVec jt.2.length (rspOf m - BitVec.ofNat 64 S) (S + 2888)
  rodata : RodataSafe σ pool wp T m.dmem (tableRegions [jt])
  scratch : ScratchPre T sc (tableRegions [jt])
  statics : RegionsApart (staticRegions cell) (tableRegions [jt])
  image : ∀ r ∈ imageRw sc, Apart (Kraken.label! jt.1).toBitVec jt.2.length r.1 r.2

/-- A region of the frame, within its `2888` bytes, is apart from a table off the stack. -/
theorem TableSource.slot (h : TableSource jt cell S σ T pool wp sc m) (hst : StackOk m S)
    (hnw : NoWrap (rspOf m) 2888) {o k : Nat} (hk : o + k ≤ 2888) (h0 : 0 < k) :
    Apart (Kraken.label! jt.1).toBitVec jt.2.length (frameAt m o) k := by
  have hs := h.stack
  have h1 := Fragment.sub_toNat hst.1
  have h2 := hst.1
  unfold NoWrap at hnw
  have h3 : (frameAt m o).toNat = (rspOf m).toNat + o := by
    unfold frameAt off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Apart at hs ⊢
  omega

/-- **The table `jt` is in place at `commit_keeping`'s start** (`TableInPlace`), from what its caller has of it and
`CommitPre`, the message in a live block of `n` bytes: the frame's slots and the result's fields are in the frame, the
message in its block, and `CommitPre` has the other regions right among themselves. -/
theorem tableInPlace (h : CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m) (hj0 : 0 < jt.2.length)
    (hj : TableSource jt cell S σ T pool wp sc m) {n : Nat} (hb : (proveCommitLoc.msg m, n) ∈ σ.live)
    (hn : 8 * msg.length ≤ n) : TableInPlace proveCommitLoc jt cell S σ T pool wp sc msg m := by
  have hst : StackOk m S := h.2.2.2.1.1
  have hnw : NoWrap (rspOf m) 2888 := h.2.2.1.2.1
  have hla := (h.2.2.2.1.2.2.1.2.2 _ hb).2.1
  have hmp := msg_pos h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := id h
  have hoff : OffStack m S (Kraken.label! jt.1).toBitVec jt.2.length := by
    refine ⟨hj.noWrap, ?_⟩
    have := hj.stack
    unfold Apart at this ⊢
    omega
  have hmsg : Apart (Kraken.label! jt.1).toBitVec jt.2.length (proveCommitLoc.msg m) (8 * msg.length) := by
    refine Fragment.apart_of_disjoint hj0 (by omega) hj.noWrap
      (by unfold NoWrap at hla ⊢; dsimp only at hla; omega) fun p hp hq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hj.noWrap hp
    exact hj.offLive _ hb i hi (Nat.lt_of_lt_of_le hq hn)
  have hone : ∀ {P : BitVec 64 × Nat → Prop}, P ((Kraken.label! jt.1).toBitVec, jt.2.length) →
      ∀ t ∈ tableRegions [jt], P t := fun hP t ht ↦ by
    obtain rfl := List.mem_singleton.mp ht
    exact hP
  refine ⟨?_, ⟨hreg.1, hone ⟨hoff, fun i hi ↦ ((hj.rodata _ (List.mem_singleton_self _)).2 i hi).1, hj.got⟩,
    hone fun r hr ↦ ?_⟩, ?_, hj.scratch, hj.rodata, fun p hp hq ↦ ?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨hj.data, (hj.rodata _ (List.mem_singleton_self _)).1, hoff⟩
  · unfold commitRw at hr
    simp only [List.append_assoc] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hmsg
      simp only [CommitLoc.results, proveCommitLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact hj.slot hst hnw (by dsimp only; decide) (by dsimp only; decide)
    · exact hj.image r (by simpa only [imageRw, List.append_assoc] using hr)
  · rintro p ⟨r, hr, hp⟩ ⟨t, ht, hq⟩
    obtain rfl := List.mem_singleton.mp ht
    simp only [proveCommitLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    have key : ∀ {o k : Nat}, o + k ≤ 2888 → 0 < k → ¬ InRange (frameAt m o) k p := fun hk h0 hp ↦ by
      have hsl := hj.slot hst hnw hk h0
      refine Fragment.not_apart hj.noWrap ?_ hq hp hsl
      unfold NoWrap at hnw ⊢
      unfold frameAt off
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact key (by dsimp only; decide) (by dsimp only; decide) hp
  · rcases hp with hp | hp
    · obtain ⟨t, ht, hq⟩ := hq
      obtain rfl := List.mem_singleton.mp ht
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hj.noWrap hq
      exact ((hj.rodata _ (List.mem_singleton_self _)).2 i hi).2 hp
    · refine hj.statics p ?_ hq
      rcases hp with hp | hp | hp | hp
      · exact ⟨_, List.mem_cons_self, hp⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hp⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hp⟩

/-- **`commit_keeping`'s entry facts** (`CommitEntry`) at `prove_execution`'s site, with the gathered passes' jump
table, from their sources: the message in a live block, and what the caller has of the table. -/
theorem commitEntry_of_sources (h : CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m) {n : Nat}
    (hb : (proveCommitLoc.msg m, n) ∈ σ.live) (hn : 8 * msg.length ≤ n)
    (hj : TableSource gatheredJt cell S σ T pool wp sc m) :
    CommitEntry proveCommitLoc gatheredJt cell S σ T pool wp sc msg m :=
  ⟨msgNz_of_live h hb, tableInPlace h (by rw [gatheredJt_length]; decide) hj hb hn⟩

end

end

#guard_axioms msgNz_of_build
#guard_axioms gatheredJt_data
#guard_axioms commitEntry_of_sources

end ProverAsm.Commit.X64.Keep
