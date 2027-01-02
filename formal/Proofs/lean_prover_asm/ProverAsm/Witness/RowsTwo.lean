module

public import ProverAsm.Witness.TransformTwo
public import ProverX64V3Clmul.Ntt.RowsDisp.Br1
public import ProverX64V3Clmul.Ntt.RowsDisp.Br2
public import ProverX64V3Clmul.Ntt.RowsDisp.Run
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# A state at the dispatches of `rows`, with two threads

The memory is `TwoState.lean`'s, `dT G C esR`. `esR` has the words of the two jobs that `rows` publishes, and those of
its frame, whose base is `0x200FFDA8`. One state serves the three sites.

- `brT`: `built_rows`' job. The code has `2 ^ 8` rows of one lane, and the deep pass starts at layer `7`. There are two
  parts: both rows of sub-block `0`, and row `1` of sub-block `1`.
- `rbT`: `Rebuild::run`'s job, over the same table. The code has `2 ^ 8` rows of eight lanes, the start layer is `2` and
  the deep pass starts at layer `4`. The queries are in the sub-blocks `1`, `3` and `8`, which are of the cosets `0` and
  `2`. The job has two batches.

`br_words` and `rb_words` are the words of the jobs, `br_shape` and `rb_shape` their shapes. `RowsTwoPre.lean` has the
premises of the dispatches.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w zs usizeAt_of)
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.BuiltRows (Arm BrArgs Part)
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs)
open ProverX64V3Clmul.Ntt.RowsDisp (Call)

@[expose] public section

/-! ## The jobs -/

/-- The part of the output for a sub-block. -/
def partT : Nat → Part
  | 0 => ⟨0x20002000#64, 2, 0x20001E00#64, 1, 0, 0x20001E10#64, [0, 1], 0⟩
  | _ => ⟨0x20002010#64, 1, 0x20001E08#64, 1, 3, 0x20001E20#64, [1], 1⟩

/-- **`built_rows`' job**, for the copy `v` of the closure, with its environment at `e`. -/
def brT (v : Arm) (e : BitVec 64) : BrArgs where
  v := v
  dim := 8
  deep := 7
  lanes := 1
  env := e
  e := 0x20001000#64
  view := 0x20001100#64
  clp := 0x20001200#64
  cl := 0x20001300#64
  aLog := 0x20001400#64
  aLanes := 0x20001500#64
  b := 0x20001600#64
  s := 0x20001700#64
  vec := 0x20001800#64
  aSub := 0x20001900#64
  aDim := 0x20001A00#64
  aDeep := 0x20001B00#64
  aNum := 0x20001C00#64
  parts := 0x20001D00#64
  cnt := 2
  part := partT
  ntt := 0x20010000#64
  ev := 0x20011000#64
  tb := 0x20020000#64
  src := 0x20001F00#64
  srcLen := 4
  ys := fun _ => zs 2

/-- **`Rebuild::run`'s job**, with its environment in the frame. -/
def rbT : RbArgs where
  p := ⟨8, 8, 2, 4, 14⟩
  msg := Array.replicate 64 0
  nLanes := 1
  msgPtr := 0x20003A00#64
  subs := [1, 3, 8]
  cnt := 2
  start := fun i => match i with | 0 => 0 | 1 => 2 | _ => 3
  coset := fun i => match i with | 0 => 0 | _ => 2
  live := fun i => match i with | 0 => [1, 3] | _ => [0]
  lp := fun i => match i with | 0 => 0x20003800#64 | _ => 0x20003810#64
  env := 0x200FFE40#64
  aRows := 0x20003000#64
  aN := 0x20003100#64
  self := 0x20003200#64
  aDeep := 0x20003300#64
  aStart := 0x20003400#64
  aOut := 0x20003500#64
  aSub := 0x20003600#64
  out := 0x20004000#64
  recs := 0x20003700#64
  ntt := 0x20010000#64
  ev := 0x20011000#64
  tb := 0x20020000#64

/-! ## The memory -/

/-- The 8-byte words: `brT`'s, `rbT`'s, the table's record, and the frame's. -/
def wsR : List (BitVec 64 × Nat) := [
  (off 0x20001000#64 0, 0x20001200), (off 0x20001000#64 8, 0x20001100), (off 0x20001100#64 0, 0x20001D00),
  (off 0x20001100#64 8, 1), (off 0x20001100#64 16, 2), (0x20001200#64, 0x20001300), (off 0x20001300#64 0, 0x20001400),
  (off 0x20001300#64 8, 0x20001500), (off 0x20001300#64 16, 0x20001600), (0x20001500#64, 1),
  (off 0x20001600#64 0, 0x20001700), (off 0x20001600#64 8, 0x20010000), (off 0x20001600#64 16, 0x20001A00),
  (off 0x20001600#64 24, 0x20001C00), (off 0x20001600#64 32, 0x20001B00), (off 0x20001700#64 0, 0x20001800),
  (off 0x20001700#64 8, 0x20001900), (off 0x20001800#64 8, 0x20001F00), (off 0x20001800#64 16, 4), (0x20001900#64, 2),
  (0x20001A00#64, 8), (0x20001B00#64, 7), (0x20001C00#64, 1), (off 0x20001D00#64 0, 0x20002000),
  (off 0x20001D00#64 8, 2), (off 0x20001D00#64 16, 0x20001E00), (off 0x20001D00#64 24, 1),
  (off 0x20001D00#64 32, 0x20001E10), (off 0x20001D00#64 40, 2), (off 0x20001D30#64 0, 0x20002010),
  (off 0x20001D30#64 8, 1), (off 0x20001D30#64 16, 0x20001E08), (off 0x20001D30#64 24, 1),
  (off 0x20001D30#64 32, 0x20001E20), (off 0x20001D30#64 40, 1), (0x20001E00#64, 0), (0x20001E08#64, 3),
  (off 0x20001E10#64 0, 0), (off 0x20001E10#64 8, 1), (off 0x20001E20#64 0, 1), (off 0x200FFE40#64 0, 0x20003000),
  (off 0x200FFE40#64 8, 0x20003100), (off 0x200FFE40#64 16, 0x20003200), (off 0x200FFE40#64 24, 0x20010000),
  (off 0x200FFE40#64 32, 0x20003300), (off 0x200FFE40#64 40, 0x20003400), (off 0x200FFE40#64 48, 0x20003500),
  (off 0x200FFE40#64 56, 0x20003600), (0x20003000#64, 4), (0x20003100#64, 8), (off 0x20003200#64 8, 0x20003700),
  (off 0x20003200#64 16, 2), (off 0x20003200#64 24, 0x20003A00), (off 0x20003200#64 32, 0x40),
  (off 0x20003200#64 40, 0x1), (off 0x20003200#64 48, 0x4), (off 0x20003200#64 56, 0x40), (off 0x20003200#64 64, 0x8),
  (0x20003300#64, 4), (0x20003400#64, 2), (0x20003500#64, 0x20004000), (0x20003600#64, 128), (off 0x20003700#64 0, 0),
  (off 0x20003700#64 8, 2), (off 0x20003700#64 16, 0), (off 0x20003700#64 32, 0x20003800), (off 0x20003700#64 40, 2),
  (off 0x20003730#64 0, 2), (off 0x20003730#64 8, 3), (off 0x20003730#64 16, 2), (off 0x20003730#64 32, 0x20003810),
  (off 0x20003730#64 40, 1), (off 0x20003800#64 0, 1), (off 0x20003800#64 8, 3), (off 0x20003810#64 0, 0),
  (off 0x20010000#64 0, 0x24), (off 0x20010000#64 8, 0x20011000), (off 0x20010000#64 16, 0x24),
  (off 0x20010000#64 24, 0x8), (off 0x20010000#64 32, 0x20020000), (off 0x20010000#64 40, 0x8),
  (off 0x200FFDA8#64 16, 4), (off 0x200FFDA8#64 24, 4), (off 0x200FFDA8#64 56, 4), (off 0x200FFDA8#64 96, 0x20001000),
  (off 0x200FFDA8#64 224, 0x20001000), (off 0x200FFDA8#64 616, 7)]

/-- The rest: the log of a sub-block's rows, the sources, the message, the table, and the frame's word with the address
`it` of `IN_TASK`. -/
def osR (it : BitVec 64) : List Ent := [
  (0x20001400#64, 1, [1]), (0x20001F00#64, 16, (zs 2).flatMap K.toBytes),
  (0x20001F10#64, 16, (zs 2).flatMap K.toBytes),
  (0x20003A00#64, 512, (zs 64).flatMap K.toBytes), (0x20011000#64, 288, (nttEvals 8).flatMap K.toBytes),
  (0x20020000#64, 49152, (nttTables 8).flatMap K.toBytes), (off 0x200FFDA8#64 64, 8, w it.toNat)]

/-- **The data.** -/
def esR (it : BitVec 64) : List Ent := wsR.map (fun p ↦ (p.1, 8, w p.2)) ++ osR it

/-- Its places. -/
def layR : List (BitVec 64 × Nat) :=
  wsR.map (fun p ↦ (p.1, 8)) ++ [(0x20001400#64, 1), (0x20001F00#64, 16), (0x20001F10#64, 16), (0x20003A00#64, 512),
    (0x20011000#64, 288), (0x20020000#64, 49152), (off 0x200FFDA8#64 64, 8)]

section
variable [Host] [End]

/-- The memory at the dispatches. -/
abbrev dR (G C : Label → Nat) : DataMem := dT G C (esR itT)

/-- **The base**: `rows` entered with RSP `0x20100008`, with a stack of `S` bytes, and two tasks to publish. -/
def cR (G C : Label → Nat) (S : Nat) : Call where
  rt := wrt 64
  S := S
  σ := sT
  T := 2
  pool := pE
  wp := wE
  cell := cellW
  sc := scW C
  n := 2
  m0 := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := { rsp := 0x20100008 }, dmem := dR G C }

/-- **The state at the dispatch.** -/
def mR (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x200FFDB0, rbp := 7, r12 := 2, r13 := 4, r14 := .ofBitVec itT, r15 := 4 }
  dmem := dR G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

end

public section

theorem lay_rows (it : BitVec 64) : (esR it).map (fun e ↦ (e.1, e.2.1)) = layR := by
  unfold esR layR
  rw [List.map_append, List.map_map]
  rfl

theorem data_rows (it : BitVec 64) : Data (esR it) where
  len e he := by
    have he := List.mem_append.mp he
    rcases he with he | he
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
      exact NativeRustc.length_wordBytes _
    · have h : ∀ e ∈ osR it, e.2.2.length = e.2.1 := by
        unfold osR
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          NativeRustc.length_wordBytes, ProverAsm.Contract.Commit.length_flatMap_toBytes,
          ProverAsm.Contract.Commit.length_nttTables, length_evals, List.length_replicate]
        decide
      exact h e he
  lay := by
    rw [lay_rows]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layR, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (lay_rows it ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The words are of 64 bits. -/
theorem ws_lt : ∀ p ∈ wsR, p.2 < 2 ^ 64 := by decide +kernel

section
variable [Host] [End] {G C : Label → Nat}

/-- Word `i` of the list is in memory. -/
theorem wd (i : Nat) (h : i < wsR.length) : UsizeAt (dR G C) (wsR[i]'h).1 (wsR[i]'h).2 :=
  usizeAt_of (dT_holds (data_rows itT) ((wsR[i]'h).1, 8, w (wsR[i]'h).2)
    (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩))) (ws_lt _ (List.getElem_mem h))

/-- Entry `i` past the words is in memory. -/
theorem ent (i : Nat) (h : i < 7) : HoldsAt (dR G C) ((osR itT)[i]'h).1 ((osR itT)[i]'h).2.2 :=
  dT_holds (data_rows itT) _ (List.mem_append_right _ (List.getElem_mem (l := osR itT) h))

/-- **The table.** -/
theorem ntt_rows : NttAt (dR G C) 0x20010000#64 0x20011000#64 0x20020000#64 8 := by
  refine ⟨⟨⟨36, wd 75 (by decide), wd 76 (by decide), ?_, ?_, by decide, by decide, by decide⟩, ?_,
    ent 4 (by decide)⟩, ⟨8, wd 78 (by decide), wd 79 (by decide), wd 80 (by decide), Nat.le_refl _, by decide,
      by decide, by decide⟩, ?_, ent 5 (by decide)⟩
  · rw [length_evals]
    exact wd 77 (by decide)
  · rw [length_evals]
  · unfold NoWrap
    rw [length_evals]
    decide
  · unfold NoWrap
    rw [ProverAsm.Contract.Commit.length_nttTables]
    decide

omit [Host] [End] in
/-- The tables of `run_layers` are in the image. -/
theorem run_mem {t : Label × List UInt8} (h : t ∈ runLayersTables) : t ∈ transformTables := List.mem_append_left _ h

theorem run_tabs (hF : HostFacts G C) : ∀ t ∈ runLayersTables, BytesAt (dR G C) (addrOf t.1) t.2 := fun t ht =>
  ((file_at hF (data_rows itT)).table t (transform_mem (run_mem ht))).1

/-- **The words of `built_rows`' job**, for an environment whose word has the address. -/
theorem br_words (hF : HostFacts G C) (v : Arm) {e : BitVec 64} (he : UsizeAt (dR G C) e 0x20001000) :
    (brT v e).Words (dR G C) where
  env := he
  e0 := wd 0 (by decide)
  e8 := wd 1 (by decide)
  view0 := wd 2 (by decide)
  view8 := wd 3 (by decide)
  view16 := wd 4 (by decide)
  clp := wd 5 (by decide)
  cl0 := wd 6 (by decide)
  cl8 := wd 7 (by decide)
  cl16 := wd 8 (by decide)
  log := ProverAsm.Witness.TranscriptTier.wordAt1 (ent 0 (by decide))
  lanes := wd 9 (by decide)
  b0 := wd 10 (by decide)
  b8 := wd 11 (by decide)
  b16 := wd 12 (by decide)
  b24 := wd 13 (by decide)
  b32 := wd 14 (by decide)
  s0 := wd 15 (by decide)
  s8 := wd 16 (by decide)
  vec8 := wd 17 (by decide)
  vec16 := wd 18 (by decide)
  sub := wd 19 (by decide)
  dim := wd 20 (by decide)
  deep := wd 21 (by decide)
  num := wd 22 (by decide)
  table := ntt_rows
  tabs := run_tabs hF
  part i hi := by
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact {
        dst := wd 23 (by decide)
        dstLen := wd 24 (by decide)
        run := wd 25 (by decide)
        runLen := wd 26 (by decide)
        lp := wd 27 (by decide)
        liveLen := wd 28 (by decide)
        pos := wd 35 (by decide)
        live := fun j hj => by
          have hj : j < 2 := hj
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · exact wd 37 (by decide)
          · exact wd 38 (by decide)
        src := by
          have h : KsAt (dR G C) 0x20001F00#64 (zs 2) := ⟨by unfold NoWrap; decide, ent 1 (by decide)⟩
          cases v <;> exact h }
    · exact {
        dst := wd 29 (by decide)
        dstLen := wd 30 (by decide)
        run := wd 31 (by decide)
        runLen := wd 32 (by decide)
        lp := wd 33 (by decide)
        liveLen := wd 34 (by decide)
        pos := wd 36 (by decide)
        live := fun j hj => by
          have hj : j < 1 := hj
          obtain rfl : j = 0 := by omega
          exact wd 39 (by decide)
        src := by
          have h : KsAt (dR G C) 0x20001F10#64 (zs 2) := ⟨by unfold NoWrap; decide, ent 2 (by decide)⟩
          cases v <;> exact h }

omit [Host] [End] in
/-- **Its shape.** -/
theorem br_shape (v : Arm) (e : BitVec 64) : (brT v e).Shape where
  deep := show 7 ≤ 8 by decide
  dim := show 8 ≤ 63 by decide
  dimPos := show 0 < 8 by decide
  pos := show 0 < 1 by decide
  fits := show 1 * 2 ^ 8 ≤ 2 ^ 61 by decide
  srcLen := show 4 ≤ 2 ^ 61 by decide
  cnt := show 2 < 2 ^ 58 by decide
  task i hi := by
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact {
        blk := show 0 / 2 ^ 1 = 0 by decide
        blkLt := show 0 < 2 ^ 7 by decide
        runLen := show 1 ≠ 0 by decide
        some := show 0 < 2 by decide
        sorted := show [0, 1].Pairwise (· ≤ ·) by decide
        row := show ∀ r ∈ [0, 1], r < 2 ^ 1 by decide
        dst := show 2 = 2 * 1 by decide
        src := by cases v <;> exact (show 0 + 2 ≤ 4 by decide)
        ys := List.length_replicate
        lpNe := show (0x20001E10#64 : BitVec 64) ≠ 0 by decide
        srcNe := by cases v <;> exact (show (0x20001F00#64 : BitVec 64) ≠ 0 by decide) }
    · exact {
        blk := show 3 / 2 ^ 1 = 1 by decide
        blkLt := show 1 < 2 ^ 7 by decide
        runLen := show 1 ≠ 0 by decide
        some := show 0 < 1 by decide
        sorted := show [1].Pairwise (· ≤ ·) by decide
        row := show ∀ r ∈ [1], r < 2 ^ 1 by decide
        dst := show 1 = 1 * 1 by decide
        src := by cases v <;> exact (show 2 + 2 ≤ 4 by decide)
        ys := List.length_replicate
        lpNe := show (0x20001E20#64 : BitVec 64) ≠ 0 by decide
        srcNe := by cases v <;> exact (show (0x20001F10#64 : BitVec 64) ≠ 0 by decide) }

/-- A word in the form of `Stage::fill`'s contract. -/
theorem kwd {a v : BitVec 64} (h : UsizeAt (dR G C) a v.toNat) : KeccakF.WordAt (dR G C) a v :=
  ProverX64V3Clmul.Hints.kword_of_wordAt (by
    have h1 := ProverAsm.Witness.TranscriptTier.wordAt8 h.2
    rwa [show v.toNat.toUInt64.toNat = v.toNat from Nat.mod_eq_of_lt h.1] at h1)

/-- **The words of `Rebuild::run`'s job.** -/
theorem rb_words (hF : HostFacts G C) : rbT.Words (dR G C) where
  e0 := wd 40 (by decide)
  e8 := wd 41 (by decide)
  e16 := wd 42 (by decide)
  e24 := wd 43 (by decide)
  e32 := wd 44 (by decide)
  e40 := wd 45 (by decide)
  e48 := wd 46 (by decide)
  e56 := wd 47 (by decide)
  rows := wd 48 (by decide)
  n := wd 49 (by decide)
  recs := wd 50 (by decide)
  cnt := wd 51 (by decide)
  stage := ⟨kwd (v := 0x20003A00#64) (wd 52 (by decide)), kwd (v := 64#64) (wd 53 (by decide)),
    kwd (v := 1#64) (wd 54 (by decide)), kwd (v := 4#64) (wd 55 (by decide)),
    kwd (v := 64#64) (wd 56 (by decide)), kwd (v := 8#64) (wd 57 (by decide)),
    show 64 < 2 ^ 64 by decide, show 1 < 2 ^ 64 by decide, show 4 < 2 ^ 64 by decide, show 64 < 2 ^ 64 by decide,
    show 8 < 2 ^ 64 by decide⟩
  deep := wd 58 (by decide)
  start := wd 59 (by decide)
  out := wd 60 (by decide)
  sub := wd 61 (by decide)
  msg := by
    have h : KsAt (dR G C) 0x20003A00#64 (zs 64) :=
      ⟨by unfold NoWrap; rw [List.length_replicate]; decide, ent 3 (by decide)⟩
    show KsAt (dR G C) 0x20003A00#64 (Array.replicate 64 (0 : K)).toList
    rwa [Array.toList_replicate]
  table := ntt_rows
  tabs := run_tabs hF
  coset i hi := by
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact {
        lo := wd 62 (by decide)
        hi := wd 63 (by decide)
        coset := wd 64 (by decide)
        lp := wd 65 (by decide)
        len := wd 66 (by decide)
        live := fun j hj => by
          have hj : j < 2 := hj
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · exact wd 72 (by decide)
          · exact wd 73 (by decide) }
    · exact {
        lo := wd 67 (by decide)
        hi := wd 68 (by decide)
        coset := wd 69 (by decide)
        lp := wd 70 (by decide)
        len := wd 71 (by decide)
        live := fun j hj => by
          have hj : j < 1 := hj
          obtain rfl : j = 0 := by omega
          exact wd 74 (by decide) }

omit [Host] [End] in
/-- **Its shape.** -/
theorem rb_shape : rbT.Shape where
  start := show 2 ≤ 4 by decide
  deep := show 4 ≤ 8 by decide
  dim := show 8 ≤ 63 by decide
  sub8 := show 3 ≤ 4 by decide
  n8 := show 8 % 8 = 0 by decide
  pos := show 0 < 8 by decide
  fits := show 8 * 2 ^ 8 ≤ 2 ^ 61 by decide
  data := show 0 < 1 by decide
  lanes := show 1 ≤ 8 by decide
  size := Array.size_replicate
  cntPos := show 0 < 2 by decide
  first := rfl
  last := rfl
  coset i hi := by
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact {
        next := rfl
        some := show 0 < 2 by decide
        sorted := show [1, 3].Pairwise (· ≤ ·) by decide
        row := show ∀ r ∈ [1, 3], r < 2 ^ 2 by decide
        lt := show 0 < 2 ^ 2 by decide
        sub := fun j hj => by
          have hj : j < 2 := hj
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rfl
          · rfl
        lpNe := show (0x20003800#64 : BitVec 64) ≠ 0 by decide }
    · exact {
        next := rfl
        some := show 0 < 1 by decide
        sorted := show [0].Pairwise (· ≤ ·) by decide
        row := show ∀ r ∈ [0], r < 2 ^ 2 by decide
        lt := show 2 < 2 ^ 2 by decide
        sub := fun j hj => by
          have hj : j < 1 := hj
          obtain rfl : j = 0 := by omega
          rfl
        lpNe := show (0x20003810#64 : BitVec 64) ≠ 0 by decide }

end

end

#guard_axioms br_words
#guard_axioms rb_words

end ProverAsm.Witness.TwoState
