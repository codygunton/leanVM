module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps30Model
public import ProverX64V3Clmul.Execute.SegWalk.ShortNames

/-!
# The segment worker (x86-64): the walk's objects at `walk::<Segment>`'s call (node 30)

At the call, the frame holds segment `cc`'s start (`Call.x0`) as `walk::<Segment>` reads it: the
run at frame 496, the segment at 224, the Keccak steps at 96, the stop at 888 (`atW`'s words).

- `FW`: the frame's words at the call; `FW.word`, `FW.part`: a word, or part of one;
- `runAt_of`, `segAt_of`, `freshAt_of`, `stopAt_of`, `caps_of`: the objects;
- `names_of`: the run's streams' names, on the shared reads;
- `objsAt_of`: `ObjsAt`, the objects owning the streams', the counts' and the seeds' blocks.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable Over)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock emptyGroupLabel)

public section

variable {T : Type}

/-- Byte `o` of the frame. -/
abbrev Call.fw (c : Call T) (o : Nat) : BitVec 64 := c.fr.base + BitVec.ofNat 64 o

/-- **The frame's words at `walk::<Segment>`'s call** in `d`, valued in `E`: `atW`'s words in the
frame past the return address. -/
@[expose] def FW [Kraken.Labels] (c : Call T) (E : Env) (d : DataMem) : Prop :=
  ∀ w ∈ atW.words, w.r = 0 → 8 ≤ w.off → ∀ i < w.n,
    d.get? (c.fw (w.off + i)) = some (Sym.byteOf (w.v.eval E) i)

theorem fb_add (c : Call T) (o i : Nat) : c.fw o + BitVec.ofNat 64 i = c.fw (o + i) :=
  addr_add _ _ _

theorem mem_ls {w : Write} (h : w ∈ lanesStopWords) : w ∈ atW.words := List.mem_append_right _ h
theorem mem_runW {w : Write} (h : w ∈ runWords) : w ∈ atW.words :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem mem_segW {w : Write} (h : w ∈ segInitWords) : w ∈ atW.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

section
variable [Kraken.Labels] {c : Call T} {E : Env} {d : DataMem}

/-- **A frame word**, its value `v`. -/
theorem FW.word (h : FW c E d) {o n : Nat} {s : Sym} (hm : (⟨0, o, n, s⟩ : Write) ∈ atW.words)
    (h8 : 8 ≤ o) {v : Nat} (hv : (s.eval E).toNat = v) (hlt : v < 2 ^ (8 * n)) :
    WordAt d (c.fw o) n v :=
  wordAt_bytes0 (a := c.fr.base) (o := o) hv hlt (h _ hm rfl h8)

/-- **Bytes `j` to `j + m` of a frame word.** -/
theorem FW.part (h : FW c E d) {o n : Nat} {s : Sym} (hm : (⟨0, o, n, s⟩ : Write) ∈ atW.words)
    (h8 : 8 ≤ o) {j m : Nat} (hjm : j + m ≤ n) :
    WordAt d (c.fw (o + j)) m ((s.eval E).toNat / 2 ^ (8 * j) % 2 ^ (8 * m)) :=
  wordAt_bytes (a := c.fr.base) (o := o) hjm (h _ hm rfl h8)

/-- A frame word of a literal. -/
theorem FW.lit (h : FW c E d) {o n x : Nat} (hm : (⟨0, o, n, .lit x⟩ : Write) ∈ atW.words)
    (h8 : 8 ≤ o) (hx : x < 2 ^ (8 * n)) (hn : n ≤ 8) : WordAt d (c.fw o) n x :=
  h.word hm h8 (by
    show (BitVec.ofNat 64 x).toNat = x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right
      (by decide) (by omega)))]) hx

/-- A frame word of a ghost `j`, of value `v`. -/
theorem FW.var (h : FW c E d) {g : Nat → BitVec 64} (hv : ∀ j, E.vars j = g j) {o n j : Nat}
    (hm : (⟨0, o, n, .var j⟩ : Write) ∈ atW.words) (h8 : 8 ≤ o) {v : Nat}
    (hg : g j = BitVec.ofNat 64 v) (hx : v < 2 ^ (8 * n)) (hn : n ≤ 8) : WordAt d (c.fw o) n v :=
  h.word hm h8 (by
    show (E.vars j).toNat = v
    rw [hv, hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right
      (by decide) (by omega)))]) hx

/-- A frame word of a ghost `j`, of value `x`. -/
theorem FW.ptr (h : FW c E d) {g : Nat → BitVec 64} (hv : ∀ j, E.vars j = g j) {o j : Nat}
    (hm : (⟨0, o, 8, .var j⟩ : Write) ∈ atW.words) (h8 : 8 ≤ o) {x : BitVec 64} (hg : g j = x) :
    WordAt d (c.fw o) 8 x.toNat :=
  h.word hm h8 (by show (E.vars j).toNat = _; rw [hv, hg]) x.isLt

/-- The static empty group's address, a frame word. -/
theorem FW.group (h : FW c E d) {o : Nat} (hm : (⟨0, o, 8, .label emptyGroup⟩ : Write) ∈ atW.words)
    (h8 : 8 ≤ o) : WordAt d (c.fw o) 8 (addrOf emptyGroupLabel).toNat :=
  h.word hm h8 rfl (addrOf emptyGroupLabel).isLt

end

/-! ## The run, the segment, the steps, the stop -/

section
variable [Kraken.Labels] {c : Call T} (he : c.Entry) {cc : Nat}
  (hhi : cc < c.hi) {g : Nat → BitVec 64} {E : Env} (hv : ∀ j, E.vars j = g j)
  {d : MachineData} (hF : FW c E d.dmem)
include he hhi hv hF

/-- **The stop**: `Stop::At` the prediction's pc and stream, `b` pops. -/
theorem stopAt_of (hg : Ghosts c g cc) (hR : RunG c g cc) :
    StopAt d.dmem (c.fw 888) (c.p.stop (c.kb cc)) := by
  have hlen : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt hhi he.hi
  have hkb : c.kb cc < 2 ^ 64 := by
    have := wordAt_lt8 (he.bounds (cc + 1) hlen)
    simpa [Call.kb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] using this
  refine ⟨hF.lit (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [fb_add]
    exact hF.var hv (mem_ls (by simp [lanesStopWords])) (by decide) hR.pc' (wordAt_lt4 he.pred.pc)
      (by decide)
  · rw [fb_add]
    exact hF.var hv (mem_ls (by simp [lanesStopWords])) (by decide) hR.stream
      (wordAt_lt4 he.pred.stream) (by decide)
  · rw [fb_add]
    exact hF.var hv (mem_ls (by simp [lanesStopWords])) (by decide) hg.b hkb (by decide)


end

/-! ## Two `u32` as a word -/

theorem pack32_lo {lo hi : Nat} (hl : lo < 2 ^ 32) (hh : hi < 2 ^ 32) :
    (pack32 lo hi).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 4) = lo := by
  have e : (pack32 lo hi).toNat = lo + 2 ^ 32 * hi := by
    unfold pack32; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [e]; show (lo + 4294967296 * hi) / 1 % 4294967296 = lo; omega

theorem pack32_hi {lo hi : Nat} (hl : lo < 2 ^ 32) (hh : hi < 2 ^ 32) :
    (pack32 lo hi).toNat / 2 ^ (8 * 4) % 2 ^ (8 * 4) = hi := by
  have e : (pack32 lo hi).toNat = lo + 2 ^ 32 * hi := by
    unfold pack32; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [e]; show (lo + 4294967296 * hi) / 4294967296 % 4294967296 = hi; omega

/-- A literal's bytes past the first. -/
theorem lit_part [Kraken.Labels] {E : Env} (x j m : Nat) (hx : x < 2 ^ 64) :
    ((Sym.lit x).eval E).toNat / 2 ^ (8 * j) % 2 ^ (8 * m) = x / 2 ^ (8 * j) % 2 ^ (8 * m) := by
  show (BitVec.ofNat 64 x).toNat / _ % _ = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-! ## The objects -/

/-- The segment's tables as the worker builds them: empty `Vec`s, the seeds' table `t` (frame 312,
its control bytes `ctrl`), the overlay and the links hashbrown's empty table. -/
@[expose] def segTabs [Kraken.Labels] (ctrl : BitVec 64) (t : RawTable Nat Cell) : SegTables where
  events := ⟨0#64, 8#64⟩
  fixups := ⟨0#64, 4#64⟩
  pending := ⟨0#64, 4#64⟩
  seedCtrl := ctrl
  seeds := t.toSeg
  overCtrl := addrOf emptyGroupLabel
  over := emptySeg (⟨Cell.unwritten, 0, 0⟩ : Over)
  linkCtrl := addrOf emptyGroupLabel
  links := emptySeg ([] : List Nat)

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T} (he : c.Entry) {cc : Nat}
  (hhi : cc < c.hi) {g : Nat → BitVec 64} {E : Env} (hv : ∀ j, E.vars j = g j)
  {d : MachineData} (hF : FW c E d.dmem)
include he hhi hv hF

omit [GPowTable T] [SharedGPowTable T] hv hF in
theorem cc_len : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt hhi he.hi

/-- **The run** at frame 496: segment `cc`'s start's (`Run::new`), its streams the copy (ghost
134), its counts the zeroed buffer (148). -/
theorem runAt_of {sx xc cb sb : List Region} {t0 : RawTable Nat Cell} (hO : Own1 c g cc cb sb t0 d)
    (hSD : StreamsDone c g cc sx d.dmem) (hCD : CountsDone c g xc d.dmem) (hR : RunG c g cc) :
    RunAt d.dmem (c.fw 496) ⟨BitVec.ofNat 64 c.ns, g 134⟩ c.es ⟨BitVec.ofNat 64 c.pcs, g 148⟩
      c.pcs (c.x0 cc).2.1 := by
  have hlen := cc_len he hhi
  have hl0 : cc < c.bs.length := Nat.lt_trans (Nat.lt_succ_self _) hlen
  have hlow := he.countsLow
  have hns : c.ns < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hO.pred.nlt
  have hsz := x0_streams_size (c := c) cc
  have nsv : (BitVec.ofNat 64 c.ns).toNat = c.ns := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have pcv : (BitVec.ofNat 64 c.pcs).toNat = c.pcs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ ?_⟩
  · rw [fb_add]
    exact hF.var hv (mem_runW (by simp [runWords])) (by decide) hR.pc (wordAt_lt4 he.pred.pc)
      (by decide)
  · rw [fb_add]
    have h : g 170 = BitVec.ofNat 64 (c.x0 cc).2.1.fp := by rw [hR.fp, fp32_eq he hl0]; rfl
    exact hF.var (j := 170) hv (mem_runW (by simp [runWords])) (by decide) h (fp_lt he hl0)
      (by decide)
  · rw [fb_add]
    have h : g 171 = BitVec.ofNat 64 (c.x0 cc).2.1.nextFree := by rw [hR.nf, nf32_eq he hl0]; rfl
    exact hF.var (j := 171) hv (mem_runW (by simp [runWords])) (by decide) h (nf_lt he hl0)
      (by decide)
  · rw [fb_add]
    show WordAt _ _ 8 0
    exact hF.lit (mem_runW (by simp [runWords])) (by decide) (by decide) (by decide)
  · rw [nsv]; exact hF.var hv (mem_runW (by simp [runWords])) (by decide) hO.ns (by omega) (by decide)
  · rw [fb_add]; exact hF.ptr hv (mem_runW (by simp [runWords])) (by decide) rfl
  · rw [fb_add, hsz]
    exact hF.var hv (mem_runW (by simp [runWords])) (by decide) hO.ns (by omega) (by decide)
  · rw [hsz, nsv]
  · -- stream `i`: the copy's
    have hi' : i < c.ns := hsz ▸ hi
    obtain ⟨hs, he'⟩ := x0_stream hi
    rw [he']
    rcases hSD with ⟨h0, -, -⟩ | ⟨-, -, -, hcp⟩
    · omega
    · exact (hcp i hi' hs).1
  · rw [fb_add, pcv]
    exact hF.var hv (mem_runW (by simp [runWords])) (by decide) hR.nc (by omega) (by decide)
  · rw [fb_add, fb_add]; exact hF.ptr hv (mem_runW (by simp [runWords])) (by decide) rfl
  · rw [fb_add, fb_add]
    exact hF.var hv (mem_runW (by simp [runWords])) (by decide) hR.nc (by omega) (by decide)
  · rw [pcv]
  · -- count `i`: `0`, the zeroed buffer's
    show WordAt d.dmem (g 148 + BitVec.ofNat 64 (4 * i)) 4 0
    rcases hCD with ⟨h0, -, -⟩ | ⟨-, -, -, hz⟩
    · omega
    · refine wordAt_of_digits (by decide) fun j hj ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hz (4 * i + j) (by omega)]
      simp

/-- **The run's streams' names** (`SegWalkPre.names`): stream `i` of the copy names what the run's
stream named at the entry (`WorkerPre.names`), its first two words copied (`Copied`). -/
theorem names_of {sx xc cb sb : List Region} {t0 : RawTable Nat Cell}
    (hO : Own1 c g cc cb sb t0 d) (hSD : StreamsDone c g cc sx d.dmem)
    (hCD : CountsDone c g xc d.dmem) (hR : RunG c g cc) :
    ∀ hs es hc pcs, RunAt d.dmem (c.fw 496) hs es hc pcs (c.x0 cc).2.1 →
      ∀ i < (c.x0 cc).2.1.streams.size,
        SegWalk.StreamNameIn c.K.reads d.dmem (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  intro hs es hc pcs hrun i hi
  have hr0 := runAt_of he hhi hv hF hO hSD hCD hR
  have hptr : hs.ptr = g 134 :=
    BitVec.eq_of_toNat_eq (hrun.streams.2.1.2.symm.trans hr0.streams.2.1.2)
  have hi' : i < c.ns := x0_streams_size (c := c) cc ▸ hi
  obtain ⟨hsz, -⟩ := x0_stream hi
  rw [hptr]
  rcases hSD with ⟨h0, -, -⟩ | ⟨-, -, -, hcp⟩
  · omega
  obtain ⟨q, sl, hq, hsl, hlt, hnw, hrd⟩ := he.names i hsz
  refine ⟨q, sl, ?_, (hcp i hi' hsz).2 8 (by simp) sl hsl, hlt, hnw, hrd⟩
  have h := (hcp i hi' hsz).2 0 (by simp) q (by rw [BitVec.add_zero]; exact hq)
  rwa [BitVec.add_zero] at h

/-- **The names of the run's streams are short** where those at the entry are: the length word is copied. -/
theorem few_of {sx xc cb sb : List Region} {t0 : RawTable Nat Cell}
    (hO : Own1 c g cc cb sb t0 d) (hSD : StreamsDone c g cc sx d.dmem)
    (hCD : CountsDone c g xc d.dmem) (hR : RunG c g cc)
    (hN : ∀ i < c.s.2.1.streams.size, SegWalk.NameFew c.m0.dmem (c.hs.ptr + BitVec.ofNat 64 (40 * i))) :
    ∀ hs es hc pcs, RunAt d.dmem (c.fw 496) hs es hc pcs (c.x0 cc).2.1 →
      ∀ i < (c.x0 cc).2.1.streams.size, SegWalk.NameFew d.dmem (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  intro hs es hc pcs hrun i hi sl hw
  have hr0 := runAt_of he hhi hv hF hO hSD hCD hR
  have hptr : hs.ptr = g 134 := BitVec.eq_of_toNat_eq (hrun.streams.2.1.2.symm.trans hr0.streams.2.1.2)
  have hi' : i < c.ns := x0_streams_size (c := c) cc ▸ hi
  obtain ⟨hsz, -⟩ := x0_stream hi
  rw [hptr] at hw
  rcases hSD with ⟨h0, -, -⟩ | ⟨-, -, -, hcp⟩
  · omega
  obtain ⟨q, sl0, -, hsl, -⟩ := he.names i hsz
  obtain rfl : sl = sl0 := hw.2.symm.trans ((hcp i hi' hsz).2 8 (by simp) sl0 hsl).2
  exact hN i hsz sl hsl

omit [GPowTable T] [SharedGPowTable T] he hhi in
/-- **The seeds' table at the segment's `88`** (frame 312): `Prediction::args`' result, its header
copied there (`segInitWords` 312 to 336). -/
theorem seedsAt_of {cb sb : List Region} {t0 : RawTable Nat Cell} (hO : Own1 c g cc cb sb t0 d) :
    Args.SeedTableAt d.dmem (c.fw 312) (g 61) (t0.retain keepSeed)
      (fun k ↦ (c.args0 cc k).filter (keepSeed k)) := by
  have hT := hO.seeds
  have hmask := retain_mask t0 keepSeed
  have hm64 : (t0.retain keepSeed).mask < 2 ^ (8 * 8) := wordAt_lt8 hT.1.mask
  have hg64 : (t0.retain keepSeed).growth < 2 ^ (8 * 8) := wordAt_lt8 hT.1.growth
  have hi64 : (t0.retain keepSeed).items < 2 ^ (8 * 8) := wordAt_lt8 hT.1.items
  have s1 := hF.ptr (o := 312) (j := 61) hv (mem_segW (by simp [segInitWords])) (by decide) rfl
  have s2 := hF.var (o := 320) (n := 8) (j := 62) (v := (t0.retain keepSeed).mask) hv
    (mem_segW (by simp [segInitWords])) (by decide) (hO.seeds0.mask.trans (by rw [hmask])) hm64
    (by decide)
  have s3 := hF.var (o := 328) (n := 8) (j := 102) hv (mem_segW (by simp [segInitWords])) (by decide)
    hO.growth hg64 (by decide)
  have s4 := hF.var (o := 336) (n := 8) (j := 103) hv (mem_segW (by simp [segInitWords])) (by decide)
    hO.items hi64 (by decide)
  exact ⟨⟨s1, by rw [fb_add]; exact s2, by rw [fb_add]; exact s3, by rw [fb_add]; exact s4,
    hT.1.align, hT.1.ctrlBytes, hT.1.elems⟩, hT.2⟩

/-- **The segment** at frame 224: segment `cc`'s start's (`Segment { .. }`), its tables
`segTabs`. -/
theorem segAt_of {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {F : Option (Nat → Cell)}
    {cb sb : List Region} {t0 : RawTable Nat Cell}
    (hmid : Mid c cc σ' bl xb F d) (hO : Own1 c g cc cb sb t0 d) :
    SegAt d.dmem (c.fw 224) (segTabs (g 61) (t0.retain keepSeed)) (c.x0 cc).2.2.1 := by
  have hlen := cc_len he hhi
  have hl0 : cc < c.bs.length := Nat.lt_trans (Nat.lt_succ_self _) hlen
  -- the static empty group's bytes
  have hgrp : ∀ j < 16, d.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 j) =
      some HashTable.ctrlEmpty := fun j hj ↦ by
    rw [hmid.read he hhi (.inl ⟨_, Call.group_mem, inRange_of_lt _ hj⟩)]
    exact he.emptyGroup hj
  -- the segment's words, at `224 + o`
  have e : ∀ o : Nat, c.fw 224 + BitVec.ofNat 64 o = c.fw (224 + o) := fun o ↦ fb_add c 224 o
  have L : ∀ {o n x : Nat}, (⟨0, o, n, .lit x⟩ : Write) ∈ atW.words → 8 ≤ o → x < 2 ^ (8 * n) →
      n ≤ 8 → WordAt d.dmem (c.fw o) n x := fun hm h8 hx hn ↦ hF.lit hm h8 hx hn
  have hdr : ∀ {V : Type} (v : V) (o : Nat), 8 ≤ o →
      (⟨0, 224 + o, 8, .label emptyGroup⟩ : Write) ∈ atW.words →
      (⟨0, 224 + o + 8, 8, .lit 0⟩ : Write) ∈ atW.words →
      (⟨0, 224 + o + 24, 8, .lit 0⟩ : Write) ∈ atW.words →
      TableHdrAt d.dmem (c.fw 224 + BitVec.ofNat 64 o) (addrOf emptyGroupLabel) (emptySeg v) := by
    intro V v o h8 h1 h2 h3
    have w1 := L h2 (by omega) (by decide) (by decide)
    have w2 := L h3 (by omega) (by decide) (by decide)
    rw [← fb_add] at w1 w2
    rw [e]
    exact ⟨hF.group h1 (by omega), w1, w2, fun j hj ↦ hgrp j hj⟩
  have vec : ∀ {o x : Nat}, (⟨0, 224 + o, 8, .lit 0⟩ : Write) ∈ atW.words →
      (⟨0, 224 + o + 8, 8, .lit x⟩ : Write) ∈ atW.words →
      (⟨0, 224 + o + 16, 8, .lit 0⟩ : Write) ∈ atW.words → x < 2 ^ 64 →
      VecHdrAt d.dmem (c.fw 224 + BitVec.ofNat 64 o) ⟨0#64, BitVec.ofNat 64 x⟩ 0 := by
    intro o x h1 h2 h3 hx
    have w1 := L h2 (by omega) (by simpa using hx) (by decide)
    have w2 := L h3 (by omega) (by decide) (by decide)
    rw [← fb_add] at w1 w2
    rw [e]
    refine ⟨L (n := 8) (x := 0) h1 (by omega) (by decide) (by decide), ?_, w2, Nat.zero_le _⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    exact w1
  have ev := vec (o := 0) (x := 8) (mem_segW (by simp [segInitWords]))
    (mem_segW (by simp [segInitWords])) (mem_segW (by simp [segInitWords])) (by decide)
  have fx := vec (o := 24) (x := 4) (mem_segW (by simp [segInitWords]))
    (mem_segW (by simp [segInitWords])) (mem_segW (by simp [segInitWords])) (by decide)
  have pd := vec (o := 48) (x := 4) (mem_segW (by simp [segInitWords]))
    (mem_segW (by simp [segInitWords])) (mem_segW (by simp [segInitWords])) (by decide)
  have notFull : ¬ (HashTable.ctrlEmpty.toNat < 0x80) := by decide
  have hov : OverTableAt d.dmem (c.fw 224 + BitVec.ofNat 64 120) (addrOf emptyGroupLabel)
      (emptySeg (⟨Cell.unwritten, 0, 0⟩ : Over)) (fun _ ↦ none) :=
    ⟨hdr _ 120 (by decide) (mem_segW (by simp [segInitWords])) (mem_segW (by simp [segInitWords]))
        (mem_segW (by simp [segInitWords])),
      fun i _ hf ↦ absurd (show HashTable.ctrlEmpty.toNat < 0x80 from hf) notFull,
      emptySeg_rep _⟩
  have hln : LinksAt d.dmem (c.fw 224 + BitVec.ofNat 64 152) (addrOf emptyGroupLabel)
      (emptySeg ([] : List Nat)) (fun _ ↦ []) :=
    ⟨hdr _ 152 (by decide) (mem_segW (by simp [segInitWords])) (mem_segW (by simp [segInitWords]))
        (mem_segW (by simp [segInitWords])),
      fun i _ hf ↦ absurd (show HashTable.ctrlEmpty.toNat < 0x80 from hf) notFull,
      ⟨fun _ ↦ none, emptySeg_rep _, fun _ ↦ rfl⟩,
      fun i _ hf ↦ absurd (show HashTable.ctrlEmpty.toNat < 0x80 from hf) notFull⟩
  have hseeds := seedsAt_of hv hF hO
  have hsd : CellTableAt d.dmem (c.fw 224 + BitVec.ofNat 64 88) (g 61) (t0.retain keepSeed).toSeg
      (seedMap (c.x0 cc).2.2.1.seeds) := by
    have e' : seedMap (c.x0 cc).2.2.1.seeds = fun k ↦ (c.args0 cc k).filter (keepSeed k) :=
      funext fun k ↦ seedMap_filter _ k
    rw [e', e]
    exact hseeds.toCell
  have hfp := fp32_eq he hl0
  have hfpb := fp32_eq he hlen
  have hnf := nf32_eq he hl0
  have hnfb := nf32_eq he hlen
  have lt := fun {x : Nat} (h : x < 2 ^ 32) ↦
    (Nat.max_lt.mpr ⟨h, (by decide : ProverAsm.Model.Segments.low < 2 ^ 32)⟩)
  have fa := lt (fp_lt he hl0)
  have fb := lt (fp_lt he hlen)
  have na := lt (nf_lt he hl0)
  have nb := lt (nf_lt he hlen)
  -- a `u32` half of a frame word of a ghost
  have half : ∀ {o j i v : Nat} {lo hi : Nat}, (⟨0, 224 + o, 8, .var j⟩ : Write) ∈ atW.words →
      g j = pack32 lo hi → lo < 2 ^ 32 → hi < 2 ^ 32 → (i = 0 ∧ v = lo ∨ i = 4 ∧ v = hi) →
      WordAt d.dmem (c.fw 224 + BitVec.ofNat 64 (o + i)) 4 v := by
    intro o j i v lo hi hm hg hl hh hiv
    have hev : (Sym.eval E (.var j)).toNat = (pack32 lo hi).toNat := by
      show (E.vars j).toNat = _; rw [hv, hg]
    rw [e, ← Nat.add_assoc]
    rcases hiv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := hF.part (o := 224 + o) (j := 0) (m := 4) hm (by omega) (by decide)
      rwa [hev, pack32_lo hl hh] at h
    · have h := hF.part (o := 224 + o) (j := 4) (m := 4) hm (by omega) (by decide)
      rwa [hev, pack32_hi hl hh] at h
  have own32_0 : (own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]) =
      (c.x0 cc).2.2.1.own.1.1 := by show max (fp32 c.p (c.ka cc)) _ = _; rw [hfp]; rfl
  have own32_1 : (own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32]) =
      (c.x0 cc).2.2.1.own.1.2 := by show max (fp32 c.p (c.kb cc)) _ = _; rw [hfpb]; rfl
  have own32_2 : (own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]) =
      (c.x0 cc).2.2.1.own.2.1 := by show max (nf32 c.p (c.ka cc)) _ = _; rw [hnf]; rfl
  have own32_3 : (own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32]) =
      (c.x0 cc).2.2.1.own.2.2 := by show max (nf32 c.p (c.kb cc)) _ = _; rw [hnfb]; rfl
  have b0 : (own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]) < 2 ^ 32 := by rw [own32_0]; exact fa
  have b1 : (own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32]) < 2 ^ 32 := by rw [own32_1]; exact fb
  have b2 : (own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]) < 2 ^ 32 := by rw [own32_2]; exact na
  have b3 : (own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32]) < 2 ^ 32 := by rw [own32_3]; exact nb
  have u32 : ∀ {o n j v : Nat}, (⟨0, 224 + o, n, .var j⟩ : Write) ∈ atW.words →
      g j = BitVec.ofNat 64 v → v < 2 ^ (8 * n) → n ≤ 8 →
      WordAt d.dmem (c.fw 224 + BitVec.ofNat 64 o) n v := fun hm hg hx hn ↦ by
    rw [e]; exact hF.var hv hm (by omega) hg hx hn
  have l0 : ∀ {o n : Nat}, (⟨0, 224 + o, n, .lit 0⟩ : Write) ∈ atW.words → n ≤ 8 →
      WordAt d.dmem (c.fw 224 + BitVec.ofNat 64 o) n 0 := fun hm hn ↦ by
    rw [e]; exact L hm (by omega) (Nat.two_pow_pos _) hn
  have hnext1 : (fp32 c.p (c.kb cc) + c.p.stride) % 2 ^ 32 = (c.x0 cc).2.2.1.next.2 := by
    have hst := (he.fits (cc + 1) hlen).1
    rw [hfpb]; exact Nat.mod_eq_of_lt hst
  have hab := hF.part (o := 488) (n := 2) (s := .lit 0) (j := 0) (m := 1) (mem_segW (by simp [segInitWords])) (by decide)
    (by decide)
  refine
    { events := by
        have e0 : c.fw 224 + BitVec.ofNat 64 0 = c.fw 224 := by rw [e]
        rw [e0] at ev
        exact ev
      event := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      fixups := fx
      fixup := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      pending := pd
      seeds := hsd
      overlay := hov
      links := hln
      own := ⟨?_, ?_, ?_, ?_⟩
      next := ⟨?_, ?_⟩
      used := l0 (o := 248) (mem_segW (by simp [segInitWords])) (by decide)
      parLo := u32 (o := 256) (mem_segW (by simp [segInitWords])) hO.seg.parLo (parLo_lt he)
        (by decide)
      counts := l0 (o := 260) (mem_segW (by simp [segInitWords])) (by decide)
      abandoned := ?_ }
  · rw [← own32_0]
    exact half (o := 224) (i := 0) (mem_segW (by simp [segInitWords])) hO.own0 b0 b1 (.inl ⟨rfl, rfl⟩)
  · rw [← own32_1]
    exact half (o := 224) (i := 4) (mem_segW (by simp [segInitWords])) hO.own0 b0 b1 (.inr ⟨rfl, rfl⟩)
  · rw [← own32_2]
    exact half (o := 232) (i := 0) (mem_segW (by simp [segInitWords])) hO.own1 b2 b3 (.inl ⟨rfl, rfl⟩)
  · rw [← own32_3]
    exact half (o := 232) (i := 4) (mem_segW (by simp [segInitWords])) hO.own1 b2 b3 (.inr ⟨rfl, rfl⟩)
  · exact u32 (o := 240) (mem_segW (by simp [segInitWords]))
      (hO.seg.next0.trans (by rw [hfpb]; rfl)) fb (by decide)
  · rw [← hnext1]
    exact u32 (o := 244) (mem_segW (by simp [segInitWords])) hO.seg.next1
      (Nat.mod_lt _ (by decide)) (by decide)
  · show WordAt d.dmem (c.fw 224 + BitVec.ofNat 64 264) 1 0
    rw [e]
    simpa [Sym.eval] using hab

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] he hhi hv hF in
theorem rows_mem {i : Nat} (hi : i < 6) :
    (⟨0, 544 + 32 * i, 8, .lit 0⟩ : Write) ∈ atW.words ∧
      (⟨0, 552 + 32 * i, 8, .lit 8⟩ : Write) ∈ atW.words ∧
      (⟨0, 560 + 32 * i, 8, .lit 0⟩ : Write) ∈ atW.words ∧
      (⟨0, 568 + 32 * i, 8, .lit 0⟩ : Write) ∈ atW.words := by
  have h : ∀ w ∈ [(⟨0, 544 + 32 * i, 8, .lit 0⟩ : Write), ⟨0, 552 + 32 * i, 8, .lit 8⟩,
      ⟨0, 560 + 32 * i, 8, .lit 0⟩, ⟨0, 568 + 32 * i, 8, .lit 0⟩], w ∈ atW.words := fun w hw ↦
    mem_runW (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩)))
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

omit [GPowTable T] [SharedGPowTable T] he hhi hv in
/-- **The fresh objects' words** (`FreshAt`). -/
theorem freshAt_of : FreshAt d.dmem (c.fw 496) (c.fw 224) (c.fw 96) (addrOf emptyGroupLabel) := by
  have L : ∀ {o n x : Nat}, (⟨0, o, n, .lit x⟩ : Write) ∈ atW.words → 8 ≤ o → x < 2 ^ (8 * n) →
      n ≤ 8 → WordAt d.dmem (c.fw o) n x := fun hm h8 hx hn ↦ hF.lit hm h8 hx hn
  have e : ∀ a o, c.fw a + BitVec.ofNat 64 o = c.fw (a + o) := fun a o ↦ fb_add c a o
  have G : ∀ {o : Nat}, (⟨0, o, 8, .label emptyGroup⟩ : Write) ∈ atW.words → 8 ≤ o →
      WordAt d.dmem (c.fw o) 8 (addrOf emptyGroupLabel).toNat := fun hm h8 ↦ hF.group hm h8
  have nb := hF.part (o := 488) (n := 2) (s := .lit 0) (j := 1) (m := 1) (mem_segW (by simp [segInitWords])) (by decide)
    (by decide)
  refine ⟨fun i hi ↦ ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨m1, m2, m3, m4⟩ := rows_mem hi
    rw [e, e, e, e, show 496 + (48 + 32 * i) = 544 + 32 * i by omega,
      show 496 + (56 + 32 * i) = 552 + 32 * i by omega,
      show 496 + (64 + 32 * i) = 560 + 32 * i by omega,
      show 496 + (72 + 32 * i) = 568 + 32 * i by omega]
    exact ⟨L m1 (by omega) (by decide) (by decide), L m2 (by omega) (by decide) (by decide),
      L m3 (by omega) (by decide) (by decide), L m4 (by omega) (by decide) (by decide)⟩
  · rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, e]
    exact L (mem_runW (by simp [runWords])) (by decide) (by decide) (by decide)
  · exact L (o := 224) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, e]
    exact L (o := 248) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, e]
    exact L (o := 272) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (192#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl, e]
    exact G (o := 416) (mem_segW (by simp [segInitWords])) (by decide)
  · rw [show (200#64 : BitVec 64) = BitVec.ofNat 64 200 from rfl, e]
    exact L (o := 424) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (208#64 : BitVec 64) = BitVec.ofNat 64 208 from rfl, e]
    exact L (o := 432) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (216#64 : BitVec 64) = BitVec.ofNat 64 216 from rfl, e]
    exact L (o := 440) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (120#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl, e]
    exact G (o := 344) (mem_segW (by simp [segInitWords])) (by decide)
  · rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, e]
    exact L (o := 352) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (152#64 : BitVec 64) = BitVec.ofNat 64 152 from rfl, e]
    exact G (o := 376) (mem_segW (by simp [segInitWords])) (by decide)
  · rw [show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, e]
    exact L (o := 384) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (136#64 : BitVec 64) = BitVec.ofNat 64 136 from rfl, e]
    exact L (o := 360) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (144#64 : BitVec 64) = BitVec.ofNat 64 144 from rfl, e]
    exact L (o := 368) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (168#64 : BitVec 64) = BitVec.ofNat 64 168 from rfl, e]
    exact L (o := 392) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, e]
    exact L (o := 400) (mem_segW (by simp [segInitWords])) (by decide) (by decide) (by decide)
  · rw [show (265#64 : BitVec 64) = BitVec.ofNat 64 265 from rfl, e]
    simpa [Sym.eval] using nb
  · exact L (o := 96) (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]
    exact L (o := 104) (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]
    exact L (o := 112) (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide)

omit he hhi hv in
/-- The Keccak steps' empty `Vec` at frame 96. -/
theorem lanes_of : VecHdrAt d.dmem (c.fw 96) ⟨0#64, 8#64⟩ (c.x0 cc).2.2.2.size := by
  have e : ∀ a o, c.fw a + BitVec.ofNat 64 o = c.fw (a + o) := fun a o ↦ fb_add c a o
  show VecHdrAt d.dmem (c.fw 96) ⟨0#64, 8#64⟩ 0
  refine ⟨?_, ?_, ?_, Nat.le_refl _⟩
  · exact hF.lit (o := 96) (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]
    exact hF.lit (o := 104) (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]
    exact hF.lit (o := 112) (mem_ls (by simp [lanesStopWords])) (by decide) (by decide) (by decide)

omit [GPowTable T] [SharedGPowTable T] hhi hv hF in
/-- **The objects' blocks** (`heap_init`'s): the streams' copy `sx`, the counts `xc`, the seeds'
table `sb`. -/
theorem objBlocks_eq {cb sb sx xc : List Region} {t0 : RawTable Nat Cell}
    (hO : Own1 c g cc cb sb t0 d) (hSD : StreamsDone c g cc sx d.dmem)
    (hCD : CountsDone c g xc d.dmem) :
    (⟨BitVec.ofNat 64 c.ns, g 134⟩ : VecHdr).block 40 ++
      (⟨BitVec.ofNat 64 c.pcs, g 148⟩ : VecHdr).block 4 ++
      seedBlock (segTabs (g 61) (t0.retain keepSeed)) = sx ++ xc ++ sb := by
  have hns : c.ns < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hO.pred.nlt
  have hlow := he.countsLow
  have nsv : (BitVec.ofNat 64 c.ns).toNat = c.ns := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have pcv : (BitVec.ofNat 64 c.pcs).toNat = c.pcs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ne0 : ∀ {v : Nat}, (BitVec.ofNat 64 v).toNat = v → 0 < v → BitVec.ofNat 64 v ≠ 0 :=
    fun hv' hp h ↦ by
      have := congrArg BitVec.toNat h
      rw [hv'] at this
      simp at this
      omega
  have h1 : (⟨BitVec.ofNat 64 c.ns, g 134⟩ : VecHdr).block 40 = sx := by
    unfold VecHdr.block
    rcases hSD with ⟨h0, -, rfl⟩ | ⟨hpos, -, rfl, -⟩
    · simp [h0]
    · simp only [ne0 nsv hpos, ↓reduceIte, nsv]
  have h2 : (⟨BitVec.ofNat 64 c.pcs, g 148⟩ : VecHdr).block 4 = xc := by
    unfold VecHdr.block
    rcases hCD with ⟨h0, -, rfl⟩ | ⟨hpos, -, rfl, -⟩
    · simp [h0]
    · simp only [ne0 pcv hpos, ↓reduceIte, pcv]
  have h3 : seedBlock (segTabs (g 61) (t0.retain keepSeed)) = sb := by
    unfold seedBlock
    show (if (t0.retain keepSeed).mask = 0 then [] else
      [cellTableBlock (g 61) (t0.retain keepSeed).mask]) = sb
    rw [retain_mask t0 keepSeed]
    rcases hO.seeds0.blk with ⟨h0, -, -, rfl⟩ | ⟨h3, rfl⟩
    · simp [h0]
    · simp only [show t0.mask ≠ 0 by omega, ↓reduceIte]
  rw [h1, h2, h3]

/-- **The walk's objects** at the call (`ObjsAt`): the run at frame 496, the segment at 224, the
Keccak steps at 96, owning the streams' copy, the counts and the seeds' table. -/
theorem objsAt_of {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {F : Option (Nat → Cell)}
    {cb sb sx xc : List Region} {t0 : RawTable Nat Cell} (hg : Ghosts c g cc)
    (hmid : Mid c cc σ' bl xb F d) (hO : Own1 c g cc cb sb t0 d)
    (hSD : StreamsDone c g cc sx d.dmem) (hCD : CountsDone c g xc d.dmem) (hR : RunG c g cc)
    (hM : ∀ b ∈ sx ++ xc ++ sb, Mapped d.dmem b.1 b.2) :
    ObjsAt c.K d.dmem (c.fw 496) (c.fw 224) (c.fw 96) c.hp.ptr c.E.ga c.n (c.x0 cc)
      (sx ++ xc ++ sb) := by
  have hrun := runAt_of he hhi hv hF hO hSD hCD hR
  have hseg := segAt_of he hhi hv hF hmid hO
  have hns : c.ns < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hO.pred.nlt
  have e : ∀ o : Nat, c.fw 224 + BitVec.ofNat 64 o = c.fw (224 + o) := fun o ↦ fb_add c 224 o
  have hn64 : c.n < 2 ^ (8 * 8) := wordAt_lt8 he.pages.2.2.1
  refine ⟨⟨_, c.es, _, c.pcs, hrun, ?_, fun i hi ↦ ?_⟩, ⟨_, hseg⟩, ⟨_, lanes_of hF⟩, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · show (BitVec.ofNat 64 c.ns).toNat < 2 ^ 63
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨hs, he'⟩ := x0_stream hi
    rw [he']
    exact c.K.entries_next _ _ _ _ (c.K.entries_frame c.m0.dmem d.dmem _ _ (he.stream _ hs).2
      fun p hp ↦ hmid.read he hhi (.inr (.inl hp)))
  · have hsbM : ∀ b ∈ seedBlock (segTabs (g 61) (t0.retain keepSeed)), Mapped d.dmem b.1 b.2 :=
      fun b hb ↦ hM b (by rw [← objBlocks_eq he hO hSD hCD]; exact List.mem_append_right _ hb)
    -- the static empty group's 16 `EMPTY` bytes, as at the entry
    have hgrp : BytesAt d.dmem (addrOf emptyGroupLabel) (List.replicate 16 HashTable.ctrlEmpty) :=
      fun j hj ↦ by
        have hj' : j < 16 := by simpa using hj
        rw [hmid.read he hhi (.inl ⟨_, Call.group_mem, inRange_of_lt _ hj'⟩), List.getElem_replicate]
        exact he.emptyGroup hj'
    -- the seeds' header copied to the segment's `88` (frame 312)
    have hseeds : ∃ ts mp, Args.SeedTableAt d.dmem (c.fw 224 + 88#64) (g 61) ts mp ∧
        ts.toSeg = (segTabs (g 61) (t0.retain keepSeed)).seeds :=
      ⟨t0.retain keepSeed, fun k ↦ (c.args0 cc k).filter (keepSeed k),
        by rw [show c.fw 224 + 88#64 = c.fw 312 from fb_add c 224 88]; exact seedsAt_of hv hF hO,
        rfl⟩
    rw [← objBlocks_eq he hO hSD hCD]
    refine c.K.heap_init _ _ _ _ _ _ _ _ _ _ _ _ hrun hseg (freshAt_of hF) he.kitGroup hgrp
      (he.aligned _ List.mem_cons_self) ?_ hseeds hsbM (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ Nat.two_pow_pos 32) rfl rfl rfl rfl
    show (t0.retain keepSeed).mask = 0 → g 61 = _
    rw [retain_mask t0 keepSeed]
    rcases hO.seeds0.blk with ⟨-, -, h61, -⟩ | ⟨h3, -⟩
    · exact fun _ ↦ h61
    · omega
  · rw [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, e]
    exact hF.ptr hv (mem_segW (by simp [segInitWords])) (by decide) hO.pages
  · rw [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, e]
    exact hF.var hv (mem_segW (by simp [segInitWords])) (by decide) hO.count hn64 (by decide)
  · rw [show (184#64 : BitVec 64) = BitVec.ofNat 64 184 from rfl, e]
    exact hF.ptr hv (mem_segW (by simp [segInitWords])) (by decide) hg.ga

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
