module

public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# Checks of a call on the `ProverState`, and of a `LeafHasher`, at a stop

- `psCallPreB` (`psCallPre_of`): `PsCallPre rt n σ ps sponge proof openings h extra m`, every conjunct at the stop: the direction flag,
  RSP modulo 16, `RtPre` but the runtime's invariant (`rtPreB`), `ProverStateAt` (`psAtB`), `Disjoint` of the stack, `extra`, the
  structure and its heap's blocks, `NotOwned` of the structure and `extra`, `GotApart`. The ghosts `sponge`, `proof`, `openings` and `h`
  are the ones `fsOf` and `psOf` read off the structure's bytes, so the heap's blocks are the blocks the structure's `Vec`s name.
- `leafHasherB` (`leafHasher_of`): `LeafHashPre`'s existence of `staged`, `rowBytes` and `image` with their bounds and
  `rowsLen = count * rowBytes`: the tag word at `h` and the words at `h + 8` and `h + 16`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsCallPre NotOwned psSize stackRegion)
open ProverAsm.Statement.Keccak (LeafHasherAt stageTileBytes)

@[expose] public section

/-- No byte of the regions is the chosen runtime's. -/
def notOwnedAllB (R : Rec) (s : Stop) (rs : List (BitVec 64 × Nat)) : Bool := rs.all fun r ↦ notOwnedB R s r.1 r.2

/-- **`PsCallPre` at the stop**, `n` bytes of stack, the structure at `ps`, the regions `extra` the call reads. -/
def psCallPreB [Kraken.Labels] (R : Rec) (s : Stop) (n : Nat) (ps : BitVec 64) (extra : List (BitVec 64 × Nat)) : Bool :=
  (psOf s ps).any fun v ↦
    dfB s && decide ((s.reg .rsp).toNat % 16 = 8) && rtPreB R s n && psAtB R s ps v &&
      disjointB ((s.reg .rsp - BitVec.ofNat 64 n, n + 8) :: extra ++ (ps, psSize) :: v.heap.blocks) &&
      notOwnedAllB R s ((ps, psSize) :: extra) && gotApartB ps psSize

/-- The heap's blocks the structure at `ps` names, for the row's output. -/
def psCallText (s : Stop) (ps : BitVec 64) : String :=
  match psOf s ps with
  | some v => s!"proof {v.proof.length} bytes, {v.openings.length} openings, {v.heap.blocks.length} heap blocks, sponge read off the 240 bytes"
  | none => "the ProverState's lengths are beyond the reader's bound"

/-- `LeafHasher`'s `staged`, `rowBytes` and `image` as its words hold them, `LeafHashPre`'s conditions on them, and the rows' length. -/
def leafHasherB (s : Stop) (h : BitVec 64) (rowsLen count : Nat) : Bool :=
  let staged := wordVal s h 4 == 1
  let rowBytes := wordVal s (h + 8#64) 8
  let image := wordVal s (h + 16#64) 8
  wordAtB s h 4 (if staged then 1 else 0) && wordAtB s (h + 8#64) 8 rowBytes &&
    (!staged || wordAtB s (h + 16#64) 8 image) &&
    (!staged || decide (0 < image ∧ image ≤ stageTileBytes ∧ 0 < rowBytes ∧ stageTileBytes * rowBytes < 2 ^ 64)) &&
    decide (rowsLen = count * rowBytes)

/-- The hasher's ghosts, for the row's output. -/
def leafHasherText (s : Stop) (h : BitVec 64) : String :=
  s!"staged {wordVal s h 4 == 1}, row_bytes {wordVal s (h + 8#64) 8}, image {wordVal s (h + 16#64) 8}"

end

public section

/-- A byte of a region is `a + i`, `i` below its length. -/
theorem exists_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) : ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

theorem notOwnedAll_of {R : Rec} {s : Stop} {rs : List (BitVec 64 × Nat)} (h : notOwnedAllB R s rs = true) :
    NotOwned (s.σ R) rs := by
  rintro p ⟨r, hr, hp⟩ ho
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hp
  exact notOwned_of (List.all_eq_true.mp h r hr) i hi ho

/-- **`psCallPreB` gives `PsCallPre`**, of the ghosts `fsOf` and `psOf` read, given the runtime's invariant. -/
theorem psCallPre_of [Kraken.Labels] {R : Rec} {s : Stop} {n : Nat} {ps : BitVec 64} {extra : List (BitVec 64 × Nat)}
    {rt : Runtime} (h : psCallPreB R s n ps extra = true) (hinv : rt.Inv (s.σ R) s.data.dmem) :
    ∃ v, psOf s ps = some v ∧
      PsCallPre rt n (s.σ R) ps (fsOf s ps) v.proof v.openings v.heap extra s.data := by
  unfold psCallPreB at h
  generalize psOf s ps = o at h
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some v =>
    rw [Option.any_some] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hdf, hr⟩, hrt⟩, hps⟩, hd⟩, hno⟩, hga⟩ := h
    refine ⟨v, rfl, df_of hdf, by rw [Stop.rsp_data]; exact hr, rtPre_of hrt hinv, psAt_of hps, ?_,
      notOwnedAll_of hno, gotApart_of hga⟩
    simpa [stackRegion, Stop.rsp_data] using disjoint_of hd

/-- **`leafHasherB` gives `LeafHashPre`'s hasher clause.** -/
theorem leafHasher_of {s : Stop} {h : BitVec 64} {rowsLen count : Nat} (hc : leafHasherB s h rowsLen count = true) :
    ∃ staged rowBytes image, LeafHasherAt s.data.dmem h staged rowBytes image ∧
      (staged = true → 0 < image ∧ image ≤ stageTileBytes ∧ 0 < rowBytes ∧ stageTileBytes * rowBytes < 2 ^ 64) ∧
      rowsLen = count * rowBytes := by
  unfold leafHasherB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  refine ⟨wordVal s h 4 == 1, wordVal s (h + 8#64) 8, wordVal s (h + 16#64) 8,
    ⟨wordAt_of h1, wordAt_of h2, fun hs ↦ wordAt_of (h3.resolve_left (by simp [hs]))⟩,
    fun hs ↦ h4.resolve_left (by simp [hs]), h5⟩

end

end ProverX64V3Clmul.Runtime.RealRun
