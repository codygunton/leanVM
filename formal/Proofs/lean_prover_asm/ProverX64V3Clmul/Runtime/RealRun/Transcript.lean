module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# Checks of the transcript's data layouts at a stop

- `fsAtB` (`fsAt_of`): `FsAt d a (fsOf s a)`. The sponge is read off the 240 bytes at `a` as `StateBytes` lays it out
  (`fsOf`): the tag and the ground challenge, the 25 lanes as its state, the `n_pending` scalars from the rate's
  lanes; the check then compares the bytes with the ones `StateBytes` gives that sponge, so a misread sponge fails.
- `proverStateAtB` (`proverStateAt_of`): `ProverStateAt (s.σ R) d a (fsOf s a) proof openings heap`, the ghosts read off
  the `ProverState` at `a` (`psOf`): the proof's `Vec` and its bytes, the openings' `Vec`, each opening's `Vec` and bytes.
  `σ` is the runtime's state chosen at the stop (`Stop.σ`, its live blocks the traced ones).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Sponge duplexInput rateScalars)
open ProverAsm.Statement.Transcript (StateBytes groundBytes lanesBytes scalarSize)
open ProverAsm.Statement.TranscriptTier (FsAt VecHdr VecHdrAt BlocksLive BytesVecAt PsHeap ProverStateAt Disjoint psSize
  proofOff openingsOff vecSize)

@[expose] public section

/-- Word `i` of the memory at `a`: the 8 bytes from `a + 8 i`. -/
def wordOf (s : Stop) (a : BitVec 64) (i : Nat) : UInt64 := UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * i)) 8)

/-- **The sponge the 240 bytes at `a` hold**: words `0..4` the ground challenge (word `0` its tag), words `4..29` the
lanes, word `29` the number of waiting scalars, each scalar the rate's lanes `4i..4i+4` (three limbs, its tag). -/
def fsOf (s : Stop) (a : BitVec 64) : Sponge :=
  let w := wordOf s a
  let lane (j : Nat) : UInt64 := w (4 + j)
  { state := Vector.ofFn fun j : Fin 25 ↦ lane j
    pending := (List.range (min (w 29).toNat rateScalars)).map fun i ↦
      (E.ofLimbs (K.ofLane (lane (4 * i))) (K.ofLane (lane (4 * i + 1))) (K.ofLane (lane (4 * i + 2))),
        (lane (4 * i + 3)).toNat)
    ground := if w 0 = 1 then some (E.ofLimbs (K.ofLane (w 1)) (K.ofLane (w 2)) (K.ofLane (w 3))) else none }

/-- The bytes `8..32` at `a`: the ground challenge's, or spare when none waits. -/
def spareOf (s : Stop) (a : BitVec 64) : List UInt8 :=
  (List.range 24).map fun i ↦ UInt8.ofNat (wordVal s (a + BitVec.ofNat 64 (8 + i)) 1)

/-- The 240 bytes of the sponge `sp`, `StateBytes`'s, with `spare` in the ground's place. -/
def fsBytes (sp : Sponge) (spare : List UInt8) : List UInt8 :=
  groundBytes sp.ground spare ++ lanesBytes (duplexInput sp) ++ wordBytes sp.pending.length.toUInt64

/-- **`FsAt d a (fsOf s a)`** at the stop. -/
def fsAtB (s : Stop) (a : BitVec 64) : Bool :=
  let sp := fsOf s a
  decide (sp.pending.length ≤ rateScalars) && bytesB s a (fsBytes sp (spareOf s a))

/-! ## `ProverState` -/

/-- The capacity and pointer of the `Vec` at `a`. -/
def hdrOf (s : Stop) (a : BitVec 64) : VecHdr := ⟨BitVec.ofNat 64 (wordVal s a 8), BitVec.ofNat 64 (wordVal s (a + 8#64) 8)⟩

/-- The length of the `Vec` at `a`. -/
def lenOf (s : Stop) (a : BitVec 64) : Nat := wordVal s (a + 16#64) 8

/-- The `n` bytes from `p`. -/
def bytesRead (s : Stop) (p : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ UInt8.ofNat (wordVal s (p + BitVec.ofNat 64 i) 1)

/-- A `Vec`'s length the check reads at most: beyond, the memory is not a `ProverState`'s. -/
def vecLenBound : Nat := 2 ^ 28

/-- The `Vec<u8>` at `a`: its header and bytes, none when its length is beyond `vecLenBound` or its capacity. -/
def bytesVecOf (s : Stop) (a : BitVec 64) : Option (VecHdr × List UInt8) :=
  let h := hdrOf s a; let n := lenOf s a
  if n ≤ h.cap.toNat ∧ n ≤ vecLenBound then some (h, bytesRead s h.ptr n) else none

/-- **The ghosts of the `ProverState` at `a`**: the proof, the openings, the heap's headers. -/
structure PsView where
  proof : List UInt8
  openings : List (List UInt8)
  heap : PsHeap

/-- The `i`-th opening's `Vec` of the openings' buffer at `p`. -/
def slotAddr (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (vecSize * i)

/-- The `ProverState`'s ghosts as its memory holds them; none when a length is beyond its bound. -/
def psOf (s : Stop) (a : BitVec 64) : Option PsView := do
  let (ph, proof) ← bytesVecOf s (a + BitVec.ofNat 64 proofOff)
  let oa := a + BitVec.ofNat 64 openingsOff
  let oh := hdrOf s oa; let n := lenOf s oa
  if n > vecLenBound then none else
  let slots ← (List.range n).mapM fun i ↦ bytesVecOf s (slotAddr oh.ptr i)
  some ⟨proof, slots.map (·.2), ⟨ph, oh, slots.map (·.1)⟩⟩

/-- `VecHdrAt d a h len` at the stop. -/
def vecHdrAtB (s : Stop) (a : BitVec 64) (h : VecHdr) (len : Nat) : Bool :=
  wordAtB s a 8 h.cap.toNat && wordAtB s (a + 8#64) 8 h.ptr.toNat && wordAtB s (a + 16#64) 8 len && decide (len ≤ h.cap.toNat)

/-- `BlocksLive (s.σ R) d bs` at the stop. -/
def blocksLiveB (R : Rec) (s : Stop) (bs : List (BitVec 64 × Nat)) : Bool :=
  bs.all fun b ↦ decide (b ∈ (s.σ R).live) && mappedAtB s b.1 b.2 && noWrapB b.1 b.2

/-- `BytesVecAt (s.σ R) d a h bytes` at the stop. -/
def bytesVecAtB (R : Rec) (s : Stop) (a : BitVec 64) (h : VecHdr) (bytes : List UInt8) : Bool :=
  vecHdrAtB s a h bytes.length && blocksLiveB R s (h.block 1) && bytesB s h.ptr bytes

/-- `ProverStateAt (s.σ R) d a (fsOf s a) v.proof v.openings v.heap` at the stop, for the ghosts `v`. -/
def psAtB (R : Rec) (s : Stop) (a : BitVec 64) (v : PsView) : Bool :=
  fsAtB s a && bytesVecAtB R s (a + BitVec.ofNat 64 proofOff) v.heap.proof v.proof &&
    vecHdrAtB s (a + BitVec.ofNat 64 openingsOff) v.heap.openings v.openings.length &&
    blocksLiveB R s (v.heap.openings.block vecSize) && decide (v.heap.slots.length = v.openings.length) &&
    (List.range v.openings.length).all (fun i ↦ match v.heap.slots[i]?, v.openings[i]? with
      | some h, some o => bytesVecAtB R s (v.heap.openings.ptr + BitVec.ofNat 64 (vecSize * i)) h o
      | _, _ => false) &&
    disjointB ((a, psSize) :: v.heap.blocks)

/-- **`ProverStateAt`** at the stop, the ghosts read off the memory (`psOf`). -/
def proverStateAtB (R : Rec) (s : Stop) (a : BitVec 64) : Bool := (psOf s a).any (psAtB R s a)

end

public section

theorem fsAt_of {s : Stop} {a : BitVec 64} (h : fsAtB s a = true) : FsAt s.data.dmem a (fsOf s a) := by
  simp only [fsAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, ⟨h.1, spareOf s a, by simp [spareOf, scalarSize], rfl⟩, bytes_of h.2⟩

theorem vecHdrAt_of {s : Stop} {a : BitVec 64} {h : VecHdr} {len : Nat} (hc : vecHdrAtB s a h len = true) :
    VecHdrAt s.data.dmem a h len := by
  simp only [vecHdrAtB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨wordAt_of hc.1.1.1, wordAt_of hc.1.1.2, wordAt_of hc.1.2, hc.2⟩

theorem blocksLive_of {R : Rec} {s : Stop} {bs : List (BitVec 64 × Nat)} (h : blocksLiveB R s bs = true) :
    BlocksLive (s.σ R) s.data.dmem bs := by
  intro b hb
  have hb' := List.all_eq_true.mp h b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  exact ⟨hb'.1.1, mappedAt_of hb'.1.2, noWrap_of hb'.2⟩

theorem bytesVecAt_of {R : Rec} {s : Stop} {a : BitVec 64} {h : VecHdr} {bytes : List UInt8}
    (hc : bytesVecAtB R s a h bytes = true) : BytesVecAt (s.σ R) s.data.dmem a h bytes := by
  simp only [bytesVecAtB, Bool.and_eq_true] at hc
  exact ⟨vecHdrAt_of hc.1.1, blocksLive_of hc.1.2, bytes_of hc.2⟩

theorem psAt_of {R : Rec} {s : Stop} {a : BitVec 64} {v : PsView} (h : psAtB R s a v = true) :
    ProverStateAt (s.σ R) s.data.dmem a (fsOf s a) v.proof v.openings v.heap := by
  simp only [psAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfs, hp⟩, ho⟩, hb⟩, hl⟩, hs⟩, hd⟩ := h
  refine ⟨fsAt_of hfs, bytesVecAt_of hp, vecHdrAt_of ho, blocksLive_of hb, hl, fun i hi hi' ↦ ?_, disjoint_of hd⟩
  have hi2 := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at hi2
  exact bytesVecAt_of hi2

/-- **`proverStateAtB` gives `ProverStateAt`**, of the ghosts `psOf` reads. -/
theorem proverStateAt_of {R : Rec} {s : Stop} {a : BitVec 64} (h : proverStateAtB R s a = true) :
    ∃ v, psOf s a = some v ∧ ProverStateAt (s.σ R) s.data.dmem a (fsOf s a) v.proof v.openings v.heap := by
  unfold proverStateAtB at h
  generalize hv : psOf s a = o at h
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some v => rw [Option.any_some] at h; exact ⟨v, rfl, psAt_of h⟩

end

end ProverX64V3Clmul.Runtime.RealRun
