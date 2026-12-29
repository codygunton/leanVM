module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.StateDef
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Execute.SegRun.FrameDef

/-!
# The worker's loop kit (x86-64)

`loopKit`: the `LoopKit` of the worker's `walk::<Segment>`, its predicates the machine code's:

- `LanesAt`: the Keccak steps' `Vec<Lanes>` at `la`, its header (`VecHdrAt`), its block (`200`
  bytes an element, `lanesBytes`), each element's 25 lanes, the words `walk::<Mem>`'s `LanesPushed`
  writes;
- `hintAt40`: a hint's fields in its 40 bytes (`hintFields`), but `AllocArm`'s sizes, which lie past
  them: only their slice's length;
- `opFields`: an op's fields (`WalkMem/Fields.lean`), all in its 48 bytes.

Their frame laws: `lanesAt_frame`, `hintAt40_frame`, `opFields_frame`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (RHint Op)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

/-! ## Words in a range -/

/-- Two offsets from a base are one. -/
theorem add_ofNat_add (a : BitVec 64) (x z : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 z = a + BitVec.ofNat 64 (x + z) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A word at offset `o + o'` of a range where memory agrees. -/
theorem wordAt_in2 {d d' : DataMem} {b : BitVec 64} {N o o' n v : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 o + BitVec.ofNat 64 o') n v) (hon : o + o' + n ≤ N)
    (hag : ∀ p, InRange b N p → d'.get? p = d.get? p) :
    WordAt d' (b + BitVec.ofNat 64 o + BitVec.ofNat 64 o') n v := by
  rw [add_ofNat_add] at h ⊢
  exact Hints.WordAt.of_agreeIn h hon hag

/-! ## The Keccak steps -/

/-- **The Keccak steps' `Vec<Lanes>` at `la` hold `ks`**, owning `bl`: its header `h`, its block
(`lanesBytes` an element), element `j`'s lane `i` the `u64` at `200 j + 8 i`; the block below
`2^63` bytes, as a `RawVec` keeps it. -/
def LanesAt (d : DataMem) (la : BitVec 64) (ks : Array KeccakState) (bl : List Region) : Prop :=
  ∃ h : VecHdr, VecHdrAt d la h ks.size ∧ bl = h.block lanesBytes ∧
    (∀ j (hj : j < ks.size) i (hi : i < 25),
      WordAt d (h.ptr + BitVec.ofNat 64 (lanesBytes * j + 8 * i)) 8 ks[j][i].toNat) ∧
    lanesBytes * h.cap.toNat < 2 ^ 63

/-- **`LanesAt` reads only the header's 24 bytes and the block.** -/
theorem lanesAt_frame {d d' : DataMem} {la : BitVec 64} {ks : Array KeccakState}
    {bl : List Region} (h : LanesAt d la ks bl)
    (hag : ∀ p, (InRange la 24 p ∨ InRegions bl p) → d'.get? p = d.get? p) :
    LanesAt d' la ks bl := by
  obtain ⟨hv, hh, rfl, hw, hc⟩ := h
  refine ⟨hv, Hints.VecHdrAt.of_agree hh fun p hp ↦ hag p (.inl hp), rfl, fun j hj i hi ↦ ?_, hc⟩
  have hle : ks.size ≤ hv.cap.toNat := hh.2.2.2
  have hcap : hv.cap ≠ 0 := fun e ↦ by
    have h0 : hv.cap.toNat = 0 := by rw [e]; rfl
    omega
  have hblk : hv.block lanesBytes = [(hv.ptr, lanesBytes * hv.cap.toNat)] := by
    unfold VecHdr.block
    simp only [hcap, ↓reduceIte]
  refine Hints.WordAt.of_agreeIn (b := hv.ptr) (N := lanesBytes * hv.cap.toNat)
    (hw j hj i hi) ?_ fun p hp ↦ hag p (.inr ⟨_, by rw [hblk]; exact List.mem_singleton_self _, hp⟩)
  have : j + 1 ≤ hv.cap.toNat := by omega
  have := Nat.mul_le_mul_left lanesBytes this
  simp only [lanesBytes] at *
  omega

/-- The steps' header: `LanesAt`'s. -/
theorem lanesAt_hdr {d : DataMem} {la : BitVec 64} {ks : Array KeccakState} {bl : List Region}
    (h : LanesAt d la ks bl) : ∃ hv, VecHdrAt d la hv ks.size :=
  let ⟨hv, hh, _⟩ := h
  ⟨hv, hh⟩

/-- The steps' blocks: the header's, below `2^63` bytes. -/
theorem lanesAt_block {d : DataMem} {la : BitVec 64} {ks : Array KeccakState} {bl : List Region}
    (h : LanesAt d la ks bl) : ∃ hk : VecHdr, VecHdrAt d la hk ks.size ∧
      bl = hk.block lanesBytes ∧ lanesBytes * hk.cap.toNat < 2 ^ 63 :=
  let ⟨hv, hh, hb, _, hc⟩ := h
  ⟨hv, hh, hb, hc⟩

/-- A word read at `a'` in `d'` where `d'` from `a'` reads as `d` from `a`. -/
theorem wordAt_moved {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.1 hi)]

/-- Two `Vec` headers read at the same address are the same. -/
theorem vecHdr_eq {d : DataMem} {a : BitVec 64} {h h' : VecHdr} {n n' : Nat}
    (h1 : VecHdrAt d a h n) (h2 : VecHdrAt d a h' n') : h = h' := by
  obtain ⟨c, p⟩ := h
  obtain ⟨c', p'⟩ := h'
  have ec : c.toNat = c'.toNat := h1.1.2.symm.trans h2.1.2
  have ep : p.toNat = p'.toNat := h1.2.1.2.symm.trans h2.2.1.2
  rw [BitVec.eq_of_toNat_eq ec, BitVec.eq_of_toNat_eq ep]

/-- **`KECCAK`'s step on the steps** (`LanesStep`): unchanged, or one lane state pushed, its old
elements carried to the (perhaps grown) block. -/
theorem lanesAt_step {d d' : DataMem} {la : BitVec 64} {hk hk' : VecHdr}
    {ks ks' : Array KeccakState} (hL : LanesAt d la ks (hk.block lanesBytes))
    (hh : VecHdrAt d la hk ks.size) (hs : LanesStep d d' la hk hk' ks ks') :
    LanesAt d' la ks' (hk'.block lanesBytes) := by
  rcases hs with ⟨rfl, rfl, hkeep⟩ | ⟨lanes, rfl, hh', hcap', hnew, hold⟩
  · exact lanesAt_frame hL hkeep
  obtain ⟨hv, hv1, -, hw, -⟩ := hL
  obtain rfl : hv = hk := vecHdr_eq hv1 hh
  refine ⟨hk', hh', rfl, fun j hj i hi ↦ ?_, hcap'⟩
  rw [Array.size_push] at hj
  rcases Nat.lt_or_ge j ks.size with hjl | hjg
  · simp only [Array.getElem_push, hjl, ↓reduceDIte]
    refine wordAt_moved (hw j hjl i hi) fun t ht ↦ ?_
    rw [add_ofNat_add, add_ofNat_add]
    have := Nat.mul_le_mul_left lanesBytes (show j + 1 ≤ ks.size by omega)
    exact hold _ (by simp only [lanesBytes] at *; omega)
  · obtain rfl : j = ks.size := by omega
    simp only [Array.getElem_push, Nat.lt_irrefl, ↓reduceDIte]
    exact hnew i hi

/-! ## A hint's fields -/

/-- **A hint's fields in its 40 bytes**: `hintFields`, but `AllocArm`'s sizes (past the hint): their
slice's length only. -/
def hintAt40 (d : DataMem) (a : BitVec 64) : RHint → Prop
  | .allocArm ptr sel sizes =>
      WordAt d (a + 4#64) 4 ptr ∧ WordAt d (a + 8#64) 4 sel ∧ WordAt d (a + 32#64) 8 sizes.length
  | h => hintFields d a h

/-- A `BitsDest` at offset `o` of the hint, in its 40 bytes. -/
theorem bitsFields_in {d d' : DataMem} {a : BitVec 64} {o : Nat} {b : LeanVM.Prover.Exec.BitsDest}
    (h : bitsFields d (a + BitVec.ofNat 64 o) b) (ho : o + 8 ≤ 40)
    (hag : ∀ p, InRange a 40 p → d'.get? p = d.get? p) : bitsFields d' (a + BitVec.ofNat 64 o) b :=
  ⟨Hints.WordAt.of_agreeIn h.1 (by omega) hag, wordAt_in2 (o' := 4) h.2 (by omega) hag⟩

/-- **`hintAt40` reads only the hint's 40 bytes.** -/
theorem hintAt40_frame {d d' : DataMem} {a : BitVec 64} {h : RHint} (hh : hintAt40 d a h)
    (hag : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    hintAt40 d' a h := by
  have hg : ∀ p, InRange a 40 p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hp
    exact hag i hi
  have W : ∀ {o n v : Nat}, WordAt d (a + BitVec.ofNat 64 o) n v → o + n ≤ 40 →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun h ho ↦ Hints.WordAt.of_agreeIn h ho hg
  have B : ∀ {o : Nat} {b}, bitsFields d (a + BitVec.ofNat 64 o) b → o + 8 ≤ 40 →
      bitsFields d' (a + BitVec.ofNat 64 o) b := fun h ho ↦ bitsFields_in h ho hg
  cases h with
  | frameAddress => exact W hh (by decide)
  | allocFrames =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hh
    exact ⟨W h1 (by decide), W h2 (by decide), W h3 (by decide), W h4 (by decide), W h5 (by decide)⟩
  | alloc => exact ⟨W hh.1 (by decide), W hh.2 (by decide)⟩
  | allocDyn => exact ⟨W hh.1 (by decide), W hh.2 (by decide)⟩
  | allocArm => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2 (by decide)⟩
  | cellAddress => exact ⟨W hh.1 (by decide), W hh.2 (by decide)⟩
  | witnessStack => exact ⟨W hh.1 (by decide), W hh.2 (by decide)⟩
  | witnessHeap => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2 (by decide)⟩
  | log2Ceil =>
    obtain ⟨h1, h2, h3, h4⟩ := hh
    exact ⟨W h1 (by decide), W h2 (by decide), W h3 (by decide), B h4 (by decide)⟩
  | bitDecompose =>
    obtain ⟨h1, h2, h3⟩ := hh
    exact ⟨W h1 (by decide), W h2 (by decide), B h3 (by decide)⟩
  | bitDecomposeExp =>
    obtain ⟨h1, h2, h3⟩ := hh
    exact ⟨W h1 (by decide), W h2 (by decide), B h3 (by decide)⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hh
    refine ⟨W h1 (by decide), W h2 (by decide), W h3 (by decide), W h4 (by decide),
      W h5 (by decide), B h6 (by decide), ?_⟩
    cases startCell with
    | none => exact W h7 (by decide)
    | some s => exact ⟨W h7.1 (by decide), wordAt_in2 (o := 32) (o' := 4) h7.2 (by decide) hg⟩
  | windowsExp =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
    exact ⟨W h1 (by decide), W h2 (by decide), W h3 (by decide), W h4 (by decide),
      W h5 (by decide), B h6 (by decide)⟩
  | fieldLimbs => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2 (by decide)⟩
  | inverse => exact ⟨W hh.1 (by decide), W hh.2 (by decide)⟩
  | print => exact W hh (by decide)

/-! ## An op's fields -/

/-- **`opFields` reads only the op's 48 bytes.** -/
theorem opFields_frame {d d' : DataMem} {a : BitVec 64} {op : Op} (hh : opFields d a op)
    (hag : ∀ i < 48, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    opFields d' a op := by
  have hg : ∀ p, InRange a 48 p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hp
    exact hag i hi
  have W : ∀ {o n v : Nat}, WordAt d (a + BitVec.ofNat 64 o) n v → o + n ≤ 48 →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun h ho ↦ Hints.WordAt.of_agreeIn h ho hg
  have W1 : ∀ {o n v : Nat}, WordAt d (a + 1#64 + BitVec.ofNat 64 o) n v → 1 + o + n ≤ 48 →
      WordAt d' (a + 1#64 + BitVec.ofNat 64 o) n v := fun h ho ↦ wordAt_in2 (o := 1) h ho hg
  cases op with
  | xor => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2 (by decide)⟩
  | mul => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2 (by decide)⟩
  | set => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2.1 (by decide),
      W hh.2.2.2 (by decide)⟩
  | deref => exact ⟨W (o := 1) hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2.1 (by decide),
      W hh.2.2.2 (by decide)⟩
  | jump => exact ⟨W hh.1 (by decide), W hh.2.1 (by decide), W hh.2.2 (by decide)⟩
  | keccak m tail b8 cap out x flags =>
    obtain ⟨⟨f0, f1, f2, f3, f4, f5, f6⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hh
    have e0 : a + 1#64 = a + 1#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    refine ⟨⟨?_, W1 f1 (by decide), W1 f2 (by decide), W1 f3 (by decide), W1 f4 (by decide),
        W1 f5 (by decide), fun c hc ↦ W1 (f6 c hc) (by decide)⟩, W h1 (by decide),
      W h2 (by decide), W h3 (by decide), W h4 (by decide), W h5 (by decide), W h6 (by decide),
      W h7 (by decide), W h8 (by decide), W h9 (by decide), W h10 (by decide)⟩
    rw [e0] at f0 ⊢
    exact W1 f0 (by decide)

/-! ## The kit -/

/-- **The worker's loop kit**: the steps' `LanesAt`, the hints' `hintAt40`, the ops' `opFields`. -/
def loopKit : LoopKit where
  Lanes := LanesAt
  lanes_frame _ _ _ _ _ h hag := lanesAt_frame h hag
  lanes_hdr _ _ _ _ h := lanesAt_hdr h
  lanes_block _ _ _ _ h := lanesAt_block h
  lanes_step _ _ _ _ _ _ _ hL hh hs := lanesAt_step hL hh hs
  HintAt := hintAt40
  OpAt := opFields
  hintAt_frame _ _ _ _ h hag := hintAt40_frame h hag
  opAt_frame _ _ _ _ h hag := opFields_frame h hag
  hintAt_frameAddress _ _ _ h := h
  hintAt_alloc _ _ _ _ h := h
  hintAt_cellAddress _ _ _ _ h := h
  hintAt_allocDyn _ _ _ _ h := h
  hintAt_allocFrames _ _ _ _ _ _ _ h := h
  hintAt_log2Ceil _ _ _ _ _ _ h := h
  hintAt_bitDecompose _ _ _ _ _ h := h
  hintAt_bitDecomposeExp _ _ _ _ _ h := h
  hintAt_digitDecomposeExp _ _ _ _ _ _ _ _ _ h := h
  hintAt_windowsExp _ _ _ _ _ _ _ _ h := h
  hintAt_inverse _ _ _ _ h := h
  hintAt_fieldLimbs _ _ _ _ _ h := h
  hintAt_witnessStack _ _ _ _ _ h := h
  hintAt_witnessHeap _ _ _ _ _ _ h := h
  opAt_arith _ _ _ _ _ _ h hop := by rcases hop with rfl | rfl <;> exact h
  opAt_set _ _ _ _ h := h
  opAt_jump _ _ _ _ _ h := h
  opAt_deref _ _ _ _ _ _ h := h
  opAt_keccak _ _ _ _ _ _ _ _ _ h := h

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
