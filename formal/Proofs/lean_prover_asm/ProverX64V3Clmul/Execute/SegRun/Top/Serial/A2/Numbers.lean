module

public import ProverAsm.Model.Segments.Bounds
public import ProverX64V3Clmul.Execute.SegRun.Own.Result
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cmp
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.ObjSup
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Rest

/-!
# `segments::run`'s part a2 (x86-64): the numbers of a pass with a dispatch, and the walks' premises

- `Fits`: the prediction's numbers in a pass that dispatches (`fits_of_ready`): every frame and heap below `2 ^ 28`;
- `PredL.ghost`: a ghost of the prediction's words is the word; from it `PredL.words2`, `PredL.frN`, `PredL.pd`,
    `PredL.cmpW`;
- `RunG`: the `Run`'s words that the check reads, in the ghosts; `RunG.str`, `RunG.cp`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState interpCursors)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt RunAt)

@[expose] public section

/-- **The numbers of a prediction that dispatches**, a stream of `n` entries in `s` segments. -/
structure Fits (p : Prediction Arg) (n s : Nat) : Prop where
  two : 2 ≤ s
  le : 8 * s ≤ n - 6
  res : p.at2.fp + (n - 2) * p.stride ≤ p.at2.nextFree
  reach : reach p n < 2 ^ 28

/-- **The `Run`'s words that the check reads after the walk** to `w` (ghosts 223 to 226): its streams `hs`, its frame,
`next_free`. -/
structure RunG [Host] (X : Px a2Fx) (w : WalkState GPow) (hs : VecHdr) : Prop where
  hdr : VecHdrAt X.d0 X.c.ra hs w.2.1.streams.size
  blk : hs.block 40 ⊆ X.bl
  next : ∀ i (hi : i < w.2.1.streams.size), WordAt X.d0 (hs.ptr + BitVec.ofNat 64 (40 * i + 32)) 8 w.2.1.streams[i].next
  g223 : X.g0 223 = hs.ptr
  g224 : X.g0 224 = BitVec.ofNat 64 w.2.1.streams.size
  g225 : ∃ pc < 2 ^ 32, X.g0 225 = pair32 pc w.2.1.fp
  g226 : ∃ y < 2 ^ 32, X.g0 226 = pair32 w.2.1.nextFree y
  fp32 : w.2.1.fp < 2 ^ 32
  nf32 : w.2.1.nextFree < 2 ^ 32

end

public section

/-! ## The model's numbers -/

section
variable {p : Prediction Arg} {n s k : Nat}

/-- **A qualified prediction's numbers.** -/
theorem fits_of_qual [Kraken.Labels] {c : Ctx} {nf0 heap0 : Nat} (hn : nf0 ≤ p.at2.nextFree)
    (hq : qualifies p n nf0 heap0 (segmentCount n c.threads) (execDriver (T := GPow) c.plan).maxCells = true) :
    Fits p n (segmentCount n c.threads) := by
  obtain ⟨h1, h2, -, h4⟩ := qualifies_eq_true.mp hq
  have h4 : reach p n < 2 ^ 28 := h4
  have h2 : p.at2.fp + (n - 3 + 1) * p.stride ≤ nf0 := h2
  have hs := segmentCount_le n c.threads
  have h5 : firstIter = 5 := rfl
  have h8 : minIterations = 8 := rfl
  rw [h5, h8] at hs
  refine ⟨h1, by omega, ?_, h4⟩
  rw [show n - 2 = n - 3 + 1 by omega]
  exact Nat.le_trans h2 hn

/-- **A pass that dispatches `p` qualified it.** -/
theorem fits_of_ready [Kraken.Labels] {c : Ctx} {t v : WalkState GPow} (h : prep (execDriver (T := GPow) c.plan)
    c.threads t (.ready p n v)) :
    Fits p n (segmentCount n c.threads) := by
  rcases hm : (execDriver (T := GPow) c.plan).mark ((execDriver (T := GPow) c.plan).pc t) with _ | mk
  · unfold prep at h
    rw [hm] at h
    exact h.elim
  rw [prep_eq _ _ hm] at h
  obtain ⟨t1, hw, hk⟩ := walkThen_ready h
  unfold kAt1 at hk
  split at hk
  · cases hk
  obtain ⟨t2, hu, hk⟩ := walkThen_ready hk
  unfold kAt2 at hk
  split at hk
  · cases hk
  rename_i p' hp
  split at hk
  · cases hk
  rename_i hq
  -- the checks end in `p'` and the stream's length
  have key : ∀ (is : List Nat) (x : WalkState GPow) (l : Nat), checks (execDriver c.plan) p'
      (kReady (execDriver c.plan) c.threads l p') is x (.ready p n v) → p' = p ∧ l = n := by
    intro is
    induction is with
    | nil =>
      intro x l hc
      have hc : kReady (execDriver c.plan) c.threads l p' x (.ready p n v) := hc
      unfold kReady at hc
      split at hc
      · cases hc
        exact ⟨rfl, rfl⟩
      · cases hc
    | cons i is ih =>
      intro x l hc
      obtain ⟨y, -, hc⟩ := walkThen_ready hc
      split at hc
      · exact ih y l hc
      · cases hc
  obtain ⟨rfl, hn⟩ := key _ _ _ hk
  rw [hn] at hq
  have hnf : t.2.1.nextFree ≤ t2.2.1.nextFree :=
    Reaches.nextFree_le (ProverAsm.Model.Execute.arms GPow) (hw.reaches.trans hu.reaches)
  have hat : p'.at2.nextFree = t2.2.1.nextFree := congrArg Start.nextFree (predict_at2 hp)
  exact fits_of_qual (hnf.trans_eq hat.symm) (Bool.eq_true_of_not_eq_false hq)

/-- `n` is small: each iteration takes a cell of the frames. -/
theorem Fits.n32 (F : Fits p n s) (hs : 0 < p.stride) : n < 2 ^ 32 := by
  have h1 := F.res
  have h2 := F.reach
  have h3 : n - 2 ≤ (n - 2) * p.stride := Nat.le_mul_of_pos_right _ hs
  unfold ProverAsm.Model.Segments.reach at h2
  omega

/-- The frames up to iteration `n`. -/
theorem Fits.fp (F : Fits p n s) (hk : k ≤ n) : (p.start k).fp < 2 ^ 28 := by
  have h1 := F.res
  have h2 := F.reach
  have h3 : (k - 2) * p.stride ≤ (n - 2) * p.stride := Nat.mul_le_mul_right _ (by omega)
  unfold ProverAsm.Model.Segments.reach at h2
  show p.at2.fp + (k - 2) * p.stride < _
  omega

/-- The heaps up to iteration `n - 1`. -/
theorem Fits.nf (F : Fits p n s) (hk : k + 1 ≤ n) : (p.start k).nextFree < 2 ^ 28 :=
  Nat.lt_of_le_of_lt (p.start_nextFree_le_reach hk) F.reach

theorem Fits.end32 (F : Fits p n s) : End32 p n := by
  have h1 := F.two
  have h2 := F.le
  exact ⟨Nat.lt_trans (F.fp (by omega)) (by decide), Nat.lt_trans (F.fp (by omega)) (by decide),
    Nat.lt_trans (F.nf (by omega)) (by decide), Nat.lt_trans (F.nf (by omega)) (by decide)⟩

end

/-! ## The prediction's ghosts -/

/-- A word from its bytes. -/
theorem wordAt8_of {d : DataMem} {a x : BitVec 64} (h : ∀ j < 8, d.get? (a + BitVec.ofNat 64 j) = some (Sym.byteOf x j)) :
    WordAt d a 8 x.toNat :=
  wordAt_of_digits x.isLt fun i hi ↦ by rw [h i hi, ProverX64V3Clmul.Hints.byteOf_eq']

variable [Host] {X : Px a2Fx} {hc hd ha hs : VecHdr} {p : Prediction Arg} {n s k : Nat} {w : WalkState GPow}

/-- **A ghost of the prediction's words is the word.** -/
theorem PredL.ghost (P : PredL X hc hd ha p) {i v : Nat} (hi : i < 12)
    (h : wordOf X.d0 (X.c.R + 328#64 + BitVec.ofNat 64 (8 * i)) 8 = v) : X.g0 (207 + i) = BitVec.ofNat 64 v := by
  have hw : WordAt X.d0 (X.c.R + 328#64 + BitVec.ofNat 64 (8 * i)) 8 (X.g0 (207 + i)).toNat :=
    wordAt8_of fun j hj ↦ by
      rw [← P.words i hi j hj]
      congr 1
      rw [show 336 + 8 * i + j = 8 + (328 + (8 * i + j)) by omega, BitVec.ofNat_add 8, BitVec.ofNat_add 328,
        BitVec.ofNat_add (8 * i), ← BitVec.add_assoc (X.c.R - 8#64), BitVec.sub_add_cancel, ← BitVec.add_assoc,
        ← BitVec.add_assoc]
  rw [← h, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The ghosts of the prediction's words**: the cursors' `Vec`s, the pairs of `u32`s. -/
theorem PredL.words2 (P : PredL X hc hd ha p) :
    (X.g0 208 = hc.ptr ∧ X.g0 209 = BitVec.ofNat 64 p.at2.cursors.length ∧ X.g0 210 = pair32 p.at2.fp p.at2.nextFree) ∧
      (X.g0 212 = hd.ptr ∧ X.g0 213 = BitVec.ofNat 64 p.dcur.length) ∧ X.g0 218 = pair32 p.stride p.dnf := by
  have hp := P.pred
  have e : ∀ a b : Nat, X.c.R + 328#64 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = X.c.R + 328#64 + BitVec.ofNat 64 (a + b) :=
    fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hv : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨(P.ghost (i := 1) (by decide) hp.cursors.2.1.2).trans (hv _), P.ghost (i := 2) (by decide) hp.cursors.2.2.1.2,
      P.ghost (i := 3) (by decide) (word_pair hp.fp (by rw [BitVec.add_assoc]; exact hp.nextFree)).2⟩,
    ⟨(P.ghost (i := 5) (by decide) (e 32 8 ▸ hp.dcurs.2.1.2)).trans (hv _),
      P.ghost (i := 6) (by decide) (e 32 16 ▸ hp.dcurs.2.2.1.2)⟩,
    P.ghost (i := 11) (by decide) (word_pair hp.stride (by rw [BitVec.add_assoc]; exact hp.dnf)).2⟩

/-- The lengths and the numbers of a prediction in memory. -/
theorem PredL.lts (P : PredL X hc hd ha p) : p.at2.cursors.length < 2 ^ 64 ∧ p.dcur.length < 2 ^ 64 ∧ p.stride < 2 ^ 32 ∧
    p.dnf < 2 ^ 32 := by
  have hp := P.pred
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hp.cursors.2.2.1.2]; exact wordOf_lt_pow _ _ 8
  · rw [← hp.dcurs.2.2.1.2]; exact wordOf_lt_pow _ _ 8
  · rw [← hp.stride.2]; exact wordOf_lt_pow _ _ 4
  · rw [← hp.dnf.2]; exact wordOf_lt_pow _ _ 4

/-- **The frames' words.** -/
theorem PredL.frN (P : PredL X hc hd ha p) (F : Fits p n s) : FrN X p n where
  h210 := P.words2.1.2.2
  h218 := P.words2.2.2
  nf := by have := F.reach; unfold ProverAsm.Model.Segments.reach at this; omega
  dnf := P.lts.2.2.2
  fit := by
    have h1 := F.res
    have h2 := F.reach
    unfold ProverAsm.Model.Segments.reach at h2
    omega

omit [Host] in
/-- A `Vec`'s block with an element. -/
theorem block_mem {h : VecHdr} {len size : Nat} (h0 : 0 < len) (hl : len ≤ h.cap.toNat) : (h.ptr, size * h.cap.toNat)
    ∈ h.block size := by
  unfold VecHdr.block
  rw [ite_eq_right (fun e ↦ by rw [e] at hl; simp at hl; omega)]
  exact List.mem_singleton_self _

/-- **The predicted cursors' block.** -/
theorem PredL.pd (P : PredL X hc hd ha p) (hk : X.g0 220 = BitVec.ofNat 64 k) (k2 : 2 ≤ k) {m : Nat}
    (hm : m = min p.at2.cursors.length p.dcur.length) (h60 : m < 2 ^ 60) (b : BitVec 64) (xb : List Region) (h0 : 0 < m)
    (hb : (b, 8 * m) ∈ xb) : Pd X b hc.ptr hd.ptr m k (p.at2.cursors.getD · 0) (p.dcur.getD · 0) xb where
  pos := h0
  lt := h60
  k2 := k2
  capA := ⟨hc.cap.toNat, Nat.le_trans (by omega) P.pred.cursors.2.2.2, List.mem_append_right _
    (P.hcB (block_mem (len := p.at2.cursors.length) (by omega) P.pred.cursors.2.2.2))⟩
  capD := ⟨hd.cap.toNat, Nat.le_trans (by omega) P.pred.dcurs.2.2.2, List.mem_append_right _
    (P.hdB (block_mem (len := p.dcur.length) (by omega) P.pred.dcurs.2.2.2))⟩
  cur i hi := by
    have hi' : i < p.at2.cursors.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact P.pred.cursor i hi'
  dcur i hi := by
    have hi' : i < p.dcur.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact P.pred.dcur i hi'
  blk := hb
  gA := P.words2.1.1
  gD := P.words2.2.1.1
  gk := hk

/-! ## The `Run`'s ghosts -/

/-- The streams' words. -/
theorem RunG.str (G : RunG X w hs) : Str X hs.ptr w.2.1.streams.size := ⟨G.g223, G.g224⟩

/-- **The block of `start_of`'s cursors.** -/
theorem RunG.cp (G : RunG X w hs) (h0 : 0 < w.2.1.streams.size) {b : BitVec 64} {xb : List Region}
    (hb : (b, 8 * w.2.1.streams.size) ∈ xb) :
    Cp X b hs.ptr w.2.1.streams.size ((interpCursors w).getD · 0) xb where
  pos := h0
  cap := ⟨hs.cap.toNat, G.hdr.2.2.2, List.mem_append_left _ (G.blk (block_mem h0 G.hdr.2.2.2))⟩
  src i hi := by
    have e : (interpCursors w).getD i 0 = w.2.1.streams[i].next := by
      rw [List.getD_eq_getElem?_getD, ProverAsm.Model.Segments.interpCursors_getElem?, Array.getElem?_eq_getElem hi]
      rfl
    rw [e]
    exact G.next i hi
  blk := hb

/-- The streams are fewer than `2 ^ 60`. -/
theorem RunG.lt60 (hX : X.Ok) (G : RunG X w hs) (h0 : 0 < w.2.1.streams.size) : w.2.1.streams.size < 2 ^ 60 := by
  have := (G.cp h0 (b := 0) List.mem_cons_self (xb := [_])).lt hX
  omega

/-- **The words of the two starts.** -/
theorem PredL.cmpW (hX : X.Ok) (P : PredL X hc hd ha p) (G : RunG X w hs) (F : Fits p n s) (h0 : 0 < w.2.1.streams.size)
    (hk : X.g0 220 = BitVec.ofNat 64 k) (k2 : 2 ≤ k) (hkn : k + 1 ≤ n) (hn : n < 2 ^ 32) :
    CmpW X k w.2.1.fp w.2.1.nextFree (p.start k).fp (p.start k).nextFree w.2.1.streams.size where
  start E hE := by
    have hf : (p.start k).fp < 2 ^ 32 := Nat.lt_trans (F.fp (by omega)) (by decide)
    have hn' : (p.start k).nextFree < 2 ^ 32 := Nat.lt_trans (F.nf hkn) (by decide)
    exact startKS_eval ((hE 210 rfl).trans P.words2.1.2.2) ((hE 218 rfl).trans P.words2.2.2) ((hE 220 rfl).trans hk)
        k2 (by omega)
      P.lts.2.2.1 P.lts.2.2.2 hf hn'
  f32 := G.fp32
  n32 := G.nf32
  f32' := Nat.lt_trans (F.fp (by omega)) (by decide)
  n32' := Nat.lt_trans (F.nf hkn) (by decide)
  cnt := G.g224
  pos := h0
  lt := G.lt60 hX h0

omit [Host] in
/-- **The two starts are the model's**, when they are equal as the code compares them. -/
theorem of_stEq (h : StEq w.2.1.fp w.2.1.nextFree (p.start k).fp (p.start k).nextFree w.2.1.streams.size
    (min p.at2.cursors.length p.dcur.length) ((interpCursors w).getD · 0) (pv k (p.at2.cursors.getD · 0) (p.dcur.getD · 0))) :
    Start.mk w.2.1.fp w.2.1.nextFree (interpCursors w) = p.start k := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hl : (interpCursors w).length = w.2.1.streams.size := by simp [interpCursors]
  have e : interpCursors w = List.zipWith (fun c d ↦ (c + (k - 2) * d) % 2 ^ 64) p.at2.cursors p.dcur := by
    refine List.ext_getElem (by rw [List.length_zipWith, hl, h3]) fun i a b ↦ ?_
    have a' : i < w.2.1.streams.size := hl ▸ a
    have b1 : i < p.at2.cursors.length := by omega
    have b2 : i < p.dcur.length := by omega
    have h5 : (interpCursors w).getD i 0 = pv k (p.at2.cursors.getD · 0) (p.dcur.getD · 0) i := h4 i a'
    unfold pv at h5
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b1, List.getElem?_eq_getElem b2,
      Option.getD_some] at h5
    rw [List.getElem_zipWith, h5]
  rw [h1, h2, e]
  rfl

omit [Host] in
/-- **The two starts are equal** as the code compares them, when they are the model's. -/
theorem stEq_of (h : Start.mk w.2.1.fp w.2.1.nextFree (interpCursors w) = p.start k) :
    StEq w.2.1.fp w.2.1.nextFree (p.start k).fp (p.start k).nextFree w.2.1.streams.size (min p.at2.cursors.length
        p.dcur.length)
      ((interpCursors w).getD · 0) (pv k (p.at2.cursors.getD · 0) (p.dcur.getD · 0)) := by
  have hcur := congrArg Start.cursors h
  have hlen : w.2.1.streams.size = min p.at2.cursors.length p.dcur.length := by
    have := congrArg List.length hcur
    simpa [interpCursors, Prediction.start] using this
  refine ⟨⟨⟨congrArg Start.fp h, congrArg Start.nextFree h⟩, hlen⟩, fun i hi ↦ ?_⟩
  have h1 : i < p.at2.cursors.length := by omega
  have h2 : i < p.dcur.length := by omega
  have hcur : interpCursors w = List.zipWith (fun c d ↦ (c + (k - 2) * d) % 2 ^ 64) p.at2.cursors p.dcur := hcur
  show (interpCursors w).getD i 0 = pv k _ _ i
  unfold pv
  rw [hcur, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
