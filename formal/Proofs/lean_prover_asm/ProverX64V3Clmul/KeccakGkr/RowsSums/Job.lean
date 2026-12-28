module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Link

/-!
# `rows_and_sums`' job: its claims fold into the slots and write their own rows

- `get?_chunks`: the rows' bytes after a claim's chunks: each byte the row's (`rowsVal`), whatever memory held;
- `RsGeo`: the static part of `RsInv`; `RsInv.frame`: the invariant reads only the bytes the closure reads;
- `rs_folds`: the claims are a `FoldsOwn`: the slots `slotV`, the own bytes `rowsOf`;
- `rows_dispatch`: the dispatch of such a job from a site's `DispatchAt` and the pool's one contract, and what it leaves: every row the row closure's
  (`rowsVal`), and the slots' sums, reduced and added, the model's (`rowsAndSums`).
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

/-- The byte of the rows at `p`. -/
def rowsVal (E : RsEnv) (row : ℕ → Row) (p : BitVec 64) : UInt8 :=
  rowByte (row ((p - E.rowsP).toNat / 96)) ((p - E.rowsP).toNat % 96)

/-- **The static part of the invariant**: no range wraps around; the rows and the slots are apart from what the closure reads and from each other. -/
structure RsGeo [Kraken.Labels] (E : RsEnv) (src : RowSrc) (lc : Label) (T n : Nat) : Prop where
  rowsN : 96 * n < 2 ^ 64
  slotsN : NoWrap E.slots (128 * T)
  rowsApart : ∀ p, RowsB E n p → ¬ RsRd E src lc p ∧ ¬ SlotsB E T p
  slotsApart : ∀ p, SlotsB E T p → ¬ RsRd E src lc p

/-- The row closure's inputs are read only through its bytes, which are mapped. -/
structure RowSrc.Local (src : RowSrc) : Prop where
  frame : ∀ d d', (∀ q, src.Rd q → d'.get? q = d.get? q) → src.Inv d → src.Inv d'
  mapped : ∀ d, src.Inv d → ∀ q, src.Rd q → (d.get? q).isSome

end

public section

/-! ## The rows' bytes -/

section
variable {E : RsEnv} {n : Nat}

theorem inChunk_iff (hn : 96 * n < 2 ^ 64) {t : Nat} {p : BitVec 64} : InChunk E n t p ↔
    96 * (rowChunk * t) ≤ (p - E.rowsP).toNat ∧ (p - E.rowsP).toNat < 96 * (rowChunk * t) + 96 * chunkLen n t := by
  unfold InChunk InRange chunkLen rowChunk
  have e : p - (E.rowsP + BitVec.ofNat 64 (96 * (1024 * t))) = (p - E.rowsP) - BitVec.ofNat 64 (96 * (1024 * t)) := by
    generalize BitVec.ofNat 64 (96 * (1024 * t)) = z
    bv_omega
  rw [e]
  generalize p - E.rowsP = x
  have hx := x.isLt
  by_cases ht : 1024 * t < n
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 96 * (1024 * t)) (by omega)]
    omega
  · have : min 1024 (n - 1024 * t) = 0 := by omega
    rw [this]
    omega

theorem InChunk.rows (hn : 96 * n < 2 ^ 64) {t : Nat} {p : BitVec 64} (h : InChunk E n t p) : RowsB E n p := by
  have := (inChunk_iff hn).1 h
  unfold chunkLen rowChunk at this
  show (p - E.rowsP).toNat < 96 * n
  omega

theorem InChunk.inj (hn : 96 * n < 2 ^ 64) {t t' : Nat} {p : BitVec 64} (h : InChunk E n t p) (h' : InChunk E n t' p) : t = t' := by
  have h1 := (inChunk_iff hn).1 h
  have h2 := (inChunk_iff hn).1 h'
  unfold chunkLen rowChunk at h1 h2
  omega

/-- A row's byte is in its chunk. -/
theorem InChunk.of_rows (hn : 96 * n < 2 ^ 64) {p : BitVec 64} (h : RowsB E n p) :
    InChunk E n ((p - E.rowsP).toNat / (96 * rowChunk)) p := by
  have h : (p - E.rowsP).toNat < 96 * n := h
  refine (inChunk_iff hn).2 ?_
  unfold chunkLen rowChunk
  omega

open Classical in
theorem get?_writeChunk (hn : 96 * n < 2 ^ 64) (row : ℕ → Row) (d : DataMem) (t : Nat) (p : BitVec 64) :
    (writeChunk E row n d t).get? p = if InChunk E n t p then some (rowsVal E row p) else d.get? p := by
  have hc : 96 * chunkLen n t ≤ 2 ^ 64 := by unfold chunkLen rowChunk; omega
  rw [writeChunk, get?_writeBytes _ _ _ _ _ hc]
  by_cases h : InChunk E n t p
  · rw [ite_eq_left h, ite_eq_left (by exact h)]
    have h1 := (inChunk_iff hn).1 h
    have e : (p - (E.rowsP + BitVec.ofNat 64 (96 * (rowChunk * t)))).toNat = (p - E.rowsP).toNat - 96 * (rowChunk * t) := by
      rw [show p - (E.rowsP + BitVec.ofNat 64 (96 * (rowChunk * t))) = (p - E.rowsP) - BitVec.ofNat 64 (96 * (rowChunk * t)) by
        generalize BitVec.ofNat 64 (96 * (rowChunk * t)) = z
        bv_omega, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (p - E.rowsP).isLt
      unfold rowChunk at h1 ⊢
      omega
    rw [e, rowsVal, show rowChunk * t + ((p - E.rowsP).toNat - 96 * (rowChunk * t)) / 96 = (p - E.rowsP).toNat / 96 by unfold rowChunk at h1 ⊢; omega,
      show ((p - E.rowsP).toNat - 96 * (rowChunk * t)) % 96 = (p - E.rowsP).toNat % 96 by unfold rowChunk at h1 ⊢; omega]
  · rw [ite_eq_right h, ite_eq_right (by exact h)]

open Classical in
/-- **The rows' bytes after the chunks `ts`.** -/
theorem get?_chunks (hn : 96 * n < 2 ^ 64) (row : ℕ → Row) (p : BitVec 64) : ∀ (ts : List ℕ) (d : DataMem),
    (ts.foldl (writeChunk E row n) d).get? p = if ∃ t ∈ ts, InChunk E n t p then some (rowsVal E row p) else d.get? p
  | [], d => by simp
  | t :: ts, d => by
    rw [List.foldl_cons, get?_chunks hn row p ts, get?_writeChunk hn]
    by_cases h : ∃ t ∈ ts, InChunk E n t p <;> by_cases h' : InChunk E n t p <;> simp [h, h']

theorem kept_chunks (row : ℕ → Row) : ∀ (ts : List ℕ) (d : DataMem), Kept d (ts.foldl (writeChunk E row n) d)
  | [], _ => fun _ h ↦ h
  | _ :: ts, _ => fun p h ↦ kept_chunks row ts _ p (kept_writeBytes _ _ _ _ p h)

theorem rowsOf_iff {c : Claim} {p : BitVec 64} : rowsOf E n c p ↔ ∃ t ∈ chunksOf c, InChunk E n t p := by
  unfold rowsOf chunksOf
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, List.mem_range'_1.2 ⟨h1, by omega⟩, h3⟩
  · rintro ⟨t, h, h3⟩
    have := List.mem_range'_1.1 h
    exact ⟨t, this.1, by omega, h3⟩

end

/-! ## The slot's bytes -/

section

open Classical in
theorem get?_writeSlot (d : DataMem) (a : BitVec 64) (acc : Sums) (p : BitVec 64) :
    (writeSlot d a acc).get? p = if (p - (a + 8#64)).toNat < 96 then some (sumsByte acc (p - (a + 8#64)).toNat)
      else if ¬ slotFull d a ∧ (p - a).toNat < 8 then some (if (p - a).toNat = 0 then 1 else 0) else d.get? p := by
  rw [writeSlot, get?_writeBytes _ _ _ _ _ (by decide)]
  by_cases h : slotFull d a
  · simp [h]
  · rw [ite_eq_right h, get?_writeBytes _ _ _ _ _ (by decide)]
    simp [h]

theorem kept_writeSlot (d : DataMem) (a : BitVec 64) (acc : Sums) : Kept d (writeSlot d a acc) := by
  classical
  intro p h
  rw [get?_writeSlot]
  split
  · rfl
  · split
    · rfl
    · exact h

theorem writeSlot_off {d : DataMem} {a : BitVec 64} {acc : Sums} {p : BitVec 64} (h : ¬ InRange a 104 p) :
    (writeSlot d a acc).get? p = d.get? p := by
  classical
  unfold InRange at h
  rw [get?_writeSlot, ite_eq_right (by bv_omega), ite_eq_right (by omega)]

theorem slotFull_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ q, InRange a 104 q → d.get? q = d'.get? q) : slotFull d a ↔ slotFull d' a := by
  unfold slotFull
  rw [wordOf_congr fun i hi ↦ h _ (inRange_ofNat (by omega) (by decide))]

theorem unredAt_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ i < 48, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    unredAt d a = unredAt d' a := by
  unfold unredAt
  rw [wordOf_congr (a := a) fun i hi ↦ h i (by omega), wordOf_congr (a := a + 16#64) fun i hi ↦ ?_, wordOf_congr (a := a + 32#64) fun i hi ↦ ?_]
  · have := h (32 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := h (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem slotAcc_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ q, InRange a 104 q → d.get? q = d'.get? q) : slotAcc d a = slotAcc d' a := by
  classical
  have e : ∀ o, o + 48 ≤ 104 → unredAt d (a + BitVec.ofNat 64 o) = unredAt d' (a + BitVec.ofNat 64 o) := fun o ho ↦ unredAt_congr fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (inRange_ofNat (by omega) (by decide))
  unfold slotAcc slotSums
  have e1 := e 8 (by decide)
  have e2 := e 56 (by decide)
  simp only [slotFull_congr h]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, e1, e2]

end

/-! ## The job -/

section
variable [Kraken.Labels] {E : RsEnv} {src : RowSrc} {lc : Label} {T n : Nat}

theorem RsInv.geo {d : DataMem} (h : RsInv E src lc T n d) (hn : 0 < E.rowsP.toNat) : RsGeo E src lc T n where
  rowsN := by have := h.noWrap.2.2.2.2.2.2.2.2.1; unfold NoWrap at this; omega
  slotsN := h.noWrap.2.2.2.2.2.2.2.2.2
  rowsApart := h.rowsApart
  slotsApart := h.slotsApart

omit [Kraken.Labels] in
theorem wordsAt_congr {d d' : DataMem} {a : BitVec 64} {m : Nat} {f : ℕ → BitVec 64} (h : ∀ q, InRange a (8 * m) q → d'.get? q = d.get? q)
    (hm : 8 * m ≤ 2 ^ 64) (hw : WordsAt d a m f) : WordsAt d' a m f := fun j hj ↦
  (hw j hj).of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (inRange_ofNat (by omega) hm)

omit [Kraken.Labels] in
theorem wordAt_congrR {d d' : DataMem} {a : BitVec 64} {m v : Nat} (h : ∀ q, InRange a m q → d'.get? q = d.get? q)
    (hm : m ≤ 2 ^ 64) (hw : WordAt d a m v) : WordAt d' a m v := hw.of_agree fun _ hi ↦ h _ (inRange_ofNat hi hm)

/-- **The invariant reads only the bytes the closure reads**, and that the rows and the slots are mapped. -/
theorem RsInv.frame (hs : src.Local) {d d' : DataMem} (h : RsInv E src lc T n d) (hag : ∀ q, RsRd E src lc q → d'.get? q = d.get? q)
    (hm : ∀ q, RsJ E src lc T n q → (d'.get? q).isSome) : RsInv E src lc T n d' where
  env := wordsAt_congr (fun q hq ↦ hag q (.inl hq)) (by decide) h.env
  view := wordsAt_congr (fun q hq ↦ hag q (.inr (.inl hq))) (by decide) h.view
  run := wordAt_congrR (fun q hq ↦ hag q (.inr (.inr (.inl hq)))) (by decide) h.run
  mrc := wordsAt_congr (fun q hq ↦ hag q (.inr (.inr (.inr (.inl hq))))) (by decide) h.mrc
  fcl := wordAt_congrR (fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inl hq)))))) (by decide) h.fcl
  rowsV := wordsAt_congr (fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inr (.inl hq))))))) (by decide) h.rowsV
  srcInv := hs.frame d d' (fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))) h.srcInv
  const := ⟨wordAt_congrR (fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))) (by decide) h.const.1, h.const.2⟩
  tls := by
    have hg : ∀ q, InRange (addrOf (workerId ++ "@TLSLD")) 16 q → d'.get? q = d.get? q :=
      fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))
    refine ⟨fun i hi ↦ by rw [hg _ (inRange_ofNat hi (by decide))]; exact h.tls.1 i hi, h.tls.2.of_agree fun i hi ↦ ?_⟩
    have := hg (addrOf (workerId ++ "@TLSLD") + BitVec.ofNat 64 (8 + i)) (inRange_ofNat (by omega) (by decide))
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  rowsMapped := fun i hi ↦ hm _ (.inr (.inl (inRange_ofNat hi (by have := h.noWrap.2.2.2.2.2.2.2.2.1; unfold NoWrap at this; omega))))
  slotsMapped := fun i hi ↦ hm _ (.inr (.inr (inRange_ofNat hi (by have := h.noWrap.2.2.2.2.2.2.2.2.2; unfold NoWrap at this; omega))))
  noWrap := h.noWrap
  rowsApart := h.rowsApart
  slotsApart := h.slotsApart

theorem RsInv.mapped {d : DataMem} (h : RsInv E src lc T n d) (hs : src.Local) {q : BitVec 64} (hq : RsJ E src lc T n q) :
    (d.get? q).isSome := by
  have at' : ∀ {a : BitVec 64} {m : Nat}, Mapped d a m → InRange a m q → (d.get? q).isSome := fun hm hq ↦ BarFix.mapped hm hq
  have ws : ∀ {a : BitVec 64} {m : Nat} {f : ℕ → BitVec 64}, WordsAt d a m f → InRange a (8 * m) q → (d.get? q).isSome := by
    intro a m f hw hq
    have hq' : (q - a).toNat < 8 * m := hq
    have := (hw ((q - a).toNat / 8) (by omega)).1 ((q - a).toNat % 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod, BarFix.at_off] at this
  rcases hq with (hq | hq | hq | hq | hq | hq | hq | hq | hq) | hq | hq
  · exact ws h.env hq
  · exact ws h.view hq
  · exact at' h.run.1 hq
  · exact ws h.mrc hq
  · exact at' h.fcl.1 hq
  · exact ws h.rowsV hq
  · exact hs.mapped d h.srcInv q hq
  · exact at' h.const.1.1 hq
  · exact at' h.tls.1 hq
  · exact at' h.rowsMapped hq
  · exact at' h.slotsMapped hq

omit [Kraken.Labels] in
theorem slotV_slots {w : Nat} {q : BitVec 64} (h : slotV E T w q) : SlotsB E T q := by
  obtain ⟨hw, h⟩ := h
  unfold slotAddr InRange at h
  show (q - E.slots).toNat < 128 * T
  have hw2 : 128 * w + 128 ≤ 128 * T := by omega
  bv_omega

omit [Kraken.Labels] in
theorem slotV_inj {w w' : Nat} {q : BitVec 64} (hN : NoWrap E.slots (128 * T)) (h : slotV E T w q) (h' : slotV E T w' q) : w = w' := by
  obtain ⟨hw, h⟩ := h
  obtain ⟨hw', h'⟩ := h'
  unfold slotAddr InRange at h h'
  unfold NoWrap at hN
  have hw2 : 128 * w + 128 ≤ 128 * T := by omega
  have hw3 : 128 * w' + 128 ≤ 128 * T := by omega
  bv_omega

omit [Kraken.Labels] in
theorem rsEff_kept (row : ℕ → Row) (c : Claim) (d : DataMem) : Kept d (rsEff E T row n c d) := by
  unfold rsEff
  dsimp only
  split
  · exact fun p h ↦ kept_writeSlot _ _ _ p (kept_chunks row _ _ p h)
  · exact kept_chunks row _ _

/-- **The claims fold into the slots and write their own rows.** -/
theorem rs_folds (hs : src.Local) (G : RsGeo E src lc T n) :
    FoldsOwn T (tasks n) (RsInv E src lc T n) (RsJ E src lc T n) (rsEff E T src.row n) (slotV E T) (rowsOf E n) (fun _ ↦ RsRd E src lc) := by
  classical
  have hrs : ∀ c q, rowsOf E n c q → RowsB E n q := fun c q ⟨t, _, _, h⟩ ↦ h.rows G.rowsN
  have hrv : ∀ c w q, rowsOf E n c q → ¬ slotV E T w q := fun c w q h h' ↦ (G.rowsApart q (hrs c q h)).2 (slotV_slots h')
  have hout : ∀ c d, SameOutside d (rsEff E T src.row n c d) (ownW (slotV E T) (rowsOf E n) c) := fun c d q hq ↦ by
    have h1 : ((chunksOf c).foldl (writeChunk E src.row n) d).get? q = d.get? q := by
      rw [get?_chunks G.rowsN, ite_eq_right fun h ↦ hq (.inr (rowsOf_iff.2 h))]
    unfold rsEff
    dsimp only
    split
    · rename_i hw
      rw [writeSlot_off fun h ↦ hq (.inl ⟨hw, h⟩), h1]
    · exact h1
  -- the rows' writes leave the slot
  have hsl : ∀ (c : Claim) (d : DataMem) (w : Nat), w < T → ∀ q, InRange (slotAddr E w) 104 q →
      ((chunksOf c).foldl (writeChunk E src.row n) d).get? q = d.get? q := fun c d w hw q hq ↦ by
    rw [get?_chunks G.rowsN, ite_eq_right fun h ↦ hrv c w q (rowsOf_iff.2 h) ⟨hw, hq⟩]
  have hrow : ∀ c d p, rowsOf E n c p → (rsEff E T src.row n c d).get? p = some (rowsVal E src.row p) := fun c d p hp ↦ by
    have h1 : ((chunksOf c).foldl (writeChunk E src.row n) d).get? p = some (rowsVal E src.row p) := by
      rw [get?_chunks G.rowsN, ite_eq_left (rowsOf_iff.1 hp)]
    unfold rsEff
    dsimp only
    split
    · rename_i hw
      rw [writeSlot_off fun h ↦ hrv c _ p hp ⟨hw, h⟩, h1]
    · exact h1
  refine ⟨hout, fun c d d' hdd p hp ↦ ?_, fun c d d' _ p hp ↦ ?_, fun w w' q ↦ slotV_inj G.slotsN,
    fun _ w q _ h h' ↦ G.slotsApart q (slotV_slots h') h, fun w _ q h ↦ .inr (.inr (slotV_slots h)),
    fun c c' q _ _ hra h h' ↦ ?_, hrv, fun c _ q _ h h' ↦ (G.rowsApart q (hrs c q h')).1 h, fun c d h ↦ ?_, fun d0 h0 c d _ hag hm ↦
      h0.frame hs (fun q hq ↦ hag q (.inl hq)) hm⟩
  · obtain ⟨hw, hp⟩ := hp
    have hag : ∀ q, InRange (slotAddr E c.worker) 104 q → d.get? q = d'.get? q := fun q hq ↦ hdd q (.inr ⟨hw, hq⟩)
    unfold rsEff
    dsimp only
    rw [ite_eq_left hw, ite_eq_left hw, get?_writeSlot, get?_writeSlot, slotAcc_congr hag, hsl c d _ hw p hp, hsl c d' _ hw p hp, hag p hp,
      slotFull_congr (d := (chunksOf c).foldl _ d) (d' := (chunksOf c).foldl _ d') fun q hq ↦ by rw [hsl c d _ hw q hq, hsl c d' _ hw q hq, hag q hq]]
  · rw [hrow c d p hp, hrow c d' p hp]
  · obtain ⟨t, h1, h2, h3⟩ := h
    obtain ⟨t', h1', h2', h3'⟩ := h'
    have := h3.inj G.rowsN h3'
    unfold RangesApart at hra
    omega
  · refine h.frame hs (fun q hq ↦ hout c d q ?_) fun q hq ↦ rsEff_kept _ c d q ?_
    · rintro (h' | h')
      · exact G.slotsApart q (slotV_slots h') hq
      · exact (G.rowsApart q (hrs c q h')).1 hq
    · exact h.mapped hs hq

end

/-! ## The two row closures -/

theorem f192sAt_congr {d d' : DataMem} {a : BitVec 64} {m : Nat} {f : ℕ → F192} (h : ∀ q, InRange a (24 * m) q → d'.get? q = d.get? q)
    (hm : 24 * m ≤ 2 ^ 64) (hw : F192sAt d a m f) : F192sAt d' a m f := fun j hj i hi ↦
  (h _ (inRange_ofNat (by omega) hm)).trans (hw j hj i hi)

theorem f192sAt_mapped {d : DataMem} {a : BitVec 64} {m : Nat} {f : ℕ → F192} (hw : F192sAt d a m f) {q : BitVec 64} (hq : InRange a (24 * m) q) :
    (d.get? q).isSome := by
  have hq' : (q - a).toNat < 24 * m := hq
  have := hw ((q - a).toNat / 24) (by omega) ((q - a).toNat % 24) (by omega)
  rw [Nat.div_add_mod, BarFix.at_off] at this
  rw [this]
  rfl

theorem wordsAt_mapped {d : DataMem} {a : BitVec 64} {m : Nat} {f : ℕ → BitVec 64} (hw : WordsAt d a m f) {q : BitVec 64}
    (hq : InRange a (8 * m) q) : (d.get? q).isSome := by
  have hq' : (q - a).toNat < 8 * m := hq
  have := (hw ((q - a).toNat / 8) (by omega)).1 ((q - a).toNat % 8) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod, BarFix.at_off] at this

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
