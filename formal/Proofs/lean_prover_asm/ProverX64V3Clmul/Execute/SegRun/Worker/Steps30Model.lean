module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps28
public import ProverAsm.Model.Segments.Frame

/-!
# The segment worker (x86-64): segment `cc`'s start, at `walk::<Segment>`'s call (node 30)

What the call of `walk::<Segment>` needs of the model's start of segment `cc` (`Call.x0`, `segInit`):

- `x0_pages`, `x0_g`: its memory's pages and g-power table are the run's; `x0_cells_off`: a cell
  the segment does not own is the run's;
- `x0_streams_size`, `x0_stream`: the run's streams, their cursors `start(a)`'s;
- `seedMap_filter`: the seeds as the `retain`ed table holds them;
- `parLo_lt`, `fpA_lt`, ...: the segment's `u32`s fit;
- `emptySeg`, `emptySeg_rep`: hashbrown's empty table as the segments' table;
- `wordAt_bytes`: a part of a known word.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (Mem Cell WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable predArgs low segInit)
open ProverX64V3Clmul.Execute.SegRun

public section

/-! ## Bytes -/

/-- **Bytes `j` to `j + m` of a word written little-endian** hold its value's bytes there. -/
theorem wordAt_bytes {d : DataMem} {a x : BitVec 64} {o n j m : Nat} (hjm : j + m ≤ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i)) :
    WordAt d (a + BitVec.ofNat 64 (o + j)) m (x.toNat / 2 ^ (8 * j) % 2 ^ (8 * m)) := by
  refine wordAt_of_digits ?_ fun i hi ↦ ?_
  · rw [show (256 : Nat) ^ m = 2 ^ (8 * m) by rw [Nat.pow_mul]]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, h (j + i) (by omega), Sym.byteOf]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have e1 : (2 : Nat) ^ (8 * m) = 2 ^ (8 * i) * 2 ^ (8 * (m - i)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e2 : (256 : Nat) ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
  have hd : 2 ^ 8 ∣ 2 ^ (8 * (m - i)) := Nat.pow_dvd_pow 2 (by omega)
  rw [e1, e2, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, Nat.mul_add]

/-- **A whole word written little-endian, below `2 ^ (8 m)`.** -/
theorem wordAt_bytes0 {d : DataMem} {a x : BitVec 64} {o m : Nat} {v : Nat} (hx : x.toNat = v)
    (hv : v < 2 ^ (8 * m))
    (h : ∀ i < m, d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i)) :
    WordAt d (a + BitVec.ofNat 64 o) m v := by
  have := wordAt_bytes (j := 0) (m := m) (by omega) h
  rwa [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, hx, Nat.mod_eq_of_lt hv] at this

/-! ## The seeds -/

/-- **The seeds below `LOW` as a map** are the seeds' map filtered by `keepSeed`. -/
theorem seedMap_filter (l : List (Nat × Cell)) (k : Nat) :
    seedMap (l.filter (·.1 < low)) k = (seedMap l k).filter (keepSeed k) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold seedMap at ih ⊢
    by_cases hx : x.1 < low
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      by_cases hk : x.1 = k
      · rw [List.find?_cons_of_pos (by simp [hk]), List.find?_cons_of_pos (by simp [hk])]
        simp [Option.filter, keepSeed, ← hk, hx]
      · rw [List.find?_cons_of_neg (by simp [hk]), List.find?_cons_of_neg (by simp [hk])]
        exact ih
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      by_cases hk : x.1 = k
      · rw [List.find?_cons_of_pos (l := l) (by simp [hk]), ih]
        subst hk
        cases List.find? (fun y ↦ y.1 == x.1) l <;> simp [Option.filter, keepSeed, hx]
      · rw [List.find?_cons_of_neg (l := l) (by simp [hk])]
        exact ih

/-! ## hashbrown's empty table -/

/-- hashbrown's empty table (`RawTable::NEW`) as the segments' table: one bucket, the static
empty group's control bytes. -/
@[expose] def emptySeg {V : Type} (v : V) : ProverAsm.Model.Segments.RawTable V :=
  ⟨0, 0, fun _ ↦ HashTable.ctrlEmpty, fun _ ↦ 0, fun _ ↦ v⟩

/-- **hashbrown's empty table holds the empty map.** -/
theorem emptySeg_rep {V : Type} (v : V) : (emptySeg v).Rep (fun _ ↦ none) where
  full _ _ hf := absurd hf (by show ¬ (HashTable.ctrlEmpty.toNat < 0x80); decide)
  reach _ _ h := nomatch h
  items _ _ := rfl

/-! ## The segment's start -/

section
variable {T : Type} [Kraken.Labels] {c : Call T}

/-- Iteration `k`'s predicted frame fits a `u32`, `k` a bound. -/
theorem fp_lt (he : c.Entry) {i : Nat} (hi : i < c.bs.length) :
    (c.p.start (c.bs.getD i 0)).fp < 2 ^ 32 := by
  have := (he.fits i hi).1; omega

/-- Iteration `k`'s predicted `next_free` fits a `u32`, `k` a bound. -/
theorem nf_lt (he : c.Entry) {i : Nat} (hi : i < c.bs.length) :
    (c.p.start (c.bs.getD i 0)).nextFree < 2 ^ 32 :=
  (he.fits i hi).2

/-- `fp32` of a bound is the predicted frame. -/
theorem fp32_eq (he : c.Entry) {i : Nat} (hi : i < c.bs.length) :
    fp32 c.p (c.bs.getD i 0) = (c.p.start (c.bs.getD i 0)).fp :=
  Nat.mod_eq_of_lt (fp_lt he hi)

/-- `nf32` of a bound is the predicted `next_free`. -/
theorem nf32_eq (he : c.Entry) {i : Nat} (hi : i < c.bs.length) :
    nf32 c.p (c.bs.getD i 0) = (c.p.start (c.bs.getD i 0)).nextFree :=
  Nat.mod_eq_of_lt (nf_lt he hi)

/-- **`par_lo` fits a `u32`**: the least of the first segment's own ranges' starts, or
`u32::MAX`. -/
theorem parLo_lt (he : c.Entry) : ProverAsm.Model.Segments.parLo c.p c.bs < 2 ^ 32 := by
  have hlen : 0 < c.bs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) he.hi
  have key : ∀ l : List Nat, (∀ x ∈ l, x < 2 ^ 32) → l.min?.getD (2 ^ 32 - 1) < 2 ^ 32 := by
    intro l hl
    cases hm : l.min? with
    | none => decide
    | some x => exact hl x (List.min?_mem hm)
  have ha : (c.p.start (c.bs.headD 0)).fp < 2 ^ 32 ∧
      (c.p.start (c.bs.headD 0)).nextFree < 2 ^ 32 := by
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
    have h0 := he.fits 0 hlen
    rw [hxl] at h0 ⊢
    change (c.p.start x).fp + c.p.stride < 2 ^ 32 ∧ (c.p.start x).nextFree < 2 ^ 32 at h0
    change (c.p.start x).fp < 2 ^ 32 ∧ (c.p.start x).nextFree < 2 ^ 32
    exact ⟨by omega, h0.2⟩
  have hlow : low < 2 ^ 32 := by decide
  unfold ProverAsm.Model.Segments.parLo
  apply key
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨r, ⟨hr | hr, -⟩, rfl⟩ := hx <;> subst hr
  · exact Nat.max_lt.mpr ⟨ha.1, hlow⟩
  · exact Nat.max_lt.mpr ⟨ha.2, hlow⟩

variable [GPowTable T] [SharedGPowTable T]

omit [Kraken.Labels] in
/-- Segment `cc`'s start's memory is the run's but for its cells. -/
theorem x0_off (cc : Nat) : { (c.x0 cc).1.1 with cells := c.s.1.cells } = c.s.1 :=
  (ProverAsm.Model.Segments.segInit_frame c.s c.p c.bs cc).1.2

omit [Kraken.Labels] in
/-- **Segment `cc`'s start's pages** are the run's. -/
theorem x0_pages (cc : Nat) : (c.x0 cc).1.1.pages = c.s.1.pages := by
  have := congrArg Mem.pages (x0_off (c := c) cc)
  exact this

omit [Kraken.Labels] in
/-- **Segment `cc`'s start's g-power table** is the run's. -/
theorem x0_g (cc : Nat) : (c.x0 cc).1.1.g = c.s.1.g := by
  have := congrArg Mem.g (x0_off (c := c) cc)
  exact this

/-- **A cell segment `cc` does not own is the run's** at its start: its predicted arguments at or
above `LOW` are in its first frame, which it owns. -/
theorem x0_cells_off (he : c.Entry) {cc : Nat} (hcc : cc + 1 < c.bs.length) {k : Nat}
    (hk : segOwn (seg0 c.s c.p c.bs cc) k = false) : (c.x0 cc).1.1.cells k = c.s.1.cells k := by
  refine (ProverAsm.Model.Segments.segInit_frame c.s c.p c.bs cc).1.1 k fun h ↦ ?_
  rcases h with h | ⟨hl, hm⟩
  · have h' : segOwn (seg0 c.s c.p c.bs cc) k = true := h
    rw [hk] at h'; cases h'
  · simp only [predArgs, List.map_map, List.mem_map, Function.comp_def] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have hoff := he.offs a ha
    have hlt := he.incr cc (cc + 1) (by omega) hcc
    have h2 := he.two cc (by omega)
    have hm : (c.bs.getD cc 0 - 2 + 1) * c.p.stride ≤ (c.bs.getD (cc + 1) 0 - 2) * c.p.stride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    have : segOwn (seg0 c.s c.p c.bs cc) ((c.p.start (c.bs.getD cc 0)).fp + a.1) = true := by
      simp only [SegRun.segOwn, seg0, segInit, ProverAsm.Model.Segments.inRange, Prediction.start,
        Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      left
      refine ⟨Nat.max_le.mpr ⟨by omega, hl⟩, Nat.lt_of_lt_of_le (m := c.p.at2.fp +
        (c.bs.getD (cc + 1) 0 - 2) * c.p.stride) (by omega) (Nat.le_max_left _ _)⟩
    rw [hk] at this; cases this

omit [Kraken.Labels] in
/-- **Segment `cc`'s start's streams**: as many as the worker copies. -/
theorem x0_streams_size (cc : Nat) : (c.x0 cc).2.1.streams.size = c.ns := by
  simp [Call.x0, ProverAsm.Model.Segments.segMachine, segInit, Prediction.start, Call.ns, Call.nn, Array.size_zipWith,
    List.length_zipWith]

/-- **Stream `i` of segment `cc`'s start**: the run's, its cursor `start(a)`'s. -/
theorem x0_stream (he : c.Entry) {cc : Nat} (hcc : cc < c.bs.length) {i : Nat}
    (hi : i < (c.x0 cc).2.1.streams.size) :
    ∃ hs : i < c.s.2.1.streams.size, (c.x0 cc).2.1.streams[i] =
      { c.s.2.1.streams[i] with next := (curAt c (c.ka cc) i).toNat } := by
  have hi' : i < c.ns := by rw [← x0_streams_size cc]; exact hi
  have h1 : i < c.p.at2.cursors.length := by simp only [Call.ns, Call.nn] at hi'; omega
  have h2 : i < c.p.dcur.length := by simp only [Call.ns, Call.nn] at hi'; omega
  refine ⟨by simp only [Call.ns] at hi'; omega, ?_⟩
  have hx : c.p.at2.cursors[i] + (c.ka cc - 2) * c.p.dcur[i] < 2 ^ 64 :=
    he.cursorsFit cc hcc _ (by
      simp only [Prediction.start, List.mem_iff_getElem, List.length_zipWith, List.getElem_zipWith]
      exact ⟨i, by omega, rfl⟩)
  simp only [Call.x0, ProverAsm.Model.Segments.segMachine, segInit, Array.getElem_zipWith, List.getElem_toArray, List.getElem_zipWith,
    Prediction.start]
  congr 1
  simp only [curAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt hx).symm

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
