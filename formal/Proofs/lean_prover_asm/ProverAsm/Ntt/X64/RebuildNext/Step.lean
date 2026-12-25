module

public import ProverAsm.Ntt.X64.RebuildNext.Inv

/-!
# `next`, x86v3clmul: a pass of a copy loop

`copy_step`: from a copy loop's head (`Pc`), a pass that masks `kA` words of the run into the
block reaches the head of the next pass (of `kB` words), the index `kA` larger. The leaf's writes
of the chunk are checked by `chunkOk` (a `decide`).
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext ProverAsm.Model.Ntt

@[expose] public section

/-- The leaf writes `n` words of the block's chunk (region 7): word `t` the run's word `t`
(region 6) and the mask (ghost 36), in either order. -/
def chunkOk (ws : List Write) (n : Nat) (comm : Bool) : Bool :=
  (List.range n).all fun t => (List.range 8).all fun j =>
    findWrite 7 (8 * t + j) ws == some (if comm then .bin .and .W64 (.var 36) (.load 6 (8 * t) 8)
      else .bin .and .W64 (.load 6 (8 * t) 8) (.var 36), j)

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

theorem toNat_off {b : BitVec 64} {o n : Nat} (hnw : NoWrap b n) (ho : o < n) :
    (off b o).toNat = b.toNat + o := by
  unfold NoWrap at hnw
  exact toNat_add_ofNat _ _ (by omega)

/-- A word of the run, from the entry. -/
theorem rest_word {c : Call} [Kraken.Labels] (he : Entry c) {j : Nat} (hj : j < c.len) :
    UsizeAt c.m0.dmem (off c.x.ptr (8 * j)) (c.x.rest.getD j 0) := by
  have := he.iter.2.2.2.2.2.2 j hj
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The masked word. -/
theorem and_mask (v g : Nat) (hv : v < 2 ^ 64) (hg : g < 64) :
    (BitVec.ofNat 64 v &&& BitVec.ofNat 64 (2 ^ g - 1)).toNat = v % 2 ^ g := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by decide) hg; omega),
    Nat.and_two_pow_sub_one_eq_mod]


theorem lookup_none {l : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ l, q.1 ≠ j) : l.lookup j = none := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    have ha : a ≠ j := h (a, b) List.mem_cons_self
    simp only [List.lookup_cons]
    rw [show (j == a) = false from by simpa using fun h' => ha h'.symm]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem lookup_append_none {l1 l2 : List (Nat × Sym)} {j : Nat} (h : l1.lookup j = none) :
    (l1 ++ l2).lookup j = l2.lookup j := by
  induction l1 with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    simp only [List.lookup_cons, List.cons_append] at h ⊢
    cases hja : (j == a)
    · rw [hja] at h
      simp only at h ⊢
      exact ih h
    · rw [hja] at h
      cases h

section
variable [Host] {k : Nat}

/-- The bytes of the block, the run's chunk and the regions of the copy cuts at their places. -/
theorem copy_bases {c : Call} {A : Cut2} {w : Nat}
    (hArs : A.rs = allocRs ++ [(38, w), (39, w)]) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st) (hlab : A.labels = [(gotLabel "malloc", 3)]) :
    g 17 = c.base ∧ g 5 = c.out ∧ g 4 = c.it ∧ g 18 = gotAddr "malloc" := by
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rsi, ?_⟩
  have := hA.m.labels (gotLabel "malloc") 3 (by simp [Cut2.S, init, hlab])
  rw [Env.base_eq (b := g 18) (n := 8) (by rw [regions_copy hArs]; rfl)] at this
  exact this

end

/-! ## Geometry -/

theorem not_inRange_of_apart {b b2 : BitVec 64} {n n2 m i : Nat} (hap : Apart b n b2 n2)
    (hnw : NoWrap b n) (hnw2 : NoWrap b2 n2) (hm : m ≤ n2) (hi : i < n) :
    ¬InRange b2 m (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw hnw2
  unfold Apart at hap
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem inRange_sub {b : BitVec 64} {n o m i : Nat} (ho : o + m ≤ n) (hi : i < m) :
    InRange b n (off b o + BitVec.ofNat 64 i) := by
  rw [addr_add]
  exact inRange_of_lt _ (by omega)

/-- Heapish bytes, given a block `Handed` from the entry. -/
theorem heapish_of_handed {c : Call} {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ => False) c.m0 d b n) : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

section
variable [Host] {k : Nat}

theorem regions_pre {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = allocRs ++ more)
    (g : Nat → BitVec 64) (d : MachineData) {r : Nat} (hr : r < 6) :
    (A.envAt k g d).regions[r]? =
      [(g 17, 88), (g 5, 48), (g 4, 48), (g 18, 8), (g 22, 8), (g 23, 8)][r]? := by
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [allocRs, baseRs]; omega)]
  rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl

/-- **A byte the function has not touched**: outside the frame's first 80 bytes, the iterator's
slice words, `next`, the block, the outer memory, mapped at the entry. -/
theorem keep_byte {c : Call} {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = allocRs ++ more)
    (hAd : A.dirty = allocDirty) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 frameSize (Out c) Hb A P g st) {a : BitVec 64}
    (h0 : ¬InRange (g 17) 80 a) (h2 : ¬InRange (g 4) 16 a) (h4 : ¬InRange (g 22) 8 a)
    (hH : ¬Hb g a) (hO : ¬Out c a) (hU : (c.m0.dmem.get? a).isSome) :
    st.data.dmem.get? a = c.m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rw [hAd] at h
    rcases dirty_alloc (b0 := g 17) (b2 := g 4) (b4 := g 22) (regions_pre hrs g st.data (by omega))
      (regions_pre hrs g st.data (by omega)) (regions_pre hrs g st.data (by omega)) hA.wf h with
      h | h | h
    · exact h0 h
    · exact h2 h
    · exact h4 h
  · exact hH h
  · exact hO h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hU
    cases hU

/-- **A word of a clean region** the function has not touched holds what it held at the entry. -/
theorem keep_word {c : Call} [Kraken.Labels] (he : Entry c) {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = allocRs ++ more) (hAd : A.dirty = allocDirty) {g : Nat → BitVec 64}
    {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 frameSize (Out c) Hb A P g st) (hb17 : g 17 = c.base) (hb4 : g 4 = c.it)
    (h22 : g 22 = c.x.np) {σ' : RtState}
    (hblk : Handed c.n c.σ σ' (fun _ => False) c.m0 st.data (g 30) (8 * (g 32).toNat))
    (hL : 0 < (g 32).toNat)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) (hn : 0 < n) (hfr : Apart b n c.base 88)
    (hit : Apart b n c.it 48) (hnp : Apart b n c.x.np 8) {o : Nat} (ho : o + 8 ≤ n) {v : Nat}
    (hw : UsizeAt c.m0.dmem (off b o) v) : UsizeAt st.data.dmem (off b o) v := by
  have hnw := hc.1
  unfold NoWrap at hnw
  refine ⟨hw.1, fun i hi => ?_⟩
  have hi8 : i < 8 := by simpa [len_wordBytes] using hi
  rw [← hw.2 i hi, addr_add]
  refine keep_byte hrs hAd hA ?_ ?_ ?_ ?_ (hc.2.2 _ (by omega)) (hc.2.1 _ (by omega))
  · rw [hb17]; exact not_inRange_of_apart hfr hnw he.frame_clean.1 (by omega) (by omega)
  · rw [hb4]; exact not_inRange_of_apart hit hnw he.it_clean.1 (by omega) (by omega)
  · rw [h22]; exact not_inRange_of_apart hnp hnw he.np_clean.1 (by omega) (by omega)
  · have hap := Apart.symm' (apart_of_heapish (by omega) hn (heapish_of_handed hblk) hc)
    exact not_inRange_of_apart hap hnw hblk.2.1 (Nat.le_refl _) (by omega)

end

section
variable [Kraken.Labels]

/-- The slice's chunk at byte offset `o`, of `w` bytes, is clean. -/
theorem src_clean {c : Call} (he : Entry c) {o w : Nat} (ho : o + w ≤ 8 * c.len) (hw : 0 < w) :
    Clean c (off c.x.ptr o) w :=
  he.slice_clean.sub ho hw

theorem slice_off {c : Call} (he : Entry c) :
    OffStack c.m0 c.n c.x.ptr (8 * c.len) := (he.ro (c.x.ptr, 8 * c.len) (by simp [roRegions])).1

theorem rwro_slice {c : Call} (he : Entry c) {r : BitVec 64 × Nat} (hr : r ∈ rwRegions c.m0 c.x) :
    Apart c.x.ptr (8 * c.len) r.1 r.2 :=
  Apart.symm' (he.rwro r hr (c.x.ptr, 8 * c.len) (by simp [roRegions]))

/-- A chunk of the slice is apart from a region the slice is apart from. -/
theorem src_apart {c : Call} (he : Entry c) {o w : Nat} (ho : o + w ≤ 8 * c.len) (hw : 0 < w)
    {b : BitVec 64} {n : Nat} (h : Apart c.x.ptr (8 * c.len) b n) : Apart (off c.x.ptr o) w b n := by
  have hnw := he.slice_clean.1
  unfold NoWrap at hnw
  exact Apart.sub_left h (by rw [toNat_off he.slice_clean.1 (by omega)]; omega)
    (by rw [toNat_off he.slice_clean.1 (by omega)]; omega)

/-- **The copy cuts' chunks are fresh**: the slice's chunk at `o` (region 6, read only) and the
block's at `o2` (region 7, born), `w` bytes each. -/
theorem fresh_chunks [Host] {c : Call} (he : Entry c) {B : Cut2} {w : Nat}
    (hBrs : B.rs = allocRs ++ [(38, w), (39, w)]) (hBro : B.ro = [3, 5, 6]) (hBborn : B.born = [7])
    (hw : 0 < w) {g' : Nat → BitVec 64} {d : MachineData} (hb17 : g' 17 = c.base)
    (hb5 : g' 5 = c.out) (hb4 : g' 4 = c.it) (hb18 : g' 18 = gotAddr "malloc")
    (h22 : g' 22 = c.x.np) (h23 : g' 23 = c.x.rp) (hkd : Kept c.m0.dmem d.dmem) {o : Nat}
    (h38 : g' 38 = off c.x.ptr o) (ho : o + w ≤ 8 * c.len) {σ' : RtState} {blk : BitVec 64}
    {Lb o2 : Nat} (hblk : Handed c.n c.σ σ' (fun _ => False) c.m0 d blk Lb)
    (h39 : g' 39 = off blk o2) (ho2 : o2 + w ≤ Lb) : Fresh2 c.m0 d (Out c) B g' 6 := by
  have hreg : B.regions g' = [(c.base, 88), (c.out, 48), (c.it, 48), (gotAddr "malloc", 8),
      (c.x.np, 8), (c.x.rp, 8), (off c.x.ptr o, w), (off blk o2, w)] := by
    simp [Cut.regions, hBrs, allocRs, baseRs, hb17, hb5, hb4, hb18, h22, h23, h38, h39]
  have hsc := src_clean he ho hw
  have hbnw := hblk.2.1
  unfold NoWrap at hbnw
  have hdnw : NoWrap (off blk o2) w := by
    unfold NoWrap
    rw [toNat_off hblk.2.1 (by omega)]
    omega
  have hdh : ∀ i < w, Heapish c (off blk o2 + BitVec.ofNat 64 i) := fun i hi => by
    rw [addr_add]; exact heapish_of_handed hblk _ (by omega)
  have hdap : ∀ b2 n2, 0 < n2 → Clean c b2 n2 → Apart (off blk o2) w b2 n2 :=
    fun _ _ hn2 hc => apart_of_heapish hw hn2 hdh hc
  intro r hr b n hb
  rw [hreg] at hb
  match r, hr, hb with
  | 6, _, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    refine ⟨fun i hi => hkd _ (hsc.2.1 i hi), hsc.1, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ => hsc.2.2, fun h => by simp [hBborn] at h⟩
    rw [hreg] at hb2
    match r2, hb2 with
    | 0, hb2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact src_apart he ho hw (he.apart_frame (slice_off he))
    | 1, hb2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact src_apart he ho hw (rwro_slice he (r := (c.out, 48)) (by simp [rwRegions]))
    | 2, hb2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact src_apart he ho hw (rwro_slice he (r := (c.it, 48)) (by simp [rwRegions]))
    | 3, _ => simp [hBro] at hro
    | 4, hb2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact src_apart he ho hw (rwro_slice he (r := (c.x.np, 8)) (by simp [rwRegions]))
    | 5, _ => simp [hBro] at hro
    | 6, _ => exact absurd rfl hne
    | 7, hb2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact Apart.symm' (hdap _ _ hw hsc)
  | 7, _, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    refine ⟨fun i hi => by rw [addr_add]; exact hblk.1 _ (by omega), hdnw,
      fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by simp [hBborn]) h, fun _ i hi => ?_⟩
    · rw [hreg] at hb2
      match r2, hb2 with
      | 0, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ (by decide) he.frame_clean
      | 1, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ (by decide) he.out_clean
      | 2, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ (by decide) he.it_clean
      | 3, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ (by decide) he.got_clean
      | 4, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ (by decide) he.np_clean
      | 5, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ (by decide) he.rp_clean
      | 6, hb2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hdap _ _ hw hsc
      | 7, _ => exact absurd rfl hne
    · rcases hdh i hi with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  | r + 8, _, hb => cases hb

end

theorem off_mul {b : BitVec 64} {n : Nat} : b + BitVec.ofNat 64 n * 8#64 = off b (8 * n) := by
  show b + _ = b + _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat}

/-- The ghosts the copy edges give: `σChunks i'` after edits of ghost 40 only. -/
theorem gOf_chunks {ex : List (Nat × Sym)} (hex : ex.all (fun q => q.1 == 40) = true) (i' : Sym)
    (env : Env) :
    gOf (ex ++ σChunks i') env 37 = i'.eval env ∧
    gOf (ex ++ σChunks i') env 38 = env.vars 19 + i'.eval env * 8#64 ∧
    gOf (ex ++ σChunks i') env 39 = env.vars 30 + i'.eval env * 8#64 ∧
    ∀ j, j ≠ 37 → j ≠ 38 → j ≠ 39 → j ≠ 40 → gOf (ex ++ σChunks i') env j = env.vars j := by
  have hn : ∀ j, j ≠ 40 → ex.lookup j = none := fun j hj => lookup_none fun q hq h => by
    have := List.all_eq_true.mp hex q hq
    simp only [beq_iff_eq] at this
    exact hj (h ▸ this)
  refine ⟨?_, ?_, ?_, fun j h1 h2 h3 h4 => ?_⟩
  · simp only [gOf, sv, lookup_append_none (hn 37 (by decide)), σChunks, List.lookup_cons]
    rfl
  · simp only [gOf, sv, lookup_append_none (hn 38 (by decide)), σChunks, List.lookup_cons]
    simp [eval_mkAdd64, BinOp.apply, Sym.eval]
  · simp only [gOf, sv, lookup_append_none (hn 39 (by decide)), σChunks, List.lookup_cons]
    simp [eval_mkAdd64, BinOp.apply, Sym.eval]
  · simp only [gOf, sv, lookup_append_none (hn j h4), σChunks, List.lookup_cons,
      beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
    rfl

/-- A masked word of the chunk the leaf wrote. -/
theorem chunk_word {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {w : Nat}
    {b39 : BitVec 64} (h7 : env.regions[7]? = some (b39, 8 * w)) {comm : Bool}
    (hfw : chunkOk S.mem w comm = true) {t : Nat} (ht : t < w) :
    ∀ i < 8, m.dmem.get? (off b39 (8 * t) + BitVec.ofNat 64 i) =
      some (byteOf (env.load 6 (8 * t) 8 &&& env.vars 36) i) := fun i hi => by
  rw [addr_add, hm.mem 7 b39 (8 * w) h7 _ (by omega)]
  have := List.all_eq_true.mp (List.all_eq_true.mp hfw t (List.mem_range.mpr ht)) i
    (List.mem_range.mpr hi)
  rw [beq_iff_eq] at this
  unfold memByte
  rw [this]
  cases comm <;> simp [Sym.eval, BinOp.apply, BitVec.and_comm]

/-- **The block's words after a pass**: those before the index kept (the leaf's writes `R` miss
them), the chunk's the run's masked. -/
theorem block_words {c : Call} (he : Entry c) {A : Cut2} {kA : Nat}
    (hArs : A.rs = allocRs ++ [(38, 8 * kA), (39, 8 * kA)])
    (hAd : A.dirty = allocDirty) (hAlab : A.labels = [(gotLabel "malloc", 3)])
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb A (Pc c) g st)
    {S : SState} {m' : MachineData} (hm : Match (A.envAt k g st.data) S m')
    {R : BitVec 64 → Prop} (hso : SameOutside st.data.dmem m'.dmem R)
    (hR : ∀ j < (g 37).toNat, ∀ i < 8, ¬R (off (g 30) (8 * j) + BitVec.ofNat 64 i))
    (hroom : (g 37).toNat + kA ≤ (g 32).toNat) {comm : Bool}
    (hfw : chunkOk S.mem kA comm = true) :
    ∀ j < (g 37).toNat + kA, UsizeAt m'.dmem (off (g 30) (8 * j)) (c.x.rest.getD j 0 % 2 ^ c.g) := by
  obtain ⟨hpa, ⟨σ', hrt⟩, h36, hidx, h38, h39, hdone⟩ := hA.p
  obtain ⟨hb17, -, hb4, -⟩ := copy_bases hArs hA hAlab
  have hL := hpa.Llen
  have h7 : (A.envAt k g st.data).regions[7]? = some (g 39, 8 * kA) := by
    rw [regions_copy hArs]; rfl
  have h6 : (A.envAt k g st.data).regions[6]? = some (g 38, 8 * kA) := by
    rw [regions_copy hArs]; rfl
  intro j hj
  by_cases hjl : j < (g 37).toNat
  · exact UsizeAt.keep (hdone j hjl) hso fun i hi => hR j hjl i (by simpa [len_wordBytes] using hi)
  · obtain ⟨t, rfl⟩ : ∃ t, j = (g 37).toNat + t := ⟨j - (g 37).toNat, by omega⟩
    have ht : t < kA := by omega
    have hw := chunk_word hm h7 hfw ht
    have e : ∀ b : BitVec 64, off (off b (8 * (g 37).toNat)) (8 * t) = off b (8 * ((g 37).toNat + t)) :=
      fun b => by simp only [off]; rw [addr_add, Nat.mul_add]
    rw [h39, e] at hw
    have hu := usize_of_bytes hw
    have hr := rest_word he (j := (g 37).toNat + t) (by omega)
    have hload : (A.envAt k g st.data).load 6 (8 * t) 8 =
        BitVec.ofNat 64 (c.x.rest.getD ((g 37).toNat + t) 0) := by
      apply usize_load
      rw [Env.base_eq h6, h38]
      change UsizeAt _ (off (off c.x.ptr (8 * (g 37).toNat)) (8 * t)) _
      rw [e]
      exact keep_word he (more := [(38, 8 * kA), (39, 8 * kA)]) hArs hAd hA hb17 hb4 hpa.g22
        hrt.handed (by have := hpa.L1; omega) he.slice_clean (by have := hpa.L1; omega)
        (he.apart_frame (slice_off he))
        (rwro_slice he (r := (c.it, 48)) (by simp [rwRegions]))
        (rwro_slice he (r := (c.x.np, 8)) (by simp [rwRegions])) (by omega) hr
    rw [hload] at hu
    have hv : (BitVec.ofNat 64 (c.x.rest.getD ((g 37).toNat + t) 0) &&& g 36).toNat =
        c.x.rest.getD ((g 37).toNat + t) 0 % 2 ^ c.g := by
      rw [h36]
      exact and_mask _ _ hr.1 he.g64
    rw [← hv]
    exact hu

/-- **A pass of a copy loop**: from the head of a loop of `kA`-word chunks, the leaf that masks
the chunk into the block and moves the index on reaches the head of a loop of `kB`-word chunks
(the same loop or the next one) with the index `kA` larger. -/
theorem copy_step {c : Call} (he : Entry c) {A B : Cut2} {kA kB : Nat}
    (hkA : 0 < kA) (hkB : 0 < kB)
    (hArs : A.rs = allocRs ++ [(38, 8 * kA), (39, 8 * kA)])
    (hBrs : B.rs = allocRs ++ [(38, 8 * kB), (39, 8 * kB)])
    (hAd : A.dirty = allocDirty) (hAlab : A.labels = [(gotLabel "malloc", 3)])
    (hBal : B.aliases = [(idx8 19, 6, 0), (idx8 30, 7, 0)]) (hBbd : B.bounds = [])
    (hBborn : B.born = [7]) (hBro : B.ro = [3, 5, 6])
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb A (Pc c) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {i' : Sym} {ex : List (Nat × Sym)}
    (hex : ex.all (fun q => q.1 == 40) = true)
    (hok : edgeOk2 (ex ++ σChunks i') A B 6 S [(7, 0, 8 * kA)] = true)
    (hcovd : A.dirty.all (covered (ex ++ σChunks i') [] A B) = true)
    (hi' : (i'.eval (A.envAt k g st.data)).toNat = (g 37).toNat + kA)
    (hroom : (g 37).toNat + kA + kB ≤ (g 32).toNat) {comm : Bool}
    (hfw : chunkOk S.mem kA comm = true) :
    At2 k c.m0 frameSize (Out c) Hb B (Pc c) (gOf (ex ++ σChunks i') (A.envAt k g st.data)) st' := by
  obtain ⟨hpa, ⟨σ', hrt⟩, h36, hidx, h38, h39, hdone⟩ := hA.p
  obtain ⟨hb17, hb5, hb4, hb18⟩ := copy_bases hArs hA hAlab
  have hL := hpa.Llen
  have hlen : c.len < 2 ^ 64 := he.iter.2.1.1
  have hsnw := he.slice_clean.1
  unfold NoWrap at hsnw
  have hbnw := hrt.handed.2.1
  unfold NoWrap at hbnw
  obtain ⟨e37, e38, e39, ekeep⟩ := gOf_chunks hex i' (A.envAt k g st.data)
  have hiv : i'.eval (A.envAt k g st.data) = BitVec.ofNat 64 ((g 37).toNat + kA) := by
    apply BitVec.eq_of_toNat_eq
    rw [hi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hk : ∀ j, j ≠ 37 → j ≠ 38 → j ≠ 39 → j ≠ 40 →
      gOf (ex ++ σChunks i') (A.envAt k g st.data) j = g j := ekeep
  rw [hiv] at e37 e38 e39
  have f37 : (gOf (ex ++ σChunks i') (A.envAt k g st.data) 37).toNat = (g 37).toNat + kA := by
    rw [e37, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have f38 : gOf (ex ++ σChunks i') (A.envAt k g st.data) 38 =
      off c.x.ptr (8 * ((g 37).toNat + kA)) := by
    rw [e38, off_mul]
    show off (g 19) _ = _
    rw [hpa.g19]
  have f39 : gOf (ex ++ σChunks i') (A.envAt k g st.data) 39 =
      off (g 30) (8 * ((g 37).toNat + kA)) := by
    rw [e39, off_mul]
    rfl
  -- the edge's writes: the chunk
  have hlim : writesWithin S [(7, 0, 8 * kA)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hso := hm.sameOutside_within hA.wf hlim
  have h7 : (A.envAt k g st.data).regions[7]? = some (g 39, 8 * kA) := by
    rw [regions_copy hArs]; rfl
  have h6 : (A.envAt k g st.data).regions[6]? = some (g 38, 8 * kA) := by
    rw [regions_copy hArs]; rfl
  -- a byte of the chunk is in the block
  have hin : ∀ a : BitVec 64, (∃ p ∈ [(7, 0, 8 * kA)], ∃ b sz, (A.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      (g 30).toNat + 8 * (g 37).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 8 * ((g 37).toNat + kA) := by
    intro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rw [h7] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [h39, toNat_off hrt.handed.2.1 (by omega)] at h1 h2
    simp only at h1 h2
    omega
  have hkd : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hblk' : Handed c.n c.σ σ' (fun _ => False) c.m0 st'.data (g 30) (8 * (g 32).toNat) :=
    ⟨fun i hi => hm.kept_ro hA.wf _ (hrt.handed.1 i hi), hrt.handed.2⟩
  have hsk : ∀ j, j < 37 ∨ 40 < j → gOf (ex ++ σChunks i') (A.envAt k g st.data) j = g j :=
    fun j hj => hk j (by omega) (by omega) (by omega) (by omega)
  refine hA.next hm hpc hok ?_ ?_ ?_ ?_ ?_
  · -- the chunks are fresh
    refine fresh_chunks he hBrs hBro hBborn (by omega) ((hsk 17 (by decide)).trans hb17)
      ((hsk 5 (by decide)).trans hb5) ((hsk 4 (by decide)).trans hb4)
      ((hsk 18 (by decide)).trans hb18) ((hsk 22 (by decide)).trans hpa.g22)
      ((hsk 23 (by decide)).trans hpa.g23) hkd f38 (by omega) (blk := g 30)
      (Lb := 8 * (g 32).toNat) hblk' f39 (by omega)
  · -- the aliases
    intro q hq
    rw [hBal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb6 : (B.envAt k (gOf (ex ++ σChunks i') (A.envAt k g st.data)) st'.data).base 6 =
        gOf (ex ++ σChunks i') (A.envAt k g st.data) 38 :=
      Env.base_eq (n := 8 * kB) (by show (B.regions _)[6]? = _; simp [Cut.regions, hBrs, allocRs, baseRs])
    have hb7 : (B.envAt k (gOf (ex ++ σChunks i') (A.envAt k g st.data)) st'.data).base 7 =
        gOf (ex ++ σChunks i') (A.envAt k g st.data) 39 :=
      Env.base_eq (n := 8 * kB) (by show (B.regions _)[7]? = _; simp [Cut.regions, hBrs, allocRs, baseRs])
    rcases hq with rfl | rfl
    · rw [hb6, f38]
      simp only [idx8, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show gOf _ _ 19 + gOf _ _ 37 * _ = _
      rw [hsk 19 (by decide), e37, off_mul, hpa.g19, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    · rw [hb7, f39]
      simp only [idx8, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show gOf _ _ 30 + gOf _ _ 37 * _ = _
      rw [hsk 30 (by decide), e37, off_mul, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
  · intro q hq
    rw [hBbd] at hq
    cases hq
  · -- the dirty bytes and the block
    intro a h
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (fun _ _ => rfl) hcovd h)
      · have := hin a h
        refine .inr ?_
        show InRange (gOf _ _ 30) (8 * (gOf _ _ 32).toNat) a
        rw [hsk 30 (by decide),
          hsk 32 (by decide), inRange_iff (by omega)]
        omega
    · refine .inr ?_
      show InRange (gOf _ _ 30) (8 * (gOf _ _ 32).toNat) a
      rw [hsk 30 (by decide),
        hsk 32 (by decide)]
      exact h
  · -- the invariant
    have r30 := hsk 30 (by decide)
    have r32 := hsk 32 (by decide)
    have hnot : ∀ a, ¬(g 30).toNat + 8 * (g 37).toNat ≤ a.toNat ∨
        ¬a.toNat < (g 30).toNat + 8 * ((g 37).toNat + kA) → st'.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha => hso a fun h => by have := hin a h; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨σ', ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r32]; exact hpa.L1
    · rw [r32]; exact hpa.Llen
    · rw [r32]; exact hpa.run
    · rw [hsk 19 (by decide)]; exact hpa.g19
    · rw [hsk 22 (by decide)]; exact hpa.g22
    · rw [hsk 23 (by decide)]; exact hpa.g23
    · rw [hsk 28 (by decide)]; exact hpa.g28
    · rw [hsk 33 (by decide)]; exact hpa.g33
    · rw [hsk 34 (by decide), r32]; exact hpa.g34
    · rw [hsk 35 (by decide)]; exact hpa.g35
    · rw [hsk 42 (by decide), r32]; exact hpa.g42
    · rw [hsk 43 (by decide), r32]; exact hpa.g43
    · rw [r30, r32]
      refine ⟨c.rt.inv_frame σ' _ _ hrt.inv fun p hp => hnot p ?_, hrt.la, hrt.own, hrt.live, hblk'⟩
      refine Classical.byContradiction fun hc => ?_
      simp only [not_or, not_not] at hc
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 30) (a := p) (n := 8 * (g 32).toNat)
        (by omega) (by omega)
      exact (hrt.handed.2.2 i hi).2.1 hp
    · rw [hsk 36 (by decide)]; exact h36
    · rw [f37, r32]; omega
    · rw [f38, f37]
    · rw [f39, f37, r30]
    · rw [f37, r30]
      exact block_words he hArs hAd hAlab hA hm hso (fun j hj i hi h => by
        have := hin _ h
        rw [addr_add, toNat_add_ofNat _ _ (by omega)] at this
        omega) (by omega) hfw

end

/-! ## The exit -/

/-- The result's writes at the copy loops' exit leaves: `next` (ghost 35), `next + L` (34), the
key `run[0] >> g` (28, 33), `L` (32), the block (30), `L`. -/
def outOk (ws : List Write) : Bool :=
  [(0, Sym.var 35), (8, .var 34), (16, .bin .shr .W64 (.var 28) (.var 33)), (24, .var 32),
    (32, .var 30), (40, .var 32)].all fun q => (List.range 8).all fun j =>
      findWrite 1 (q.1 + j) ws == some (q.2, j)

/-- **`next`'s return**, as `SpecOrStop` states it. -/
def Done [Host] (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    NextPost c.rt c.S c.σ c.x c.g c.next c.m0 st.data

/-- A word the leaf wrote. -/
theorem written_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) {o : Nat}
    (ho : o + 8 ≤ n) {v : Sym} (hw : ∀ j < 8, findWrite r (o + j) S.mem = some (v, j)) :
    UsizeAt m.dmem (off b o) (v.eval env).toNat :=
  usize_of_bytes fun i hi => by
    rw [addr_add, hm.mem r b n hr _ (by omega)]
    unfold memByte
    rw [hw i hi]

/-- A word the cut knows. -/
theorem known_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o : Nat} {v : Sym} (hw : ⟨r, o, 8, v⟩ ∈ S.known) {b : BitVec 64} {n : Nat}
    (hr : env.regions[r]? = some (b, n)) : UsizeAt env.mem0 (off b o) (v.eval env).toNat :=
  usize_of_bytes fun i hi => by
    have := hm.known _ hw i hi
    rwa [Env.base_eq hr, ← addr_add] at this

/-- The frame's first 80 bytes are on `next`'s stack. -/
theorem Entry.frame_scratch [Kraken.Labels] {c : Call} (he : Entry c) {a : BitVec 64}
    (h : InRange c.base 80 a) : scratch c.m0 c.n a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 80 + c.S := rfl
  unfold scratch
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

/-- The outer memory is the runtime's or on `next`'s stack. -/
theorem Entry.out_scratch [Kraken.Labels] {c : Call} (he : Entry c) {a : BitVec 64}
    (h : Out c a) : c.σ.own a ∨ scratch c.m0 c.n a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    have hS : c.n = 80 + c.S := rfl
    unfold scratch
    rw [inRange_iff (by rw [h3]; omega), h3] at h
    rw [inRange_iff (by rw [h3]; omega), h3]
    omega

/-- A clean byte is not heapish. -/
theorem Clean.not_heapish {c : Call} {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat}
    (hi : i < n) : ¬Heapish c (b + BitVec.ofNat 64 i) := fun h => by
  rcases h with h | h
  · exact hc.2.2 i hi (.inl h)
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A byte in a clean region is not heapish. -/
theorem Clean.not_heapish' {c : Call} {b : BitVec 64} {n : Nat} (hc : Clean c b n) {a : BitVec 64}
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) : ¬Heapish c a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact hc.not_heapish hi


section
variable [Host] {k : Nat}

/-- **A copy loop's exit leaf**: the last chunk masked into the block, the result written, the
return: `NextPost`'s `Some`. -/
theorem copy_exit {c : Call} (he : Entry c) {A : Cut2} {kA : Nat} (hkA : 0 < kA)
    (hArs : A.rs = allocRs ++ [(38, 8 * kA), (39, 8 * kA)])
    (hAd : A.dirty = allocDirty) (hAlab : A.labels = [(gotLabel "malloc", 3)])
    (hAw : ∀ w ∈ itWords, w ∈ A.words)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb A (Pc c) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data)))
    (hok : exitOk frameSize A.toCut S a [(7, 0, 8 * kA), (1, 0, 48)] = true)
    (hlast : (g 37).toNat + kA = (g 32).toNat) {comm : Bool}
    (hfw : chunkOk S.mem kA comm = true) (hout : outOk S.mem = true) : Done c st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  obtain ⟨hpa, ⟨σ', hrt⟩, h36, hidx, h38, h39, hdone⟩ := hA.p
  obtain ⟨hb17, hb5, hb4, -⟩ := copy_bases hArs hA hAlab
  have hL := hpa.Llen
  have hL1 := hpa.L1
  have hbnw := hrt.handed.2.1
  unfold NoWrap at hbnw
  have hlim : writesWithin S [(7, 0, 8 * kA), (1, 0, 48)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hA.wf hlim
  have h7 : (A.envAt k g st.data).regions[7]? = some (g 39, 8 * kA) := by
    rw [regions_copy hArs]; rfl
  have hr1 : (A.envAt k g st.data).regions[1]? = some (c.out, 48) := by
    rw [regions_copy hArs, hb5]; rfl
  have hr2 : (A.envAt k g st.data).regions[2]? = some (c.it, 48) := by
    rw [regions_copy hArs, hb4]; rfl
  have hr4 : (A.envAt k g st.data).regions[4]? = some (c.x.np, 8) := by
    rw [regions_copy hArs, hpa.g22]; rfl
  have hoc := he.out_clean
  have hocnw := hoc.1
  unfold NoWrap at hocnw
  -- the leaf's writes: the chunk, in the block, and the result
  have hin : ∀ a : BitVec 64, (∃ p ∈ [(7, 0, 8 * kA), (1, 0, 48)], ∃ b sz,
      (A.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      ((g 30).toNat + 8 * (g 37).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 8 * (g 32).toNat) ∨
        (c.out.toNat ≤ a.toNat ∧ a.toNat < c.out.toNat + 48) := by
    intro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [h7] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [h39, toNat_off hrt.handed.2.1 (by omega)] at h1 h2
      simp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
    · rw [hr1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at h1 h2
      exact .inr ⟨by omega, by omega⟩
  have hblkH := heapish_of_handed hrt.handed
  have hblk : ∀ a : BitVec 64, (g 30).toNat ≤ a.toNat → a.toNat < (g 30).toNat + 8 * (g 32).toNat →
      Heapish c a := fun a h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact hblkH i hi
  -- a word of a clean region apart from the block and the result is kept
  have hkeep : ∀ {b : BitVec 64} {n : Nat}, Clean c b n → 0 < n → Apart b n c.out 48 →
      ∀ {o : Nat}, o + 8 ≤ n → ∀ {v : Nat}, UsizeAt st.data.dmem (off b o) v →
        UsizeAt st'.data.dmem (off b o) v := fun {b n} hc hn hap {o} ho {v} hw => by
    have hnw := hc.1
    unfold NoWrap at hnw
    unfold Apart at hap
    refine UsizeAt.keep hw hso fun i hi h => ?_
    have hi8 : i < 8 := by simpa [len_wordBytes] using hi
    have ha : (off b o + BitVec.ofNat 64 i).toNat = b.toNat + o + i := by
      rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    rcases hin _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hc.not_heapish' (by omega) (by omega) (hblk _ (by omega) h2)
    · omega
  have hrwp := he.rw.2
  simp only [rwRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hrwp
  obtain ⟨⟨hoi, hon⟩, hin2⟩ := hrwp
  -- the run
  obtain ⟨q, run', hqr⟩ : ∃ q run', c.x.rest.take (g 32).toNat = q :: run' := by
    cases h : c.x.rest.take (g 32).toNat with
    | nil =>
      rcases List.take_eq_nil_iff.mp h with h | h
      · omega
      · simp only [Call.len, h, List.length_nil] at hL; omega
    | cons q run' => exact ⟨q, run', rfl⟩
  have hlenr : run'.length + 1 = (g 32).toNat := by
    have := congrArg List.length hqr
    simp only [List.length_take, List.length_cons] at this
    simp only [Call.len] at hL
    omega
  have hget : ∀ j (h : j < run'.length + 1), (q :: run')[j] = c.x.rest.getD j 0 := fun j h => by
    have : (c.x.rest.take (g 32).toNat)[j]? = (q :: run')[j]? := by rw [hqr]
    rw [List.getElem?_take_of_lt (by omega)] at this
    rw [List.getD_eq_getElem?_getD, this, List.getElem?_eq_getElem h, Option.getD_some]
  have hq : q = c.x.rest.getD 0 0 := by have := hget 0 (by omega); simpa using this
  have hrun : firstRun c.g c.x.rest = q :: run' := hpa.run.trans hqr
  have hnext : c.next < 2 ^ 64 := he.np.1
  refine ⟨e1, e2, σ', ⟨e3, ?_, hrt.la, ?_, fun p hp => ?_⟩, ?_⟩
  · -- the invariant: the runtime's bytes kept
    refine c.rt.inv_frame σ' _ _ hrt.inv fun p hp => hso p fun h => ?_
    rcases hin p h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 30) (a := p) (n := 8 * (g 32).toNat)
        (by omega) (by omega)
      exact (hrt.handed.2.2 i hi).2.1 hp
    · exact hoc.not_heapish' h1 h2 (hrt.own p hp)
  · -- the frame
    refine e4.mono fun p h => ?_
    rcases h with h | h | h | h
    · rcases inLim_append.mp h with h | h
      · rw [hAd] at h
        rcases dirty_alloc (b0 := g 17) (b2 := g 4) (b4 := g 22)
          (regions_pre hArs g st.data (by omega)) (regions_pre hArs g st.data (by omega))
          (regions_pre hArs g st.data (by omega)) hA.wf h with h | h | h
        · rw [hb17] at h; exact .inr (.inl (he.frame_scratch h))
        · rw [hb4] at h; exact .inr (.inr (.inl (.inr (.inl h))))
        · rw [hpa.g22] at h; exact .inr (.inr (.inl (.inr (.inr h))))
      · rcases hin p h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hblk p (by omega) h2 with h | h
          · exact .inl h
          · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (.inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩))))
    · rcases hblk p ((inRange_iff (by omega)).mp h).1 ((inRange_iff (by omega)).mp h).2 with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · rcases he.out_scratch h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · -- what the runtime owns
    rcases hrt.own p hp with h | h
    · exact .inl h
    · exact .inr (.inl h)
  -- the result
  rw [hrun]
  have hbw := block_words he hArs hAd hAlab hA hm hso (fun j hj i hi h => by
    rcases hin _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [addr_add, toNat_add_ofNat _ _ (by omega)] at h1
      omega
    · exact hoc.not_heapish' h1 h2 (by rw [addr_add]; exact hblkH _ (by omega)))
    (by omega) hfw
  have hw : ∀ o v, (o, v) ∈ [(0, Sym.var 35), (8, .var 34), (16, .bin .shr .W64 (.var 28) (.var 33)),
      (24, .var 32), (32, .var 30), (40, .var 32)] → o + 8 ≤ 48 →
      UsizeAt st'.data.dmem (off c.out o) (v.eval (A.envAt k g st.data)).toNat := fun o v hov ho =>
    written_word hm hr1 ho fun j hj => by
      have := List.all_eq_true.mp (List.all_eq_true.mp hout _ hov) j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp this
  have hk2 := known_word hA.m (hAw _ (by simp [itWords])) hr2 (r := 2) (o := 0) (v := .var 42)
  have hk3 := known_word hA.m (hAw _ (by simp [itWords])) hr2 (r := 2) (o := 8) (v := .var 43)
  have hk4 := known_word hA.m (hAw _ (by simp [itWords])) hr4 (r := 4) (o := 0) (v := .var 34)
  have hkit : ∀ {o v}, o + 8 ≤ 48 → UsizeAt st.data.dmem (off c.it o) v →
      UsizeAt st'.data.dmem (off c.it o) v := fun ho hw =>
    hkeep he.it_clean (by decide) (Apart.symm' hoi) ho hw
  have hknp : ∀ {v}, UsizeAt st.data.dmem (off c.x.np 0) v →
      UsizeAt st'.data.dmem (off c.x.np 0) v := fun hw =>
    hkeep he.np_clean (by decide) (Apart.symm' hon) (by decide) hw
  have hoff0 : ∀ b : BitVec 64, off b 0 = b := fun b => BitVec.add_zero b
  have hv : ∀ j, (A.envAt k g st.data).vars j = g j := fun _ => rfl
  refine ⟨g 30, ⟨fun i hi => hm.kept_ro hA.wf _ (hrt.handed.1 i (by omega)), ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlenr]; exact hrt.handed.2
  · rw [hlenr]; exact hrt.live
  · have := hw 0 (.var 35) (by simp) (by decide)
    rw [hoff0] at this
    simpa [Sym.eval, hv, hpa.g35, Nat.mod_eq_of_lt (show c.next < 18446744073709551616 from hnext)]
      using this
  · have := hw 8 (.var 34) (by simp) (by decide)
    simpa [Sym.eval, hv, hpa.g34, hlenr] using this
  · have := hw 16 (.bin .shr .W64 (.var 28) (.var 33)) (by simp) (by decide)
    have hg := he.g64
    have h28 : (g 28).toNat = q := by
      rw [hpa.g28, BitVec.toNat_ofNat, ← hq, Nat.mod_eq_of_lt]
      have := (rest_word he (j := 0) (by show 0 < c.x.rest.length; simp only [Call.len] at hL; omega)).1
      rwa [← hq] at this
    have hs : (BitVec.toNat (low .W8 (g 33)) &&& shiftMask .W64) = c.g := by
      rw [hpa.g33]
      simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, shiftMask]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact (Nat.and_two_pow_sub_one_eq_mod c.g 6).trans (Nat.mod_eq_of_lt hg)
    convert this using 2
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount, hv, hs]
    rw [show ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n from fun _ _ => rfl,
      BitVec.toNat_ushiftRight, h28, Nat.shiftRight_eq_div_pow]
  · have := hw 24 (.var 32) (by simp) (by decide)
    simpa [Sym.eval, hv, hlenr] using this
  · have := hw 32 (.var 30) (by simp) (by decide)
    simpa [Sym.eval, hv] using this
  · have := hw 40 (.var 32) (by simp) (by decide)
    simpa [Sym.eval, hv, hlenr] using this
  · intro j hj
    rw [hget j hj]
    exact hbw j (by omega)
  · have := hkit (o := 0) (by decide) hk2
    rw [hoff0] at this
    simpa [Sym.eval, hv, hpa.g42, hlenr] using this
  · have := hkit (o := 8) (by decide) hk3
    have hlen : c.len < 2 ^ 64 := he.iter.2.1.1
    simp only [Call.len] at hlen hL
    simpa [Call.len, Sym.eval, hv, hpa.g43, hlenr,
      Nat.mod_eq_of_lt (by omega : c.x.rest.length - (g 32).toNat < 18446744073709551616)]
      using this
  · have := hknp hk4
    rw [hoff0] at this
    simpa [Sym.eval, hv, hpa.g34, hlenr] using this

end

/-! ## From `alloc` to a copy loop -/

section
variable [Host] {k : Nat}

theorem gOf_cons_ne {j0 : Nat} {v : Sym} {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : j ≠ j0) :
    gOf ((j0, v) :: σ) env j = gOf σ env j := by
  simp only [gOf, sv, List.lookup_cons, beq_false_of_ne h]

theorem gOf_cons_eq {j0 : Nat} {v : Sym} {σ : List (Nat × Sym)} {env : Env} :
    gOf ((j0, v) :: σ) env j0 = v.eval env := by
  simp only [gOf, sv, List.lookup_cons, beq_self_eq_true]
  rfl

omit [Host] in
theorem mask_eq {g : Nat} (hg : g < 64) :
    BitVec.ofNat 64 (2 ^ g) - 1#64 = BitVec.ofNat 64 (2 ^ g - 1) := by
  have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have h2 : 2 ^ g < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hg
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod] at h2 ⊢
  omega

/-- **From `alloc` to a copy loop's head**: `malloc` handed out the block, the mask (ghost 36)
loaded from `&rows`, the index `0`, the chunks of `kB` words at the slice's and the block's
starts. -/
theorem alloc_edge {c : Call} (he : Entry c) {B : Cut2} {kB : Nat} (hkB : 0 < kB)
    (hBrs : B.rs = allocRs ++ [(38, 8 * kB), (39, 8 * kB)])
    (hBal : B.aliases = [(idx8 19, 6, 0), (idx8 30, 7, 0)]) (hBbd : B.bounds = [])
    (hBborn : B.born = [7]) (hBro : B.ro = [3, 5, 6])
    {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 frameSize (Out c) Hb alloc P g st) (hpa : Pa c g st.data)
    {σ' : RtState} (hrt : RtAfter c σ' (g 30) (g 32).toNat st.data)
    {S : SState} {st' : MachineState} (hm : Match (alloc.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {ex : List (Nat × Sym)}
    (hex : ex.all (fun q => q.1 == 40) = true)
    (hok : edgeOk2 ((36, maskSym) :: (ex ++ σChunks (.lit 0))) alloc B 6 S [] = true)
    (hcovd : alloc.dirty.all (covered ((36, maskSym) :: (ex ++ σChunks (.lit 0))) [] alloc B) = true)
    (hroom : kB ≤ (g 32).toNat) :
    At2 k c.m0 frameSize (Out c) Hb B (Pc c)
      (gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data)) st' := by
  have hArs : alloc.rs = allocRs ++ [] := (List.append_nil _).symm
  have hreg : ∀ {r : Nat}, r < 6 → (alloc.envAt k g st.data).regions[r]? =
      [(g 17, 88), (g 5, 48), (g 4, 48), (g 18, 8), (g 22, 8), (g 23, 8)][r]? :=
    fun hr => regions_pre hArs g st.data hr
  have hb17 : g 17 = c.base := hA.fixed.base_eq
  have hb5 : g 5 = c.out := hA.fixed.regs .rdi
  have hb4 : g 4 = c.it := hA.fixed.regs .rsi
  have hb18 : g 18 = gotAddr "malloc" := by
    have := hA.m.labels (gotLabel "malloc") 3 (by simp [Cut2.S, init, alloc])
    rwa [Env.base_eq (b := g 18) (n := 8) (hreg (r := 3) (by decide))] at this
  have hL := hpa.Llen
  have hL1 := hpa.L1
  have hlen : c.len < 2 ^ 64 := he.iter.2.1.1
  have hbnw := hrt.handed.2.1
  unfold NoWrap at hbnw
  obtain ⟨e37, e38, e39, ekeep⟩ := gOf_chunks hex (.lit 0) (alloc.envAt k g st.data)
  have hsk : ∀ j, j < 36 ∨ 40 < j →
      gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) j = g j :=
    fun j hj => (gOf_cons_ne (by omega)).trans (ekeep j (by omega) (by omega) (by omega) (by omega))
  have f37 : gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) 37 = 0#64 :=
    (gOf_cons_ne (by decide)).trans e37
  have f38 : gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) 38 =
      off c.x.ptr (8 * 0) := by
    rw [gOf_cons_ne (by decide), e38]
    show g 19 + BitVec.ofNat 64 0 * 8#64 = _
    rw [off_mul, hpa.g19]
  have f39 : gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) 39 =
      off (g 30) (8 * 0) := by
    rw [gOf_cons_ne (by decide), e39]
    show g 30 + BitVec.ofNat 64 0 * 8#64 = _
    rw [off_mul]
  -- the mask, from `&rows`
  have hrp : UsizeAt st.data.dmem (off c.x.rp 0) (2 ^ c.g) := by
    have hoff : off c.x.rp 0 = c.x.rp := BitVec.add_zero _
    have := keep_word he (more := []) hArs rfl hA hb17 hb4 hpa.g22 hrt.handed (by omega)
      he.rp_clean (by decide) (he.apart_frame (he.ro (c.x.rp, 8) (by simp [roRegions])).1)
      (Apart.symm' (he.rwro (c.it, 48) (by simp [rwRegions]) (c.x.rp, 8) (by simp [roRegions])))
      (Apart.symm' (he.rwro (c.x.np, 8) (by simp [rwRegions]) (c.x.rp, 8) (by simp [roRegions])))
      (o := 0) (by decide) (by rw [hoff]; exact he.rp)
    exact this
  have f36 : gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) 36 =
      BitVec.ofNat 64 (2 ^ c.g - 1) := by
    rw [gOf_cons_eq]
    have hload : (alloc.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 (2 ^ c.g) := by
      apply usize_load
      rw [Env.base_eq (hreg (r := 5) (by decide)), hpa.g23]
      exact hrp
    simp only [maskSym, Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
    exact mask_eq he.g64
  have hso := hm.sameOutside_within hA.wf (lim := []) (by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2)
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a => hso a fun ⟨_, h, _⟩ => by
    cases h
  have hkd : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hblk' : Handed c.n c.σ σ' (fun _ => False) c.m0 st'.data (g 30) (8 * (g 32).toNat) :=
    ⟨fun i hi => hm.kept_ro hA.wf _ (hrt.handed.1 i hi), hrt.handed.2⟩
  have r30 := hsk 30 (by decide)
  have r32 := hsk 32 (by decide)
  refine hA.next hm hpc hok ?_ ?_ ?_ ?_ ?_
  · refine fresh_chunks he hBrs hBro hBborn (by omega) ((hsk 17 (by decide)).trans hb17)
      ((hsk 5 (by decide)).trans hb5) ((hsk 4 (by decide)).trans hb4)
      ((hsk 18 (by decide)).trans hb18) ((hsk 22 (by decide)).trans hpa.g22)
      ((hsk 23 (by decide)).trans hpa.g23) hkd f38 (by simp only [Call.len] at hL ⊢; omega)
      (blk := g 30) (Lb := 8 * (g 32).toNat) hblk' f39 (by omega)
  · intro q hq
    rw [hBal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb6 : (B.envAt k (gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data))
        st'.data).base 6 = gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) 38 :=
      Env.base_eq (n := 8 * kB) (by show (B.regions _)[6]? = _; simp [Cut.regions, hBrs, allocRs, baseRs])
    have hb7 : (B.envAt k (gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data))
        st'.data).base 7 = gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g st.data) 39 :=
      Env.base_eq (n := 8 * kB) (by show (B.regions _)[7]? = _; simp [Cut.regions, hBrs, allocRs, baseRs])
    rcases hq with rfl | rfl
    · rw [hb6, f38]
      simp only [idx8, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show gOf _ _ 19 + gOf _ _ 37 * _ = _
      rw [hsk 19 (by decide), f37, hpa.g19, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rw [hb7, f39]
      simp only [idx8, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show gOf _ _ 30 + gOf _ _ 37 * _ = _
      rw [hsk 30 (by decide), f37, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  · intro q hq
    rw [hBbd] at hq
    cases hq
  · intro a h
    rcases h with h | h
    · rcases inLim_append.mp h with h | ⟨_, h, _⟩
      · exact .inl (covered_all (fun _ _ => rfl) hcovd h)
      · cases h
    · refine .inr ?_
      show InRange (gOf _ _ 30) (8 * (gOf _ _ 32).toNat) a
      rw [r30, r32]
      exact h
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨σ', ?_⟩, f36, ?_, ?_, ?_, ?_⟩
    · rw [r32]; exact hpa.L1
    · rw [r32]; exact hpa.Llen
    · rw [r32]; exact hpa.run
    · rw [hsk 19 (by decide)]; exact hpa.g19
    · rw [hsk 22 (by decide)]; exact hpa.g22
    · rw [hsk 23 (by decide)]; exact hpa.g23
    · rw [hsk 28 (by decide)]; exact hpa.g28
    · rw [hsk 33 (by decide)]; exact hpa.g33
    · rw [hsk 34 (by decide), r32]; exact hpa.g34
    · rw [hsk 35 (by decide)]; exact hpa.g35
    · rw [hsk 42 (by decide), r32]; exact hpa.g42
    · rw [hsk 43 (by decide), r32]; exact hpa.g43
    · rw [r30, r32]
      exact ⟨c.rt.inv_frame σ' _ _ hrt.inv fun p _ => hsame p, hrt.la, hrt.own, hrt.live, hblk'⟩
    · rw [f37]; exact Nat.zero_le _
    · rw [f38, f37]; rfl
    · rw [f39, f37, r30]; rfl
    · rw [f37]; intro j hj; exact absurd hj (Nat.not_lt_zero _)

end

end

end ProverAsm.Ntt.X64.RebuildNext
