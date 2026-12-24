module

public import ProverAsm.Bus.X64.Products.Facts
public import ProverAsm.Commit.X64.Finish.DropLoop

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: the headers and the blocks

The glue's argument `L` (RDI at the entry `m0`) holds three `Vec<Vec<F192>>` headers. Tree `t`'s
outer pointer is `pT t`, its length `nT t`. The headers the glue reads (`layerVecsHdrs`) are, per
tree, its `nT t` inner headers at `pT t + 24 j`, then its outer header at `L + 24 t`; tree `t`'s
first is header `sT t` (`hdr_inner`, `hdr_outer`).

The glue frees the headers' blocks in that order. `blk hs vs k` are the blocks of the first `k`
headers, `Xk` their bytes: the outer memory of the proof, by the headers done so far. A header is
none of the blocks of the headers up to it, so its bytes are the glue's to read while it reads them
(`hdr_mine`).
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## The headers -/

section
variable (m0 : MachineData)

/-- Tree `t`'s length: the word at `L + 24 t + 16`. -/
def nT (t : Nat) : Nat := wordOf m0.dmem (off (reg m0 .rdi) (24 * t + 16)) 8

/-- Tree `t`'s outer pointer: the word at `L + 24 t + 8`. -/
def pT (t : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf m0.dmem (off (reg m0 .rdi) (24 * t + 8)) 8)

/-- Tree `t`'s first header's index. -/
def sT : Nat → Nat
  | 0 => 0
  | t + 1 => sT t + nT m0 t + 1

/-- Tree `t`'s headers: its inner ones, then its outer one. -/
def gT (t : Nat) : List (BitVec 64 × Nat) :=
  ((List.range (nT m0 t)).map fun j ↦ (off (pT m0 t) (24 * j), 24)) ++ [(off (reg m0 .rdi) (24 * t), 24)]

end

/-- A word's value is below `2 ^ 64`. -/
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons,
    List.sum_append, List.sum_cons, List.sum_nil, List.nil_append]
  have : ∀ i, ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat < 256 := fun i => UInt8.toNat_lt _
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
  have h4 := this 4; have h5 := this 5; have h6 := this 6; have h7 := this 7
  omega

theorem off_off' (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem vecVecHdrs_eq (m0 : MachineData) (t : Nat) :
    vecVecHdrs m0.dmem (off (reg m0 .rdi) (24 * t)) 24 = gT m0 t := by
  unfold vecVecHdrs recordHdrs gT
  rw [off_off', off_off']
  congr 1
  show (List.range (nT m0 t)).flatMap (fun i ↦ [(off (pT m0 t) (24 * i + 0), 24)]) = _
  induction nT m0 t with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.map_append, ih]; rfl

theorem layerVecsHdrs_gT (m0 : MachineData) : layerVecsHdrs m0 = gT m0 0 ++ (gT m0 1 ++ (gT m0 2 ++ [])) := by
  unfold layerVecsHdrs
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [vecVecHdrs_eq, vecVecHdrs_eq, vecVecHdrs_eq]

theorem gT_length (m0 : MachineData) (t : Nat) : (gT m0 t).length = nT m0 t + 1 := by
  simp [gT]

/-- Header `sT t + j` is tree `t`'s `j`th. -/
theorem hdr_get (m0 : MachineData) {t j : Nat} (ht : t < 3) (hj : j ≤ nT m0 t) :
    (layerVecsHdrs m0)[sT m0 t + j]? = (gT m0 t)[j]? := by
  have h0 := gT_length m0 0
  have h1 := gT_length m0 1
  match t, ht with
  | 0, _ =>
    rw [layerVecsHdrs_gT, show sT m0 0 = 0 from rfl, Nat.zero_add]
    exact List.getElem?_append_left (by omega)
  | 1, _ =>
    have e1 : sT m0 1 = nT m0 0 + 1 := by simp [sT]
    rw [layerVecsHdrs_gT, e1]
    have h1' := gT_length m0 1
    generalize gT m0 0 = A at h0 ⊢
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1
    omega
  | 2, _ =>
    have e2 : sT m0 2 = nT m0 0 + 1 + (nT m0 1 + 1) := by
      rw [show sT m0 2 = sT m0 1 + nT m0 1 + 1 from rfl, show sT m0 1 = sT m0 0 + nT m0 0 + 1 from rfl,
        show sT m0 0 = 0 from rfl]
      omega
    rw [layerVecsHdrs_gT, e2]
    have h2 := gT_length m0 2
    generalize gT m0 0 = A at h0 ⊢
    generalize gT m0 1 = B at h1 ⊢
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    congr 1
    omega

theorem hdrs_length (m0 : MachineData) : (layerVecsHdrs m0).length = sT m0 3 := by
  rw [layerVecsHdrs_gT]
  simp only [List.length_append, gT_length, List.length_nil, sT]
  omega

/-- **Tree `t`'s inner header `j`**. -/
theorem hdr_inner (m0 : MachineData) {t j : Nat} (ht : t < 3) (hj : j < nT m0 t) :
    (layerVecsHdrs m0)[sT m0 t + j]? = some (off (pT m0 t) (24 * j), 24) := by
  rw [hdr_get m0 ht hj.le, gT, List.getElem?_append_left (by simpa using hj)]
  simp [hj]

/-- **Tree `t`'s outer header**. -/
theorem hdr_outer (m0 : MachineData) {t : Nat} (ht : t < 3) :
    (layerVecsHdrs m0)[sT m0 t + nT m0 t]? = some (off (reg m0 .rdi) (24 * t), 24) := by
  rw [hdr_get m0 ht le_rfl, gT, List.getElem?_append_right (by simp)]
  simp

theorem sT_mono (m0 : MachineData) {t u : Nat} (h : t ≤ u) : sT m0 t ≤ sT m0 u := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [sT]; omega

/-! ## The blocks done -/

/-- The blocks of the first `k` headers. -/
def blk (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) (k : Nat) : List (BitVec 64 × Nat) :=
  vecBlocks (hs.take k) (vs.take k)

/-- Their bytes. -/
abbrev Xk (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) (k : Nat) : BitVec 64 → Prop :=
  InRegions (blk hs vs k)

theorem blk_eq (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) (k : Nat) :
    blk hs vs k = ((hs.zip vs).take k).flatMap fun p ↦ p.2.block p.1.2 := by
  rw [blk, vecBlocks, List.zip_eq_zipWith, List.zip_eq_zipWith, List.take_zipWith]

/-- One header more: its block. -/
theorem blk_succ (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) {k : Nat} (hk : k < hs.length)
    (hv : k < vs.length) : blk hs vs (k + 1) = blk hs vs k ++ vs[k].block hs[k].2 := by
  rw [blk_eq, blk_eq, List.take_add_one, List.flatMap_append,
    List.getElem?_eq_getElem (by simp only [List.length_zip]; omega), List.getElem_zip]
  simp

theorem blk_all (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) {k : Nat} (hk : hs.length ≤ k) :
    blk hs vs k = vecBlocks hs vs := by
  rw [blk_eq, List.take_of_length_le (by simp; omega), vecBlocks]

theorem blk_sub (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) {k k' : Nat} (h : k ≤ k') {b : BitVec 64 × Nat}
    (hb : b ∈ blk hs vs k) : b ∈ blk hs vs k' := by
  rw [blk_eq] at hb ⊢
  obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
  exact List.mem_flatMap.mpr ⟨p, List.take_subset_take_left _ h hp, hb⟩

theorem blk_vec (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) (k : Nat) {b : BitVec 64 × Nat}
    (hb : b ∈ blk hs vs k) : b ∈ vecBlocks hs vs := by
  rw [blk_eq] at hb
  obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
  exact List.mem_flatMap.mpr ⟨p, List.take_subset _ _ hp, hb⟩

theorem Xk_mono {hs : List (BitVec 64 × Nat)} {vs : List VecHdr} {k k' : Nat} (h : k ≤ k') {a : BitVec 64}
    (ha : Xk hs vs k a) : Xk hs vs k' a :=
  let ⟨r, hr, h'⟩ := ha; ⟨r, blk_sub hs vs h hr, h'⟩

/-- The blocks, done ones first. -/
theorem vecBlocks_split (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) (k : Nat) :
    vecBlocks hs vs = blk hs vs k ++ ((hs.zip vs).drop k).flatMap fun p ↦ p.2.block p.1.2 := by
  rw [blk_eq, vecBlocks, ← List.flatMap_append, List.take_append_drop]

/-! ## The order of the blocks -/

/-- Each header is in tree `t` at position `i ≤ nT t`. -/
theorem hdr_index (m0 : MachineData) {j : Nat} (hj : j < (layerVecsHdrs m0).length) :
    ∃ t < 3, ∃ i ≤ nT m0 t, j = sT m0 t + i := by
  rw [hdrs_length] at hj
  have e1 : sT m0 1 = nT m0 0 + 1 := by simp [sT]
  have e2 : sT m0 2 = sT m0 1 + nT m0 1 + 1 := rfl
  have e3 : sT m0 3 = sT m0 2 + nT m0 2 + 1 := rfl
  have e0 : sT m0 0 = 0 := rfl
  by_cases h1 : j < sT m0 1
  · exact ⟨0, by decide, j, by omega, by omega⟩
  by_cases h2 : j < sT m0 2
  · exact ⟨1, by decide, j - sT m0 1, by omega, by omega⟩
  · exact ⟨2, by decide, j - sT m0 2, by omega, by omega⟩

/-- **The headers are none of the blocks before them**, when each is none of the blocks or in the block
of a later header, the blocks pairwise apart. -/
theorem ordered_of {hs : List (BitVec 64 × Nat)} {vs : List VecHdr} (hlen : hs.length = vs.length)
    (hd : TranscriptTier.Disjoint (vecBlocks hs vs))
    (h : ∀ j (hj : j < hs.length), ∀ i < 24, ¬InRegions (vecBlocks hs vs) (off hs[j].1 i) ∨
      ∃ j', ∃ (h' : j' < hs.length), j < j' ∧ ∃ b ∈ (vs[j']'(hlen ▸ h')).block hs[j'].2, InRange b.1 b.2 (off hs[j].1 i)) :
    ∀ j (hj : j < hs.length), ∀ i < 24, ¬InRegions (vecBlocks (hs.take (j + 1)) (vs.take (j + 1))) (off hs[j].1 i) := by
  intro j hj i hi ⟨b, hb, hy⟩
  have hbv : b ∈ vecBlocks hs vs := blk_vec hs vs (j + 1) hb
  rcases h j hj i hi with hn | ⟨j', hj', hlt, b', hb', hy'⟩
  · exact hn ⟨b, hbv, hy⟩
  · have hsplit := vecBlocks_split hs vs (j + 1)
    have hv' : j' < vs.length := hlen ▸ hj'
    have hb'r : b' ∈ ((hs.zip vs).drop (j + 1)).flatMap fun p ↦ p.2.block p.1.2 := by
      refine List.mem_flatMap.mpr ⟨(hs[j'], vs[j']), ?_, hb'⟩
      rw [List.mem_iff_getElem]
      refine ⟨j' - (j + 1), by simp only [List.length_drop, List.length_zip]; omega, ?_⟩
      rw [List.getElem_drop, List.getElem_zip]
      congr <;> omega
    have hpw := hd.2
    rw [hsplit] at hpw
    have hap := (List.pairwise_append.mp hpw).2.2 b hb b' hb'r
    have hnw := hd.1
    rw [hsplit] at hnw
    exact ProverAsm.Bus.X64.Products.not_both (hnw b (List.mem_append_left _ hb))
      (hnw b' (List.mem_append_right _ hb'r)) hap hy hy'

/-! ## The entry's facts -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- The headers. -/
abbrev hsOf (m0 : MachineData) : List (BitVec 64 × Nat) := layerVecsHdrs m0

theorem pre_rt (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) : RtPre rt S σ0 m0 := hpre.1

theorem pre_len (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) : (hsOf m0).length = vs.length := hpre.2.2.1

/-- Header `k`'s facts: its words, its 24 bytes data memory off the stack and none of the runtime's. -/
theorem pre_hdr (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {k : Nat} {a : BitVec 64} {n : Nat}
    (h : (hsOf m0)[k]? = some (a, n)) :
    ∃ v, vs[k]? = some v ∧ RawVecAt m0.dmem a v ∧ Mapped m0.dmem a 24 ∧ OffStack m0 S a 24 ∧
      NotOwned σ0 [(a, 24)] := by
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
  have hv : k < vs.length := pre_len hpre ▸ hk
  have hz : ((hsOf m0).zip vs)[k]? = some ((a, n), vs[k]) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨h, List.getElem?_eq_getElem hv⟩
  have hf := hpre.2.2.2.1 _ (List.mem_of_getElem? hz)
  exact ⟨vs[k], List.getElem?_eq_getElem hv, hf.1, hf.2.2⟩

/-- Header `k` is none of the blocks up to its own. -/
theorem pre_not (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {k : Nat} {a : BitVec 64} {n : Nat}
    (h : (hsOf m0)[k]? = some (a, n)) {k' : Nat} (hk' : k' ≤ k + 1) {i : Nat} (hi : i < 24) :
    ¬Xk (hsOf m0) vs k' (off a i) := by
  obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp h
  intro hx
  have := hpre.2.2.2.2.1 k hk i hi
  rw [he] at this
  exact this (Xk_mono hk' hx)

theorem pre_live (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) : BlocksLive σ0 m0.dmem (vecBlocks (hsOf m0) vs) :=
  hpre.2.2.2.2.2.1

theorem pre_disj (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) :
    TranscriptTier.Disjoint (TranscriptTier.stackRegion m0 S :: vecBlocks (hsOf m0) vs) :=
  hpre.2.2.2.2.2.2

/-- A byte of a block is in a live block of the entry. -/
theorem xk_live (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {k : Nat} {a : BitVec 64}
    (h : Xk (hsOf m0) vs k a) : ∃ b ∈ σ0.live, InRange b.1 b.2 a :=
  let ⟨b, hb, h⟩ := h; ⟨b, (pre_live hpre b (blk_vec _ _ k hb)).1, h⟩

/-- A byte of a block is off the stack. -/
theorem xk_off (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {k : Nat} {a : BitVec 64}
    (h : Xk (hsOf m0) vs k a) : ¬scratchRet m0 S a := by
  obtain ⟨b, hb, ha⟩ := h
  have hb' := blk_vec _ _ k hb
  have hd := pre_disj hpre
  intro hs
  exact not_both (hd.1 _ List.mem_cons_self) (hd.1 b (List.mem_cons_of_mem _ hb'))
    ((List.pairwise_cons.mp hd.2).1 b hb') hs ha

/-- **A header's bytes are the glue's to read** while the blocks up to it are given back. -/
theorem hdr_mine (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {k : Nat} {a : BitVec 64} {n : Nat}
    (h : (hsOf m0)[k]? = some (a, n)) {k' : Nat} (hk' : k' ≤ k + 1) {i : Nat} (hi : i < 24) :
    MineF σ0 S m0 (Xk (hsOf m0) vs k') (a + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hmap, hoff, hown⟩ := pre_hdr hpre h
  exact mineF_of_region (pre_rt hpre) hmap hoff (fun j hj h => hown _ ⟨_, List.mem_singleton_self _,
    inRange_add_self hj⟩ h) (fun j hj => pre_not hpre h hk' hj) hi

/-- **`free`'s GOT slot is the glue's to read.** -/
theorem got_mine (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {k' : Nat} {i : Nat} (hi : i < 8) :
    MineF σ0 S m0 (Xk (hsOf m0) vs k') (gotAddr "free" + BitVec.ofNat 64 i) := by
  have hrt := pre_rt hpre
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hw, -, hown⟩ := hrt.2.2.2.2.1.1 _ hl
  refine ⟨hw.1 i hi, hown i hi, hrt.2.2.2.2.2 _ hl i hi, fun h => ?_⟩
  obtain ⟨b, hb, ha⟩ := xk_live hpre h
  exact hrt.2.2.2.2.1.2.1 b hb _ hl i hi ha

/-- The runtime at the entry. -/
theorem rtIn_entry (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (X : BitVec 64 → Prop) :
    RtIn rt σ0 m0 X σ0 m0 :=
  ⟨(pre_rt hpre).2.1, (pre_rt hpre).2.2.1, (pre_rt hpre).2.2.2.2.1, fun _ h => .inl h⟩

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
