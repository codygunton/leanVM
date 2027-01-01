module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Facts
public import ProverX64V3Clmul.BitFold.Inv
public import ProverAsm.Transcript.X64Tier.Common
public import ProverX64V3Clmul.KeccakGkr.Prove.Facts

/-!
# `prove_layer`'s entry cut (x86-64)

`entry_at`: the entry's cut `entry` holds at the entry, its facts the direction flag clear. Its
regions (`entry_regions`, `RL`) are the frame's `56` bytes, the result, the transcript, the witness,
the scratch, the claim, then the GOT slots and the constants at their labels. Each is data memory
that does not wrap, apart from the outer memory; the writable ones (the frame, the result, the
transcript, the scratch) are apart from every other, by the kinds of their bytes (`Kinds`): the
call's stack, the regions `ProveLayerPre` names, the transcript, the read bytes, the GOT slots.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (psSize InRegions)
open ProverAsm.Statement (TableAt tableRegions tableAlign)
open ProverX64V3Clmul.KeccakGkr.Prove (apart_of_bytes inRange_of_lt)

@[expose] public section

variable [Kraken.Labels]

/-- The entry's regions: the frame, the five objects, the label regions at their labels. -/
def RL (c : LCall) : List (BitVec 64 × Nat) :=
  (c.base, 56) :: (c.out, 456) :: (c.ps, 288) :: (c.wit, 88) :: (c.scr, 48) :: (c.ca, 456) ::
    elabs.map fun q ↦ (addrOf q.1, q.2)

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem gots_sub {l : Label} (hl : l ∈ gots) : l ∈ runtimeSyms := by
  simp only [gots, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]

omit [Kraken.Labels] in
theorem consts_length : consts.length = 39 := by
  unfold consts
  rw [List.length_map]
  rfl

omit [Kraken.Labels] in
theorem tables_pos : ∀ t ∈ ProverAsm.Statement.KeccakGkr.proveLayerTables, 0 < t.2.length := by
  decide +kernel

theorem gE_17 (c : LCall) : gE c 17 = c.base := by
  unfold gE entryG
  rw [dite_eq_right (by omega)]
  rfl

theorem gE_reg (c : LCall) (r : Reg64) : gE c r.idx = reg c.m0 r := by
  unfold gE entryG
  rw [dite_eq_right (by cases r <;> decide)]
  exact fixedG_reg _ _ r

theorem gE_lab (c : LCall) {j : Nat} (hj : j < elabs.length) :
    gE c (18 + j) = addrOf (elabs[j]'hj).1 := by
  unfold gE entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp only [show 18 + j - 18 = j by omega]
  rfl

/-- **The entry's regions.** -/
theorem entry_regions (c : LCall) : entry.regions (gE c) = RL c := by
  show ((17, 56) :: (entryRest ++ elabs.mapIdx fun j q ↦ (18 + j, q.2))).map
    (fun p ↦ (gE c p.1, p.2)) = _
  simp only [List.map_cons, entryRest, List.cons_append, List.nil_append]
  rw [gE_17, gE_reg, gE_reg, gE_reg, gE_reg, gE_reg]
  congr 6

theorem RL_length (c : LCall) : (RL c).length = 52 := by
  simp only [RL, List.length_cons, List.length_map, elabs, List.length_append, gotLabs, gots,
    consts_length]
  rfl

/-- A label region of the entry: a GOT slot or a constant. -/
theorem mem_labs {b : BitVec 64} {n : Nat} (h : (b, n) ∈ elabs.map fun q ↦ (addrOf q.1, q.2)) :
    (∃ l ∈ gots, b = gotAddr l ∧ n = 8) ∨
      ∃ t ∈ ProverAsm.Statement.KeccakGkr.proveLayerTables,
        b = (Kraken.label! t.1).toBitVec ∧ n = t.2.length := by
  obtain ⟨q, hq, e⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    exact .inl ⟨l, hl, rfl, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact .inr ⟨t, ht, rfl, rfl⟩

/-! ## The kinds of the regions' bytes -/

/-- A byte of a GOT slot. -/
def GotByte (p : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, ∃ i < 8, p = gotAddr l + BitVec.ofNat 64 i

omit [Kraken.Labels] in
theorem inRange_one (q : BitVec 64) : InRange q 1 q := by
  unfold InRange; rw [BitVec.sub_self]; decide

omit [Kraken.Labels] in
/-- Ranges whose bytes are of disjoint kinds are apart. -/
theorem apart_kinds {P Q : BitVec 64 → Prop} {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n)
    (hn' : 0 < n') (hb : ∀ i < n, P (b + BitVec.ofNat 64 i))
    (hb' : ∀ i < n', Q (b' + BitVec.ofNat 64 i)) (hd : ∀ {p}, P p → Q p → False) :
    b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat := by
  have := apart_of_bytes hn hn' fun i hi hin ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    exact hd (by rw [e]; exact hb j hj) (hb' i hi)
  exact this

namespace LEntry

variable {c : LCall} (he : LEntry c)
include he

theorem frame_bytes : ∀ i < 56, scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 i) ∧
    c.base.toNat ≤ (c.base + BitVec.ofNat 64 i).toNat := by
  intro i hi
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  have hb : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [he.stack_iff, hb]
  omega

omit [Kraken.Labels] he in
theorem rs_bytes {r : BitVec 64 × Nat} (hr : r ∈ c.rs) : ∀ i < r.2, InRegions c.rs (r.1 + BitVec.ofNat 64 i) :=
  fun _ hi ↦ ⟨r, hr, inRange_of_lt _ hi⟩

/-! The kinds, pairwise disjoint. -/

theorem d0R {p : BitVec 64} (h0 : scratchRet c.m0 c.N p) (hR : InRegions c.rs p) : False :=
  (he.rsOff p hR).1 h0

theorem d0P {p : BitVec 64} (h0 : scratchRet c.m0 c.N p) (hP : InRange c.ps psSize p) : False :=
  (he.psOff p (.inl hP)).1 h0

theorem d0D {p : BitVec 64} (h0 : scratchRet c.m0 c.N p) (hD : c.Rd p) : False :=
  (he.rd p hD).2.1 h0

theorem d0G {p : BitVec 64} (h0 : scratchRet c.m0 c.N p) (hG : GotByte p) : False := by
  obtain ⟨l, hl, i, hi, rfl⟩ := hG
  exact he.rt.2.2.2.2.2 l hl i hi h0

theorem dRP {p : BitVec 64} (hR : InRegions c.rs p) (hP : InRange c.ps psSize p) : False :=
  (he.rsOff p hR).2.2.1 hP

theorem dRD {p : BitVec 64} (hR : InRegions c.rs p) (hD : c.Rd p) : False :=
  (he.rd p hD).2.2.1 hR

theorem dRG {p : BitVec 64} (hR : InRegions c.rs p) (hG : GotByte p) : False := by
  obtain ⟨l, hl, i, hi, rfl⟩ := hG
  exact (he.rsOff _ hR).2.2.2.2.2 l hl i hi (inRange_one _)

theorem dPD {p : BitVec 64} (hP : InRange c.ps psSize p) (hD : c.Rd p) : False :=
  (he.rd p hD).2.2.2.1 hP

theorem dPG {p : BitVec 64} (hP : InRange c.ps psSize p) (hG : GotByte p) : False := by
  obtain ⟨l, hl, i, hi, rfl⟩ := hG
  exact he.psGot l hl i hi hP

/-- A label region's bytes: a GOT slot's, or read bytes. -/
theorem lab_bytes {b : BitVec 64} {n : Nat} (h : (b, n) ∈ elabs.map fun q ↦ (addrOf q.1, q.2)) :
    0 < n ∧ NoWrap b n ∧ Mapped c.m0.dmem b n ∧ (∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)) ∧
      ((∀ i < n, GotByte (b + BitVec.ofNat 64 i)) ∨ ∀ i < n, c.Rd (b + BitVec.ofNat 64 i)) := by
  rcases mem_labs h with ⟨l, hl, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · have hl' := gots_sub hl
    obtain ⟨hw, hnw, hno⟩ := he.rt.2.2.2.2.1.1 l hl'
    refine ⟨by decide, hnw, hw.1, fun i hi ↦ ?_, .inl fun i hi ↦ ⟨l, hl', i, hi, rfl⟩⟩
    rintro (ho | ho | ho)
    · exact hno i hi ho
    · exact he.rt.2.2.2.2.2 l hl' i hi (he.out_stack ho).1
    · exact (he.disp.own_W ho).2 l hl' i hi (inRange_one _)
  · obtain ⟨⟨-, -⟩, hm, hnw, -⟩ := he.tables t ht
    have hrd : ∀ i < t.2.length, c.Rd ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
      fun i hi ↦ he.tablesRd _ ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_of_lt _ hi⟩
    exact ⟨tables_pos t ht, hnw, hm, fun i hi ↦ he.notOut_rd (hrd i hi), .inr hrd⟩

end LEntry

end

public section

/-! ## The entry -/

/-- Alignments up to `32` are powers of two. -/
theorem tableAlign_pow (l : Label) : ∃ n ≤ 5, tableAlign l = 2 ^ n := by
  unfold tableAlign
  split
  · exact ⟨5, by decide, rfl⟩
  split
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩

/-- A base `2 ^ n`-aligned, `n ≤ 6`: its alignment fact's value is `0`. -/
theorem and_mask_lt {x : BitVec 64} {n : Nat} (hn : n ≤ 6) (h : x.toNat % 2 ^ n = 0) :
    (BinOp.apply .and .W64 (x + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1 := by
  simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable [Host] {k : Nat} {c : LCall}

theorem RL_lab (c : LCall) {j : Nat} (hj : j < elabs.length) :
    (RL c)[j + 6]? = some (addrOf (elabs[j]'hj).1, (elabs[j]'hj).2) := by
  simp only [RL, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some]

theorem entry_base (d : MachineData) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (RL c)[r]? = some (b, n)) : (entry.envAt k (gE c) d).base r = b := by
  show ((entry.regions (gE c))[r]?.map (·.1)).getD 0 = b
  rw [entry_regions, h]
  rfl

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : LEntry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} :
    At2 k c.m0 48 (Out c) H entry (fun _ d ↦ d.df = false) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hro : ∀ r, r < 52 → r ∉ entry.ro → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by
    intro r hr hn
    by_contra hc
    apply hn
    show r ∈ [3, 5] ++ gotRo 5 gots.length ++ constRo constR
    rcases (by omega : r = 3 ∨ r = 5 ∨ (6 ≤ r ∧ r < 13) ∨ 13 ≤ r) with h | h | h | h
    · simp [h]
    · simp [h]
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r - 6, List.mem_range.mpr (by simp [gots]; omega), by omega⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨r - 13, List.mem_range.mpr
        (by rw [consts_length]; omega), by unfold constR; omega⟩)
  have hrs : c.rs = (c.out, 456) :: (c.scr, 48) :: (c.ca, 456) ::
      (ProverX64V3Clmul.KeccakGkr.Prove.scratchBlocks c.tb c.pdb ++
        ProverX64V3Clmul.KeccakGkr.Prove.claimBlocks c.pb c.wb) := rfl
  have mo : (c.out, 456) ∈ c.rs := by rw [hrs]; simp
  have ms : (c.scr, 48) ∈ c.rs := by rw [hrs]; simp
  have mc : (c.ca, 456) ∈ c.rs := by rw [hrs]; simp
  have hap := he.rsApart
  rw [hrs] at hap
  simp only [List.pairwise_cons, List.mem_cons] at hap
  have aos : Apart c.out 456 c.scr 48 := hap.1 _ (.inl rfl)
  have aoc : Apart c.out 456 c.ca 456 := hap.1 _ (.inr (.inl rfl))
  have asc : Apart c.scr 48 c.ca 456 := hap.2.1 _ (.inl rfl)
  have hps : Mapped c.m0.dmem c.ps psSize :=
    ProverAsm.Transcript.X64Tier.ProverStateAt.mapped he.psAt (c.ps, psSize) List.mem_cons_self
  have hfr := he.frame_bytes
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  have hwit := he.witObj
  /- each region: positive, not wrapping, data memory, apart from the outer memory -/
  have each : ∀ x ∈ RL c, 0 < x.2 ∧ NoWrap x.1 x.2 ∧ Mapped c.m0.dmem x.1 x.2 ∧
      ∀ i < x.2, ¬Out c (x.1 + BitVec.ofNat 64 i) := by
    intro x hx
    simp only [RL, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
    · refine ⟨by simp, by show c.base.toNat + 56 ≤ 2 ^ 64; omega,
        fun i hi ↦ he.stack_mapped (hfr i hi).1,
        fun i hi ↦ he.notOut_stack (hfr i hi).1 (hfr i hi).2⟩
    · exact ⟨by simp, (he.rsOk _ mo).1, (he.rsOk _ mo).2,
        fun i hi ↦ he.notOut_rs (LEntry.rs_bytes mo i hi)⟩
    · exact ⟨by simp, he.psNoWrap, hps, fun i hi ↦ he.notOut_ps (inRange_of_lt _ hi)⟩
    · exact ⟨by simp, hwit.1, fun i hi ↦ (hwit.2 i hi).2,
        fun i hi ↦ he.notOut_rd (hwit.2 i hi).1⟩
    · exact ⟨by simp, (he.rsOk _ ms).1, (he.rsOk _ ms).2,
        fun i hi ↦ he.notOut_rs (LEntry.rs_bytes ms i hi)⟩
    · exact ⟨by simp, (he.rsOk _ mc).1, (he.rsOk _ mc).2,
        fun i hi ↦ he.notOut_rs (LEntry.rs_bytes mc i hi)⟩
    · obtain ⟨a, b, m, o, -⟩ := he.lab_bytes hx
      exact ⟨a, b, m, o⟩
  have hR : ∀ r b n, (entry.regions (gE c))[r]? = some (b, n) → (b, n) ∈ RL c := fun r b n h ↦ by
    rw [entry_regions] at h
    exact List.mem_of_getElem? h
  /- the writable regions apart from every other -/
  have hfb : ∀ i < 56, scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 i) := fun i hi ↦ (hfr i hi).1
  have hpb : ∀ i < 288, InRange c.ps psSize (c.ps + BitVec.ofNat 64 i) :=
    fun i hi ↦ inRange_of_lt _ hi
  have hwb : ∀ i < 88, c.Rd (c.wit + BitVec.ofNat 64 i) := fun i hi ↦ (hwit.2 i hi).1
  have disj : ∀ r r' b b' n n', r ∉ entry.ro → r ≠ r' → (RL c)[r]? = some (b, n) →
      (RL c)[r']? = some (b', n') → b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat := by
    intro r r' b b' n n' hr hne h h'
    have hrl : r < 52 := by rw [← RL_length c]; exact (List.getElem?_eq_some_iff.mp h).1
    have hn' := (each _ (List.mem_of_getElem? h')).1
    rcases hro r hrl hr with rfl | rfl | rfl | rfl
    · -- the frame
      simp only [RL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      match r', h' with
      | 0, _ => exact absurd rfl hne
      | 1, h' => cases h'; exact apart_kinds (by decide) (by decide) hfb (LEntry.rs_bytes mo) he.d0R
      | 2, h' => cases h'; exact apart_kinds (by decide) (by decide) hfb hpb he.d0P
      | 3, h' => cases h'; exact apart_kinds (by decide) (by decide) hfb hwb he.d0D
      | 4, h' => cases h'; exact apart_kinds (by decide) (by decide) hfb (LEntry.rs_bytes ms) he.d0R
      | 5, h' => cases h'; exact apart_kinds (by decide) (by decide) hfb (LEntry.rs_bytes mc) he.d0R
      | j + 6, h' =>
        rcases (he.lab_bytes (List.mem_of_getElem? h')).2.2.2.2 with hg | hd
        · exact apart_kinds (by decide) hn' hfb hg he.d0G
        · exact apart_kinds (by decide) hn' hfb hd he.d0D
    · -- the result
      simp only [RL, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb := LEntry.rs_bytes mo
      match r', h' with
      | 0, h' => cases h'; exact apart_kinds (by decide) (by decide) hb hfb fun a b ↦ he.d0R b a
      | 1, _ => exact absurd rfl hne
      | 2, h' => cases h'; exact apart_kinds (by decide) (by decide) hb hpb he.dRP
      | 3, h' => cases h'; exact apart_kinds (by decide) (by decide) hb hwb he.dRD
      | 4, h' => cases h'; exact aos
      | 5, h' => cases h'; exact aoc
      | j + 6, h' =>
        rcases (he.lab_bytes (List.mem_of_getElem? h')).2.2.2.2 with hg | hd
        · exact apart_kinds (by decide) hn' hb hg he.dRG
        · exact apart_kinds (by decide) hn' hb hd he.dRD
    · -- the transcript
      simp only [RL, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      match r', h' with
      | 0, h' => cases h'; exact apart_kinds (by decide) (by decide) hpb hfb fun a b ↦ he.d0P b a
      | 1, h' => cases h'
                 exact apart_kinds (by decide) (by decide) hpb (LEntry.rs_bytes mo) fun a b ↦ he.dRP b a
      | 2, _ => exact absurd rfl hne
      | 3, h' => cases h'; exact apart_kinds (by decide) (by decide) hpb hwb he.dPD
      | 4, h' => cases h'
                 exact apart_kinds (by decide) (by decide) hpb (LEntry.rs_bytes ms) fun a b ↦ he.dRP b a
      | 5, h' => cases h'
                 exact apart_kinds (by decide) (by decide) hpb (LEntry.rs_bytes mc) fun a b ↦ he.dRP b a
      | j + 6, h' =>
        rcases (he.lab_bytes (List.mem_of_getElem? h')).2.2.2.2 with hg | hd
        · exact apart_kinds (by decide) hn' hpb hg he.dPG
        · exact apart_kinds (by decide) hn' hpb hd he.dPD
    · -- the scratch
      simp only [RL, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb := LEntry.rs_bytes ms
      match r', h' with
      | 0, h' => cases h'; exact apart_kinds (by decide) (by decide) hb hfb fun a b ↦ he.d0R b a
      | 1, h' => cases h'; unfold Apart at aos; omega
      | 2, h' => cases h'; exact apart_kinds (by decide) (by decide) hb hpb he.dRP
      | 3, h' => cases h'; exact apart_kinds (by decide) (by decide) hb hwb he.dRD
      | 4, _ => exact absurd rfl hne
      | 5, h' => cases h'; exact asc
      | j + 6, h' =>
        rcases (he.lab_bytes (List.mem_of_getElem? h')).2.2.2.2 with hg | hd
        · exact apart_kinds (by decide) hn' hb hg he.dRG
        · exact apart_kinds (by decide) hn' hb hd he.dRD
  refine At2.entry2b (fsz := 48) (rest := entryRest) (labs := elabs) (lw := gotWords 5 gots)
    (ret := 0) (ro := roRs) (bd := constAl constR) (k := k) (m0 := c.m0) ⟨fun r b n h ↦ (each _ (hR r b n h)).2.1,
      fun r b n h ↦ (each _ (hR r b n h)).2.2.1,
      fun r r' b b' n n' hr hne h h' ↦ disj r r' b b' n n' hr hne
        (by rw [← entry_regions]; exact h) (by rw [← entry_regions]; exact h')⟩
    (fun w hw i hi ↦ ?_) (fun r b n h ↦ (each _ (hR r b n h)).2.2.2) (fun q hq ↦ ?_) he.df
  · -- the GOT slots' words
    simp only [gotWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hj' : j < elabs.length := by simp [elabs, gotLabs]; omega
    have hgl : (elabs[j]'hj').1 = gotLabel gots[j] := by
      have h7 : j < (gotLabs gots).length := by simpa [gotLabs] using hj
      exact (congrArg Prod.fst (List.getElem_append_left (bs := consts) h7)).trans (by simp [gotLabs])
    show c.m0.dmem.get? ((entry.envAt k (gE c) c.m0).base (1 + 5 + j) + BitVec.ofNat 64 (0 + i)) = _
    rw [show 1 + 5 + j = j + 6 by omega, Nat.zero_add, entry_base c.m0 (RL_lab c hj'), hgl]
    exact ProverX64V3Clmul.BitFold.bytes_of_wordAt
      (he.rt.2.2.2.2.1.1 _ (gots_sub (List.getElem_mem hj))).1 i (by simpa using hi)
  · -- the constants' alignment
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hq
    obtain ⟨n, hn, he2⟩ := tableAlign_pow consts[j].1
    have hj7 : 7 + j < elabs.length := by
      simp only [elabs, List.length_append, gotLabs, gots, List.length_map, consts_length] at hj ⊢
      simp only [List.length_cons, List.length_nil] at hj ⊢
      omega
    have hel : (elabs[7 + j]'hj7).1 = consts[j].1 := by
      simp only [elabs, List.getElem_append_right (show (gotLabs gots).length ≤ 7 + j by
        simp [gotLabs, gots])]
      congr 2
      simp [gotLabs, gots]
    show (BinOp.apply .and .W64 ((entry.envAt k (gE c) c.m0).base (constR + j) + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (tableAlign consts[j].1 - 1))).toNat < 1
    rw [show constR + j = (7 + j) + 6 by unfold constR; omega, entry_base c.m0 (RL_lab c hj7), hel,
      he2]
    have hjt : j < ProverAsm.Statement.KeccakGkr.proveLayerTables.length := by
      simpa only [consts, List.length_map] using hj
    have ht := (he.tables _ (List.getElem_mem hjt)).1.2
    have e : (consts[j]'hj).1 = (ProverAsm.Statement.KeccakGkr.proveLayerTables[j]'hjt).1 := by
      simp only [consts, List.getElem_map]
    rw [e] at he2 ⊢
    exact and_mask_lt (by omega) (he2 ▸ ht)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
