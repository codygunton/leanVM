module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopGrp
import ProverX64V3Clmul.Pool.Fixups.GroupScan
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the lowest match left and its bucket (537 to 543)

- `fresh_two`: the windows of a cut on two ranges of the function's blocks, both read-only;
- `bucket_win`: a bucket's 24 bytes in the table's block;
- `BktG`: at 543, the match `b`, the lowest bit left, and its bucket's address (ghost 128);
- `b537_step`: `tzcnt`, the masked index and the bucket's address.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **At the bucket of the match `b`** (543), the lowest of the matches left `m`. -/
structure BktG (g1 : Nat → BitVec 64) (e p : BitVec 64) (s : String) (v : Nat) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (n m b : Nat) (g : Nat → BitVec 64) : Prop where
  mt : MatchG g1 e p s v ctrl t n m g
  bit : m.testBit b = true
  low : ∀ j < b, m.testBit j = false
  bkt : g 128 = HashTable.bucketAt ctrl 24 (grpI t s n b)

/-- The bucket's index. -/
def ixS : Sym := .bin .and .W64 (.bin .add .W64 (.var 126) (.un .ctz .W32 (.var 125))) (.var 63)

/-- `-3 ix`. -/
def ix3S : Sym := .bin .add .W64 (.un .neg .W64 ixS) (.bin .mul .W64 (.un .neg .W64 ixS) (.lit 2))

def σBk : List (Nat × Sym) :=
  [(127, ix3S), (128, .bin .sub .W64 (.bin .add .W64 (.var 62) (.bin .mul .W64 ix3S (.lit 8))) (.lit 24))]

end

public section

theorem ok_B : edgeOk2 σBk b537 c543 12 wk537.S0 lim0 = true := ok_b537F

/-- `(pos + tzcnt R) & mask` on numbers. -/
theorem ix_val {pos R mask : Nat} :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 pos) (UnOp.apply .ctz .W32 (BitVec.ofNat 64 R)))
      (BitVec.ofNat 64 mask) = BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, hlow]
  have hc : ext .W32 (BitVec.ofNat 32 R).ctz = BitVec.ofNat 64 (BitVec.ofNat 32 R).ctz.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (BitVec.ofNat 32 R).ctz.isLt
    rw [toNat_ext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  rw [hc, ← BitVec.ofNat_add, and_ofNat]

/-- `ctrl - 24 x - 24`, as the code forms it. -/
theorem bkt_calc (c x : BitVec 64) : c + (-x + -x * 2#64) * 8#64 - 24#64 = c - (24#64 * x + 24#64) := by
  grind

theorem sub_add_part (c a b : BitVec 64) : c - (a + b) + b = c - a := by
  grind

theorem bucketAt_eq (ctrl : BitVec 64) (i : Nat) :
    HashTable.bucketAt ctrl 24 i = ctrl - (24#64 * BitVec.ofNat 64 i + 24#64) := by
  unfold HashTable.bucketAt
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_mul]

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState} {ctrl : BitVec 64} {t : HashTable.RawTable String Nat}
  {tm : String → Option Nat} {e p : BitVec 64} {s : String} {v n m : Nat}

/-- **A bucket of the table**: its 24 bytes. -/
theorem bucket_win {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' bl d) (hT : TabIn bl M ctrl t tm) {i : Nat}
    (hi : i ≤ t.mask) : NoWrap (HashTable.bucketAt ctrl 24 i) 24 ∧ Mapped d.dmem (HashTable.bucketAt ctrl 24 i) 24 ∧
      ∀ j < 24, c.fr.Heapish (HashTable.bucketAt ctrl 24 i + BitVec.ofNat 64 j) := by
  have hle : 24 * (i + 1) ≤ HashTable.ctrlOff 24 (t.mask + 1) := by
    unfold HashTable.ctrlOff
    omega
  obtain ⟨z, hz⟩ : ∃ z, HashTable.ctrlOff 24 (t.mask + 1) = 24 * (i + 1) + z := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt hT.blk (o := z) (n := 24)
    (by show z + 24 ≤ HashTable.ctrlOff 24 (t.mask + 1) + t.mask + 1 + 16; omega) (by decide)
  have ha : ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (t.mask + 1)) + BitVec.ofNat 64 z =
      HashTable.bucketAt ctrl 24 i := by
    rw [hz, BitVec.ofNat_add, sub_add_part]
    rfl
  simp only [ha] at w1 w2 w3
  exact ⟨w1, w2, w3⟩

/-- **The windows of a cut on two ranges of the function's blocks**, both read-only. -/
theorem fresh_two (he : Entry c) (hl : EoLabs c) {A B : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st)
    {w1 n1 w2 n2 : Nat} (hrsB : B.rs = rs2 ++ [(w1, n1), (w2, n2)]) (hborn : B.born = [12, 13])
    (hro : B.ro = ro2 ++ [12, 13]) {g' : Nat → BitVec 64} (hg : ∀ q ∈ rs2, g' q.1 = g q.1) (h1 : 0 < n1) (h2 : 0 < n2)
    {d : MachineData}
    (H1 : NoWrap (g' w1) n1 ∧ Mapped d.dmem (g' w1) n1 ∧ ∀ i < n1, c.fr.Heapish (g' w1 + BitVec.ofNat 64 i))
    (H2 : NoWrap (g' w2) n2 ∧ Mapped d.dmem (g' w2) n2 ∧ ∀ i < n2, c.fr.Heapish (g' w2 + BitVec.ofNat 64 i)) :
    Fresh2 c.m0 d c.fr.Out B g' 12 := by
  have hpos : ∀ q ∈ rs2, 0 < q.2 := by decide
  have old : ∀ r b sz, r < 12 → (B.regions g')[r]? = some (b, sz) →
      (A.envAt k g st.data).regions[r]? = some (b, sz) ∧ 0 < sz := fun r b sz hr hb ↦ by
    have hr2 : r < rs2.length := hr
    rw [Cut.regions_get, hrsB, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    rw [hg _ (List.getElem_mem hr2)] at hb
    refine ⟨?_, hb.2 ▸ hpos _ (List.getElem_mem hr2)⟩
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrsA, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2]
    simp only [Option.map_some, hb.1, hb.2]
  have hlen : ∀ r b sz, (B.regions g')[r]? = some (b, sz) → r < 14 := fun r b sz h ↦ by
    by_contra hc
    rw [Cut.regions_get, hrsB, List.getElem?_eq_none (show 14 ≤ r by omega)] at h
    cases h
  have r12 : (B.regions g')[12]? = some (g' w1, n1) := by
    rw [Cut.regions_get, hrsB]
    rfl
  have r13 : (B.regions g')[13]? = some (g' w2, n2) := by
    rw [Cut.regions_get, hrsB]
    rfl
  have ro12 : (12 : Nat) ∈ B.ro := by rw [hro]; decide
  have ro13 : (13 : Nat) ∈ B.ro := by rw [hro]; decide
  have b12 : (12 : Nat) ∈ B.born := by rw [hborn]; decide
  have b13 : (13 : Nat) ∈ B.born := by rw [hborn]; decide
  -- one window, `x`, against every other region
  have one : ∀ r x sz, r ∈ B.ro → r ∈ B.born → 0 < sz →
      (NoWrap x sz ∧ Mapped d.dmem x sz ∧ ∀ i < sz, c.fr.Heapish (x + BitVec.ofNat 64 i)) →
      Mapped d.dmem x sz ∧ NoWrap x sz ∧
        (∀ r2 b sz2, r2 ≠ r → (B.regions g')[r2]? = some (b, sz2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart x sz b sz2) ∧
        (r ∉ B.born → ∀ i < sz, ¬ c.fr.Out (x + BitVec.ofNat 64 i)) ∧
        (r ∈ B.born → ∀ i < sz, c.fr.Out (x + BitVec.ofNat 64 i) ∨
          c.m0.dmem.get? (x + BitVec.ofNat 64 i) = none) := fun r x sz hr hbn hsz ⟨a1, a2, a3⟩ ↦ by
    refine ⟨a2, a1, fun r2 b sz2 _ hb hor ↦ ?_, fun h ↦ absurd hbn h, fun _ i hi ↦
      (a3 i hi).elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (Option.isNone_iff_eq_none.mp h)⟩
    have h14 := hlen r2 b sz2 hb
    rcases (by omega : r2 < 12 ∨ r2 = 12 ∨ r2 = 13) with h | rfl | rfl
    · obtain ⟨h3, h4⟩ := old r2 b sz2 h hb
      exact Fr.apart_of_heapish hsz h4 a3 (rs2_base_clean he hl hrsA hlb hA h h3)
    · exact hor.elim (absurd hr) (absurd ro12)
    · exact hor.elim (absurd hr) (absurd ro13)
  intro r hr b sz hb
  have h14 := hlen r b sz hb
  rcases (by omega : r = 12 ∨ r = 13) with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r12.symm.trans hb))
    exact one 12 _ _ ro12 b12 h1 H1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r13.symm.trans hb))
    exact one 13 _ _ ro13 b13 h2 H2

omit [Host] in
/-- `MatchG` speaks of the ghosts up to 126 and of 133 and 134. -/
theorem MatchG.of {g' : Nat → BitVec 64} (h : MatchG g1 e p s v ctrl t n m g)
    (hg : ∀ j, j ≠ 127 → j ≠ 128 → g' j = g j) : MatchG g1 e p s v ctrl t n m g' where
  pr :=
    { gh :=
        { keep := fun j hj ↦ (hg j (by omega) (by omega)).trans (h.pr.gh.keep j hj)
          fin := (hg 120 (by decide) (by decide)).trans h.pr.gh.fin
          ent := (hg 73 (by decide) (by decide)).trans h.pr.gh.ent
          len := (hg 94 (by decide) (by decide)).trans h.pr.gh.len
          ptr := (hg 96 (by decide) (by decide)).trans h.pr.gh.ptr }
      ctrl := (hg 62 (by decide) (by decide)).trans h.pr.ctrl
      mask := (hg 63 (by decide) (by decide)).trans h.pr.mask
      hash := (hg 99 (by decide) (by decide)).trans h.pr.hash
      pos := by
        rw [hg 97 (by decide) (by decide), hg 63 (by decide) (by decide)]
        exact h.pr.pos
      stride := (hg 98 (by decide) (by decide)).trans h.pr.stride
      next := (hg 121 (by decide) (by decide)).trans h.pr.next
      cnt := (hg 123 (by decide) (by decide)).trans h.pr.cnt }
  base := (hg 124 (by decide) (by decide)).trans h.base
  bits := (hg 125 (by decide) (by decide)).trans h.bits
  at_ := (hg 126 (by decide) (by decide)).trans h.at_
  grp := fun j hj ↦ by
    rw [hg (133 + j / 8) (by omega) (by omega)]
    exact h.grp j hj
  lt := h.lt
  ne := h.ne

/-- **537's step**: the lowest match left, its bucket's index and address, to 543. -/
theorem b537_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hM : HeldM c bl M)
    (hT : TabIn bl M ctrl t tm) (hG : MatchG g1 e p s v ctrl t n m g)
    (hA : AtD k c D b537 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ b g', BktG g1 e p s v ctrl t n m b g' ∧
      AtD k c D c543 (PAft c g0 bl M) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  obtain ⟨hb, hlow, -⟩ := ProverX64V3Clmul.Pool.Fixups.ctz_spec hG.lt hG.ne
  have hix : ixS.eval (b537.envAt k g st.data) =
      BitVec.ofNat 64 (grpI t s n (BitVec.ofNat 32 m).ctz.toNat) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 126) (UnOp.apply .ctz .W32 (g 125))) (g 63) = _
    rw [hG.at_, hG.bits, hG.pr.mask]
    exact ix_val
  generalize (BitVec.ofNat 32 m).ctz.toNat = b at hb hlow hix
  have h3 : ix3S.eval (b537.envAt k g st.data) = -BitVec.ofNat 64 (grpI t s n b) +
      -BitVec.ofNat 64 (grpI t s n b) * 2#64 := by
    show BinOp.apply .add .W64 (UnOp.apply .neg .W64 (ixS.eval (b537.envAt k g st.data)))
      (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (ixS.eval (b537.envAt k g st.data))) (BitVec.ofNat 64 2)) = _
    rw [hix]
    simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  have h127 : gOf σBk (b537.envAt k g st.data) 127 = -BitVec.ofNat 64 (grpI t s n b) +
      -BitVec.ofNat 64 (grpI t s n b) * 2#64 := (gOf_at rfl).trans h3
  have h128 : gOf σBk (b537.envAt k g st.data) 128 = HashTable.bucketAt ctrl 24 (grpI t s n b) := by
    refine (gOf_at (x := .bin .sub .W64 (.bin .add .W64 (.var 62) (.bin .mul .W64 ix3S (.lit 8))) (.lit 24)) rfl).trans
      ?_
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 62) (BinOp.apply .mul .W64
      (ix3S.eval (b537.envAt k g st.data)) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 24) = _
    rw [h3, hG.pr.ctrl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [bkt_calc, bucketAt_eq]
  have hoff : ∀ j, j ≠ 127 → j ≠ 128 → gOf σBk (b537.envAt k g st.data) j = g j := fun j h1 h2 ↦ gOf_off (by
    rw [σBk, List.lookup_cons, beq_eq_false_iff_ne.mpr h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2]
    rfl)
  have hG' := hG.of hoff
  have hsum : gOf σBk (b537.envAt k g st.data) 62 + gOf σBk (b537.envAt k g st.data) 127 * 8#64 =
      gOf σBk (b537.envAt k g st.data) 128 + 24#64 := by
    rw [h127, h128, hG'.pr.ctrl, bucketAt_eq, ← bkt_calc, BitVec.sub_add_cancel]
  have hgrp : gOf σBk (b537.envAt k g st.data) 62 + gOf σBk (b537.envAt k g st.data) 126 =
      gOf σBk (b537.envAt k g st.data) 124 := by
    rw [hG'.pr.ctrl, hG'.at_, hG'.base]
  refine At2.walk hp hA wk537 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hB := edge_D he (A := b537) (B := c543) (mA := [(124, 16)]) (mB := [(124, 16), (128, 24)]) rfl rfl rfl rfl rfl
    rfl (σ := σBk) (by decide) ok_B hA hP hM hm hpc
    (fun hL _ ↦ by
      obtain ⟨σ', hrt⟩ := hL.rt
      have w1 := group_win hrt hT (probeAt_le t (strFoldHash s) n)
      have w2 := bucket_win hrt hT (i := grpI t s n b) Nat.and_le_right
      rw [← hG'.base] at w1
      rw [← h128] at w2
      exact fresh_two he hl (A := b537) (mA := [(124, 16)]) rfl rfl hA (w1 := 124) (n1 := 16) (w2 := 128) (n2 := 24)
        rfl rfl rfl (rs2_gOf (by decide)) (by decide) (by decide) w1 w2)
    (fun q hq ↦ by
      generalize gOf σBk (b537.envAt k g st.data) = g' at hsum hgrp ⊢
      simp only [c543, both, bktE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (g' 62) (g' 126) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        exact hgrp
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (g' 126) (g' 62) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.add_comm _ _).trans hgrp
      · show BinOp.apply .add .W64 (g' 62) (BinOp.apply .mul .W64 (g' 127) (BitVec.ofNat 64 8)) = g' 128 + 24#64
        simp only [BinOp.apply, low_W64, ext_W64]
        exact hsum
      · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 127) (BitVec.ofNat 64 8)) (g' 62) = g' 128 + 24#64
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.add_comm _ _).trans hsum)
  exact .done _ ⟨b, _, ⟨hG', hb, hlow, h128⟩, hB⟩

#guard_axioms b537_step

end

end ProverX64V3Clmul.Execute.ExecOnce
