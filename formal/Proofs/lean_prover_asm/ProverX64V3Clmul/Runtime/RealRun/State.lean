module

public import ProverX64V3Clmul.Runtime.RealRun.Check
public import ProverAsm.Transcript.X64Tier.Grind.DispatchSite
public import ProverAsm.Runtime.ClaimIn

/-!
# Checks of the runtime's and the image's state at a stop

Each check with the lemma that its `true` gives the premise:

- `holeB` (`hole_of`): `HoleUnmapped`, no data region meets the hole.
- `offStackB` (`offStack_of`): regions off a call's stack and return address (`scratchRet`).
- `offCallGotB` (`offCallGot_of`): regions off `CallGot`.
- `threadRoOffB` (`threadRoOff_of`): `ThreadRo` off regions.
- `staticsGotB` (`staticsGot_of`): `StaticsGot`.
- `liveDisjointB` (`liveDisjoint_of`): `LiveDisjoint`, on the sorted blocks, neighbours only.
- `liveMappedB` (`liveMapped_of`): `LiveMapped`, each block inside one data region.
- `sameOutsideB` (`sameOutside_of`): `SameOutside` of two stops' memories outside regions.
- `bytesOfB` (`bytesOf_of`): `bytesOf` at a stop.

`Stop.liveBV`: the stop's live blocks as the ghost `σ.live`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (RegionsApart InRegions)
open ProverAsm.Transcript.X64Tier.Grind (StaticsGot)

@[expose] public section

/-- `f i` for each `i < n`, as a loop. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

/-- The data regions meet no byte of the hole. -/
def holeB (s : Stop) : Bool :=
  s.dataRegions.all fun g ↦ decide (g.base + g.size ≤ 2 ^ 62 ∨ 2 ^ 63 ≤ g.base)

/-- The regions are off the `S` bytes below RSP and the return address. -/
def offStackB (s : Stop) (S : Nat) (rs : List (BitVec 64 × Nat)) : Bool :=
  regionsApartB rs [(s.reg .rsp - BitVec.ofNat 64 S, S + 8)]

/-- The GOT slots of the C library's functions that a claim calls. -/
def callGotRanges [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ["memcpy", "memmove", "memset", "bcmp"].map fun l ↦ (gotAddr l, 8)

/-- The regions are off `CallGot`. -/
def offCallGotB [Kraken.Labels] (rs : List (BitVec 64 × Nat)) : Bool := regionsApartB rs callGotRanges

/-- The bytes of `ThreadRo`, as regions. -/
def threadRoRanges [Kraken.Labels] : List (BitVec 64 × Nat) :=
  threadSyms.map (fun l ↦ (gotAddr l, 8)) ++ [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] ++
    threadTlsIndexes.map fun l ↦ (addrOf l, 16)

/-- `ThreadRo` is off the regions. -/
def threadRoOffB [Kraken.Labels] (rs : List (BitVec 64 × Nat)) : Bool := regionsApartB threadRoRanges rs

/-- The statics that a dispatch uses, as regions. -/
def staticsRanges [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), (addrOf globalPanicCountLabel, 8)] ++
    startStatics.map fun l ↦ (addrOf l.1, l.2)

/-- The runtime's GOT slots, as regions. -/
def runtimeGotRanges [Kraken.Labels] : List (BitVec 64 × Nat) := runtimeSyms.map fun l ↦ (gotAddr l, 8)

/-- `StaticsGot`. -/
def staticsGotB [Kraken.Labels] : Bool := regionsApartB staticsRanges runtimeGotRanges

/-- The stop's live blocks, as the ghost `σ.live`; none when not traced. -/
def Stop.liveBV (s : Stop) : Option (List (BitVec 64 × Nat)) :=
  s.live.map fun bs ↦ bs.map fun (a, n) ↦ (BitVec.ofNat 64 a, n)

/-- Each block ends before the next begins. -/
def chainB : List (BitVec 64 × Nat) → Bool
  | a :: b :: t => decide (a.1.toNat + a.2 ≤ b.1.toNat) && chainB (b :: t)
  | _ => true

/-- `LiveDisjoint` of the blocks `L`, by their order. -/
def liveDisjointB (L : List (BitVec 64 × Nat)) : Bool := chainB L

/-- One block of `LiveMapped`, by the regions. -/
def blockMappedB (rs : List Region) (b : BitVec 64 × Nat) : Bool :=
  rs.any (fun g ↦ decide (g.base ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ g.base + g.size)) &&
    decide (b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)

/-- `LiveMapped` of the blocks `L` at the stop. -/
def liveMappedB (s : Stop) (L : List (BitVec 64 × Nat)) : Bool :=
  fits s.dataRegions && L.all (blockMappedB s.dataRegions)

/-- The address is in one of the regions. -/
def inRegionsB (R : List (BitVec 64 × Nat)) (a : Nat) : Bool :=
  R.any fun r ↦ decide ((BitVec.ofNat 64 a - r.1).toNat < r.2)

/-- `SameOutside` of the memories of `s0` and `s` outside the regions `R`: each byte of a data region of either stop,
outside `R`, the same in both. -/
def sameOutsideB (s0 s : Stop) (R : List (BitVec 64 × Nat)) : Bool :=
  fits s0.dataRegions && fits s.dataRegions && (s0.dataRegions ++ s.dataRegions).all fun g ↦
    allBelow (fun i ↦ inRegionsB R (g.base + i) || byteAt s.dataRegions (g.base + i) ==
      byteAt s0.dataRegions (g.base + i)) g.size

/-- `bytesOf` at the stop. -/
def bytesOfB (s : Stop) (a : BitVec 64) (bs : List UInt8) : Bool :=
  fits s.dataRegions && (List.range bs.length).map (fun i ↦ (byteAt s.dataRegions (a + BitVec.ofNat 64 i).toNat).getD 0)
    == bs

end

public section

theorem allBelow_iff {f : Nat → Bool} : ∀ {n}, allBelow f n = true ↔ ∀ i < n, f i = true
  | 0 => by simp [allBelow]
  | n + 1 => by
    rw [allBelow, Bool.and_eq_true, allBelow_iff]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h2 i) (· ▸ h1),
      fun h ↦ ⟨h n (Nat.lt_succ_self n), fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩⟩

theorem byteAt_none {rs : List Region} {a : Nat} (h : ∀ g ∈ rs, g.has a = false) : byteAt rs a = none := by
  induction rs with
  | nil => rfl
  | cons g gs ih =>
    simp only [byteAt, h g (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact ih fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')

theorem byteAt_isSome {rs : List Region} {a : Nat} {g : Region} (hg : g ∈ rs) (ha : g.has a = true) :
    (byteAt rs a).isSome := by
  induction rs with
  | nil => cases hg
  | cons g' gs ih =>
    rw [byteAt]
    split
    · rfl
    · rcases List.mem_cons.mp hg with rfl | hg
      · contradiction
      · exact ih hg

theorem hole_of {s : Stop} (hf : fits s.dataRegions = true) (h : holeB s = true) : HoleUnmapped s.data.dmem := by
  intro p hp
  rw [Stop.dmem_data, toMem_get? hf, byteAt_none]
  · rfl
  intro g hg
  have := of_decide_eq_true (List.all_eq_true.mp h g hg)
  unfold InHole at hp
  simp only [Region.has, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem offStack_of {s : Stop} {S : Nat} {rs : List (BitVec 64 × Nat)} (h : offStackB s S rs = true) :
    ∀ p, InRegions rs p → ¬ scratchRet s.data S p := fun p hp hs ↦
  regionsApart_of h p hp ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hs⟩

theorem offCallGot_of [Kraken.Labels] {rs : List (BitVec 64 × Nat)} (h : offCallGotB rs = true) :
    ∀ p, InRegions rs p → ¬ CallGot p := by
  rintro p hp ⟨l, hl, hin⟩
  exact regionsApart_of h p hp ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, hin⟩

theorem threadRo_inRegions [Kraken.Labels] {q : BitVec 64} (h : ThreadRo q) : InRegions threadRoRanges q := by
  rcases h with (⟨l, hl, hq⟩ | hq | hq) | ⟨l, hl, hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
      hq⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), hq⟩

theorem threadRoOff_of [Kraken.Labels] {rs : List (BitVec 64 × Nat)} (h : threadRoOffB rs = true) :
    ∀ q, ThreadRo q → ¬ InRegions rs q := fun q hq ↦ regionsApart_of h q (threadRo_inRegions hq)

/-- A byte of one of the 8 bytes from `g` is in the range. -/
theorem inRange_of_eq_add {g q : BitVec 64} {i : Nat} (hi : i < 8) (h : InRange q 1 (g + BitVec.ofNat 64 i)) :
    InRange g 8 q := by
  unfold InRange at *
  bv_omega

theorem staticsGot_of [Kraken.Labels] (h : staticsGotB = true) : StaticsGot := by
  intro q hq l hl i hi hin
  refine regionsApart_of h q ?_ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_of_eq_add hi hin⟩
  rcases hq with (hq | hq | hq) | ⟨l', hl', hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))), hq⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l', hl', rfl⟩), hq⟩

theorem chain_head {a : BitVec 64 × Nat} : ∀ {l}, chainB (a :: l) = true → ∀ b ∈ l, a.1.toNat + a.2 ≤ b.1.toNat
  | [], _, _, hb => by cases hb
  | c :: t, h, b, hb => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · have := chain_head (a := c) h.2 b hb; omega

theorem chain_tail {a : BitVec 64 × Nat} {l} (h : chainB (a :: l) = true) : chainB l = true := by
  cases l with
  | nil => rfl
  | cons c t => simp only [chainB, Bool.and_eq_true] at h; exact h.2

theorem liveDisjoint_of {σ : RtState} (h : liveDisjointB σ.live = true) : LiveDisjoint σ := by
  unfold LiveDisjoint liveDisjointB at *
  generalize σ.live = l at h
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih => exact List.Pairwise.cons (fun b hb ↦ .inl (chain_head h b hb)) (ih (chain_tail h))

theorem liveMapped_of {s : Stop} {σ : RtState} (h : liveMappedB s σ.live = true) : LiveMapped σ s.data.dmem := by
  simp only [liveMappedB, Bool.and_eq_true, List.all_eq_true] at h
  intro b hb
  have hbm := h.2 b hb
  simp only [blockMappedB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hbm
  obtain ⟨⟨g, hg, hin⟩, h0, h63, hpos, hend⟩ := hbm
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, h0, h63, hpos, hend⟩
  rw [Stop.dmem_data, toMem_get? h.1]
  apply byteAt_isSome hg
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem sameOutside_of {s0 s : Stop} {R : List (BitVec 64 × Nat)} (h : sameOutsideB s0 s R = true) :
    SameOutside s0.data.dmem s.data.dmem (InRegions R) := by
  simp only [sameOutsideB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨f0, f⟩, hall⟩ := h
  intro p hp
  rw [Stop.dmem_data, Stop.dmem_data, toMem_get? f, toMem_get? f0]
  by_cases hex : ∃ g ∈ s0.dataRegions ++ s.dataRegions, g.has p.toNat = true
  · obtain ⟨g, hg, hhas⟩ := hex
    simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hhas
    have := allBelow_iff.mp (hall g hg) (p.toNat - g.base) (by omega)
    rw [show g.base + (p.toNat - g.base) = p.toNat by omega, Bool.or_eq_true] at this
    rcases this with hR | he
    · exfalso; apply hp
      simp only [inRegionsB, List.any_eq_true, decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hR
      exact hR
    · exact beq_iff_eq.mp he
  · simp only [not_exists, not_and, Bool.not_eq_true] at hex
    rw [byteAt_none fun g hg ↦ hex g (List.mem_append_right _ hg),
      byteAt_none fun g hg ↦ hex g (List.mem_append_left _ hg)]

theorem bytesOf_of {s : Stop} {a : BitVec 64} {bs : List UInt8} (h : bytesOfB s a bs = true) :
    bytesOf s.data.dmem a bs.length = bs := by
  simp only [bytesOfB, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, bytesOf, Stop.dmem_data]
  simp only [toMem_get? h.1, List.length_map, List.length_range]

end

end ProverX64V3Clmul.Runtime.RealRun
