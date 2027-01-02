module

public import ProverX64V3Clmul.Whir.BasisTerms.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Example
public import ProverAsm.Mle.Loop

/-!
# `Terms::lift`'s blocks: a state with the precondition

One block of `1024` elements, one pattern and one ring of `32` rows of `32` whose tables and weights are zero, with `32768` bytes of stack. The premise of the contract's claims
(`ClaimPre`) holds of the state `exM words …`, for any address of the product's table above `2^20`, aligned to `32`, with `memset`'s GOT slot just after the table.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Contract.Whir (planar8 lookupTables)

@[expose] public section

/-- The state's words before the zeros: the chain (bytes `0` to `48`), the closure and what it captures (`48` to `160`), the pattern's entry (`160` to `176`) and the ring's (`176` to
`344`). -/
def exHead : List Nat :=
  [exB + 8, exB + 48, exB + 24, exB + 99808, 1024, 1024, exB + 56, exB + 40, exB + 104, exB + 128, exB + 128, exB + 152, exB + 104, 1, exB + 352, 1, 1, exB + 168, 1, 1024,
    exB + 352, 128, exB + 352, 32, 0, exB + 352, 32, 0, exB + 352, 16, 0, 0, 0, 0, 0, exB + 352, 8, 0, 0, 0, 0, 0, 1024]

/-- Then zeros: the tables and the weights from byte `352`, the buffer from `99808`, the worker's number at `124384`, and the stack. -/
def exWords : List Nat := exHead ++ List.replicate 19603 0

def exAt : BasisTermsAt where
  data := exP 0
  e := exP 8
  cl := exP 48
  v := exP 24
  base := exP 99808
  u := exP 56
  tp := exP 40
  gsv := exP 104
  npp := exP 128
  rv := exP 128
  blp := exP 152
  pp := exP 104
  gb := exP 352
  rb := exP 168
  tb _ := exP 352
  lp _ := exP 352
  hp _ := exP 352
  t0 _ := exP 352
  t1 _ := exP 352

def exRing : RingJ := ⟨List.replicate 32 0, List.replicate 32 0, Array.replicate 192 0, 0, 1024⟩
def exDat : Dat := ⟨[Array.replicate 1024 0], [0], [exRing]⟩

/-- The table, then the GOT slot. -/
def exTab [Kraken.Labels] : List UInt8 := (shuffle ++ shuffle) ++ (List.range 8).map (byteOf (Kraken.label! "memset").toBitVec)

end

public section

/-! ## The zeros -/

theorem zero_E {xs : List E} (h : ∀ x ∈ xs, x = 0) : ∀ b ∈ xs.flatMap E.toBytes, b = 0 := fun b hb ↦ by
  obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hb
  rw [h x hx] at hb
  have : ∀ b ∈ (0 : E).toBytes, b = 0 := by decide +kernel
  exact this b hb

theorem zero_rep {n : Nat} : ∀ x ∈ List.replicate n (0 : E), x = 0 := fun _ h ↦ List.eq_of_mem_replicate h

theorem getD_zero {n i : Nat} : (Array.replicate n (0 : E)).getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

theorem zero_look {w : Array E} (h : ∀ i, w.getD i 0 = 0) : ∀ x ∈ lookupTables w, x = 0 := fun x hx ↦ by
  obtain ⟨c, -, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    rw [ProverAsm.Mle.foldl_if_add_eq_sum]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [h]; split <;> rfl
  · simpa using hx

theorem zero_planar {n : Nat} : ∀ b ∈ planar8 (Array.replicate n 0), b = 0 := fun b hb ↦ by
  obtain ⟨_, -, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨_, -, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨k, -, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨_, -, hb⟩ := List.mem_flatMap.mp hb
  rw [getD_zero] at hb
  have h : ProverAsm.Contract.Whir.limbOf 0 k = 0 := by unfold ProverAsm.Contract.Whir.limbOf; split <;> [rfl; (split <;> rfl)]
  rw [h] at hb
  have : ∀ b ∈ (0 : K).toBytes, b = 0 := by decide +kernel
  exact this b hb

theorem ex_len : exWords.length = 19646 := by rw [exWords, List.length_append, List.length_replicate]; rfl

theorem ex_tail {s : Nat} (h : 43 ≤ s) : exWords.getD s 0 = 0 := by
  rw [exWords, List.getD_append_right _ _ _ _ (show exHead.length ≤ s from h), List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem ex_head {s : Nat} (h : s < 43) : exWords.getD s 0 = exHead.getD s 0 := List.getD_append _ _ _ _ (show s < exHead.length from h)

/-- **The precondition holds in a state**, for a claim of a pool of two threads. -/
theorem basisTerms_example [Kraken.Labels] (h20 : 2 ^ 20 ≤ (addrOf ".LCPI668_0").toNat) (h32 : (addrOf ".LCPI668_0").toNat % 32 = 0)
    (h64 : (addrOf ".LCPI668_0").toNat + 40 ≤ 2 ^ 64) (hg : gotAddr "memset" = addrOf ".LCPI668_0" + BitVec.ofNat 64 32) (vt : BitVec 64) (entry : Int64) :
    ClaimOf 2 ((basisTermsJob exAt exDat 1).job vt entry).tasks ⟨0, 1, 0⟩ ∧
      ClaimPre 32768 ((basisTermsJob exAt exDat 1).job vt entry) (exP 124384) (basisTermsJob exAt exDat 1).ChunkInv
        (basisTermsJob exAt exDat 1).Bytes (fun _ _ ↦ True) ⟨0, 1, 0⟩ (exM exWords (addrOf ".LCPI668_0") exTab 157160 0 1) := by
  have len := ex_len
  have hw : exB + 8 * exWords.length ≤ 2 ^ 20 := by rw [len]; decide
  have hl : exTab.length = 40 := rfl
  have hb : (addrOf ".LCPI668_0").toNat + exTab.length ≤ 2 ^ 64 := by omega
  have W : ∀ s v, s < 43 ∧ exHead.getD s 0 = v ∧ v < 2 ^ 64 → WordAt (exMem exWords (addrOf ".LCPI668_0") exTab) (exP (8 * s)) 8 v := fun s v h ↦
    ex_word hw h20 hb (by rw [len]; omega) ((ex_head h.1).trans h.2.1) h.2.2
  have R : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 64 ∧ 0 < n → ∀ {p : BitVec 64}, InRange (exP o) n p → exB + o ≤ p.toNat ∧ p.toNat < exB + o + n :=
    fun h _ hp ↦ (in_ex h.1 h.2).mp hp
  have hB : exB = 65536 := rfl
  have tb : BytesAt (exMem exWords (addrOf ".LCPI668_0") exTab) (addrOf ".LCPI668_0") exTab := ex_label hb
  have eg : (gotAddr "memset").toNat = (addrOf ".LCPI668_0").toNat + 32 := by rw [hg, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hT : ∀ {p : BitVec 64}, InRange (addrOf ".LCPI668_0") 32 p ∨ InRange (gotAddr "memset") 8 p → 2 ^ 20 ≤ p.toNat := fun hp ↦ by
    rcases hp with hp | hp <;> have := (inRange_iff (by omega)).mp hp <;> omega
  have N : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 20 → NoWrap (exP o) n := fun {o n} h ↦ by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  -- zeros
  have Z : ∀ {bs : List UInt8}, (∀ b ∈ bs, b = 0) → bs.length ≤ 99456 → BytesAt (exMem exWords (addrOf ".LCPI668_0") exTab) (exP 352) bs := fun {bs} h0 hn i hi ↦ by
    rw [h0 _ (List.getElem_mem hi), show exP 352 + BitVec.ofNat 64 i = exP (352 + i) by rw [← BitVec.ofNat_add, Nat.add_assoc], ex_get hw h20 hb (by rw [len]; omega), exByte,
      ex_tail (by omega), Nat.zero_div]
    rfl
  have sz : ∀ i, (exRing.w.extract 0 128).getD i 0 = 0 ∧ (exRing.w.extract 128 192).getD i 0 = 0 := fun i ↦ by
    refine ⟨?_, ?_⟩ <;> rw [exRing, Array.extract_replicate] <;> exact getD_zero
  -- the objects and the tables
  have hobj : ∀ o ∈ objs exAt exDat, (∃ s, o.1 = exP (8 * s) ∧ s + o.2.length ≤ 43 ∧ 0 < o.2.length ∧ ∀ i < o.2.length, exHead.getD (s + i) 0 = o.2.getD i 0 ∧ o.2.getD i 0 < 2 ^ 64) ∨
      o = (gotAddr "memset", [(Kraken.label! "memset").toBitVec.toNat]) := fun o ho ↦ by
    have ho : o ∈ [(exP 48, [(exP 56).toNat]), (exP 56, [(exP 40).toNat, (exP 104).toNat, (exP 128).toNat, (exP 128).toNat, (exP 152).toNat]), (exP 96, [(exP 104).toNat, 1]),
        (exP 112, [(exP 352).toNat, 1]), (exP 128, [1]), (exP 136, [(exP 168).toNat, 1]), (exP 152, [1024]), (gotAddr "memset", [(Kraken.label! "memset").toBitVec.toNat]),
        (exP 160, [(exP 352).toNat, 128]), (exP 176, [(exP 352).toNat, 32]), (exP 200, [(exP 352).toNat, 32]), (exP 224, [(exP 352).toNat, 16]), (exP 280, [(exP 352).toNat, 8]),
        (exP 328, [0, 1024])] := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨6, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨7, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨12, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨14, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨16, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨17, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨19, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inr rfl
    · exact .inl ⟨20, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨22, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨25, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨28, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨35, rfl, by decide, by decide, by decide +kernel⟩
    · exact .inl ⟨41, rfl, by decide, by decide, by decide +kernel⟩
  have hl24 : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length := fun xs ↦ by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
  have hblk : ∀ b ∈ blks exAt exDat, (b.1 = exP 352 ∧ (∀ x ∈ b.2, x = 0) ∧ b.2.length ≤ 99456 ∧ 0 < b.2.length) ∨ b = (addrOf ".LCPI668_0", shuffle ++ shuffle) := fun b hb ↦ by
    have hb : b ∈ [(addrOf ".LCPI668_0", shuffle ++ shuffle), (exP 352, ([0] : List E).flatMap E.toBytes), (exP 352, planar8 (Array.replicate 1024 0)),
        (exP 352, (List.replicate 32 (0 : E)).flatMap E.toBytes), (exP 352, (List.replicate 32 (0 : E)).flatMap E.toBytes),
        (exP 352, (lookupTables (exRing.w.extract 0 128)).flatMap E.toBytes), (exP 352, (lookupTables (exRing.w.extract 128 192)).flatMap E.toBytes)] := hb
    have lk : ∀ w : Array E, (lookupTables w).length = 259 * (w.size / 8) := fun w ↦ by simp [lookupTables, List.length_flatMap, Nat.mul_comm]
    have hz : exRing.w.size = 192 := Array.size_replicate
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl ⟨rfl, zero_E (by simp), by rw [hl24]; decide, by rw [hl24]; decide⟩
    · have : (planar8 (Array.replicate 1024 0)).length = 24576 := by simp [planar8, List.length_flatMap, length_kBytes]
      exact .inl ⟨rfl, by dsimp only; exact zero_planar, by rw [this]; omega, by rw [this]; omega⟩
    · exact .inl ⟨rfl, zero_E zero_rep, by rw [hl24, List.length_replicate]; decide, by rw [hl24, List.length_replicate]; decide⟩
    · exact .inl ⟨rfl, zero_E zero_rep, by rw [hl24, List.length_replicate]; decide, by rw [hl24, List.length_replicate]; decide⟩
    · exact .inl ⟨rfl, by dsimp only; exact zero_E (zero_look fun i ↦ (sz i).1), by rw [hl24, lk, Array.size_extract, hz]; omega, by rw [hl24, lk, Array.size_extract, hz]; omega⟩
    · exact .inl ⟨rfl, by dsimp only; exact zero_E (zero_look fun i ↦ (sz i).2), by rw [hl24, lk, Array.size_extract, hz]; omega, by rw [hl24, lk, Array.size_extract, hz]; omega⟩
  -- what the claim reads is below the buffer, or at the labels
  have hR : ∀ p, (basisTermsJob exAt exDat 1).Reads p → p.toNat < exB + 99808 ∨ 2 ^ 20 ≤ p.toNat := fun p hp ↦ by
    rcases hp with (hp | hp | hp) | ⟨o, ho, hp⟩ | ⟨b, hb', hp⟩
    · have := R (o := 0) (n := 8) (by decide) hp; omega
    · have := R (o := 8) (n := 16) (by decide) hp; omega
    · have := R (o := 24) (n := 24) (by decide) hp; omega
    · rcases hobj o ho with ⟨s, h1, h2, h3, -⟩ | rfl
      · rw [h1] at hp
        have := R (o := 8 * s) (n := 8 * o.2.length) ⟨by omega, by omega⟩ hp; omega
      · exact .inr (hT (.inr hp))
    · rcases hblk b hb' with ⟨h1, -, h2, h3⟩ | rfl
      · rw [h1] at hp
        have := R (o := 352) (n := b.2.length) ⟨Nat.le_trans (Nat.add_le_add_left h2 _) (by decide), h3⟩ hp; omega
      · exact .inr (hT (.inl hp))
  have hO : ∀ p, (basisTermsJob exAt exDat 1).Out p → exB + 99808 ≤ p.toNat ∧ p.toNat < exB + 124384 := fun p hp ↦ by
    have := R (o := 99808) (n := 24 * (1024 * 1)) (by decide) hp; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ (1024 + 1024 - 1) / 1024 by decide, show 0 < 2 by decide⟩, rfl, rfl, rfl,
    ⟨show 32768 ≤ (exP 157160).toNat by decide, show (exP 157160).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩, show (exP 157160).toNat % 16 = 8 by decide, fun p hp hJ ↦ ?_,
    ex_word (s := 15548) (v := 0) hw h20 hb (by rw [len]; decide) (ex_tail (by decide)) (by decide), ?_, trivial, rfl⟩
  · show Mapped (exMem exWords (addrOf ".LCPI668_0") exTab) (exP 157160 - 32768#64) 32776
    rw [show exP 157160 - 32768#64 = exP 124392 by decide]
    exact ex_mapped hw h20 hb (by rw [len])
  · have hp : InRange (exP 157160 - 32768#64) 32776 p := hp
    rw [show exP 157160 - 32768#64 = exP 124392 by decide] at hp
    have h1 := R (o := 124392) (n := 32776) (by decide) hp
    rcases hJ with hJ | hJ
    · have := hR p hJ; omega
    · have := hO p hJ; omega
  · refine ⟨W 0 (exB + 8) (by decide +kernel), W 1 (exB + 48) (by decide +kernel), W 2 (exB + 24) (by decide +kernel), W 3 (exB + 99808) (by decide +kernel), W 4 1024 (by decide +kernel),
      W 5 1024 (by decide +kernel),
      show 0 < 1024 by decide, ⟨N (o := 0) (by decide), N (o := 8) (by decide), N (o := 24) (by decide)⟩,
      ex_mapped (o := 99808) (n := 24 * (1024 * 1)) hw h20 hb (by rw [len]; decide), show (exP 99808).toNat + 24 * (1024 * 1) < 2 ^ 64 by decide, fun p ho hr ↦ ?_,
      ⟨fun o ho ↦ ?_, fun b hb' ↦ ?_, h32, fun _ _ ↦ show (exP 352).toNat % 32 = 0 by decide, ?_⟩⟩
    · have h1 := hO p ho
      have h2 := hR p hr
      omega
    · rcases hobj o ho with ⟨s, h1, h2, h3, h4⟩ | rfl
      · rw [h1]
        refine ⟨N (by omega), fun i hi ↦ ?_⟩
        rw [show exP (8 * s) + BitVec.ofNat 64 (8 * i) = exP (8 * (s + i)) by rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)]
        exact W (s + i) _ ⟨by omega, h4 i hi⟩
      · refine ⟨by show (gotAddr "memset").toNat + 8 * 1 ≤ 2 ^ 64; omega, fun i hi ↦ ?_⟩
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        refine wordAt_of_bytes fun i hi ↦ ?_
        rw [hg, add_ofNat_add, add_ofNat_add]
        refine (tb (32 + (8 * 0 + i)) (by omega)).trans ?_
        refine congrArg some ((List.getElem_append_right (show (shuffle ++ shuffle).length ≤ 32 + (8 * 0 + i) from Nat.le_add_right 32 _)).trans ?_)
        rw [List.getElem_map, List.getElem_range]
        congr 1; show 32 + (8 * 0 + i) - 32 = i; omega
    · rcases hblk b hb' with ⟨h1, h2, h3, -⟩ | rfl
      · rw [h1]; exact ⟨N (Nat.le_trans (Nat.add_le_add_left h3 _) (by decide)), Z h2 h3⟩
      · refine ⟨by show (addrOf ".LCPI668_0").toNat + 32 ≤ 2 ^ 64; omega, fun i hi ↦ ?_⟩
        have hi : i < 32 := hi
        refine (tb i (by omega)).trans ?_
        exact congrArg some (List.getElem_append_left (show i < (shuffle ++ shuffle).length from hi))
    · refine ⟨show 176 * 1 < 2 ^ 64 by decide, fun i hi ↦ ?_, rfl, fun r hr ↦ ?_⟩
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        exact Array.size_replicate
      · obtain rfl : r = exRing := List.mem_singleton.mp hr
        exact ⟨Nat.dvd_zero _, Nat.dvd_refl _, show 0 + 1024 ≤ 1024 * 1 by decide, by simp [exRing], by simp [exRing], by simp [exRing], .inl (by simp [exRing]), Array.size_replicate⟩

#guard_axioms basisTerms_example

end

end ProverX64V3Clmul.Whir.BasisTerms
