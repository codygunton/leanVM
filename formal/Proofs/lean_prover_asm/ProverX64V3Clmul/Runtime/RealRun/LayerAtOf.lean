module

public import ProverX64V3Clmul.Runtime.RealRun.ProveAtOf
public import ProverX64V3Clmul.Runtime.RealRun.LayerAt
import ProverAsm.Heavy

/-!
# `LayerAt.lean`'s checks give the premises of C9.05

`layerWitness_of`: from `layerParts`, the premises on the shape, the column, the inputs, the arguments, the stack, the witness in memory and its bytes `R`, as `LayerReturnsStates` lists them.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Witness ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement (NatAt VecAt leBytes)
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

/-! ## Words and states -/

theorem packU_bit (f : Nat → UInt64) : ∀ n ≤ 64, ∀ b < 64, (packU f n).toBitVec.getLsbD b = (decide (b < n) && (f b).toBitVec.getLsbD 0)
  | 0, _, b, _ => by simp [packU]
  | n + 1, hn, b, hb => by
    have hn' : (UInt64.ofNat n).toBitVec.toNat % 64 = n := by
      rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    rw [packU, UInt64.toBitVec_or, BitVec.getLsbD_or, packU_bit f n (by omega) b hb, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and]
    have e : ((f n).toBitVec &&& (1 : UInt64).toBitVec) <<< ((UInt64.ofNat n).toBitVec % 64) = ((f n).toBitVec &&& 1#64) <<< n := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_umod]
      exact congrArg _ hn'
    rw [e, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_one]
    by_cases h : b < n
    · simp [h, show b < n + 1 by omega]
    · by_cases h' : b = n
      · subst h'; simp [hb]
      · simp [h, show ¬ b < n + 1 by omega, show b - n ≠ 0 by omega]

theorem sliceWord_bit (img : Array KeccakState) {j w b : Nat} (hb : b < 64) : (sliceWord img j w).toBitVec.getLsbD b = bitOf (img.getD (64 * w + b) zeroState) j := by
  rw [sliceWord, packU_bit _ 64 le_rfl b hb, UInt64.toBitVec_shiftRight]
  have e : (UInt64.ofNat (j % 64)).toBitVec.toNat % 64 = j % 64 := by
    rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  rw [decide_eq_true hb, Bool.true_and, BitVec.ushiftRight_eq', BitVec.toNat_umod, show (64 : BitVec 64).toNat = 64 from rfl, e, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  rfl

theorem roundsOf_succ {r : Nat} (hr : r < 24) (a : KeccakState) : roundsOf 0 (r + 1) a = Keccak.round (roundsOf 0 r a) (keccakRC.getD r 0) := by
  have hl : r < keccakRC.length := hr
  rw [roundsOf, roundsOf, List.drop_zero, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rfl

theorem eachRound_of {f : Nat → Array KeccakState → Bool} {base : Array KeccakState} :
    ∀ n r, r + n ≤ 24 → eachRoundB f r n (base.map (roundsOf 0 r)) = true → ∀ i < n, f (r + i) (base.map (roundsOf 0 (r + i))) = true
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, r, hr, h, i, hi => by
    rw [eachRoundB, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · have h2 := h.2
      rw [Array.map_map, show ((fun a ↦ Keccak.round a (keccakRC.getD r 0)) ∘ roundsOf 0 r) = roundsOf 0 (r + 1) from funext fun a ↦ (roundsOf_succ (by omega) a).symm] at h2
      have := eachRound_of n (r + 1) (by omega) h2 i (by omega)
      rwa [show r + 1 + i = r + (i + 1) by omega] at this

theorem image_succ (a : KeccakState) (r : Nat) : imageState a (r + 1) = Keccak.linear (roundsOf 0 r a) := by
  rw [imageState, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]

theorem image_comp (r : Nat) : (fun a ↦ imageState a (r + 1)) = Keccak.linear ∘ roundsOf 0 r := by
  funext a
  rw [image_succ, Function.comp_apply]

/-- The sliced words of the states `base` at round `r`. -/
theorem blockWords_of {rg : Region} {o blocks g : Nat} {base : Array KeccakState} (h : blockWordsB rg o blocks g base = true) {r : Nat} (hr : r ≤ 24) :
    slicedB rg (o + 8 * ((r * blocks + g) * 12800)) (base.map fun a ↦ imageState a r) = true := by
  rw [blockWordsB, Bool.and_eq_true] at h
  rcases r with _ | r
  · rw [show (fun a ↦ imageState a 0) = id from rfl, Array.map_id, Nat.zero_mul, Nat.zero_add]
    exact h.1
  · have h2 : eachRoundB (fun r cur ↦ slicedB rg (o + 8 * (((r + 1) * blocks + g) * 12800)) (cur.map Keccak.linear)) 0 24 (base.map (roundsOf 0 0)) = true := by
      rw [show roundsOf 0 0 = id from rfl, Array.map_id]; exact h.2
    have := eachRound_of 24 0 le_rfl h2 r (by omega)
    rw [Nat.zero_add, Array.map_map] at this
    rw [image_comp]
    exact this

theorem byte_of_word (x : UInt64) {t : Nat} (ht : t < 8) : (x >>> UInt64.ofNat (8 * t)).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ t) := by
  apply UInt8.toNat_inj.mp
  have e : (UInt64.ofNat (8 * t)).toNat % 64 = 8 * t := by rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 2 ^ (8 * t) = 256 ^ t by rw [Nat.pow_mul]]

/-! ## An extent in memory -/

section
variable {s : Stop} {rd : List (BitVec 64 × Nat)}

/-- **The words of an extent**: word `k` of round `r` of block `g` is at its place, with the bits of the states' image. -/
theorem extentWords_at {a : BitVec 64} {blocks : Nat} {base : Nat → Array KeccakState} (h : extentWordsB s a blocks base = true) {r g j w : Nat} (hr : r ≤ 24) (hg : g < blocks) (hj : j < 1600) (hw : w < 8) :
    ∀ t < 8, s.data.dmem.get? (bufAt s a + BitVec.ofNat 64 (8 * ((r * blocks + g) * 12800 + (8 * j + w))) + BitVec.ofNat 64 t) =
      some ((leBytes 8 (sliceWord ((base g).map fun x ↦ imageState x r) j w).toNat).getD t 0) := by
  intro t ht
  rw [extentWordsB, Bool.and_eq_true] at h
  obtain ⟨hf, h⟩ := h
  have hb : (r * blocks + g) * 12800 + (8 * j + w) < 320000 * blocks := by
    have : r * blocks + g < 25 * blocks := by
      have := Nat.mul_le_mul_right blocks hr
      omega
    omega
  split at h
  · rename_i rg hrg
    have h1 := blockWords_of (allBelow_iff.mp h g hg) hr
    have h2 := allBelow_iff.mp (allBelow_iff.mp (allBelow_iff.mp h1 j hj) w hw) t ht
    have hlt : (bufAt s a).toNat + 8 * (320000 * blocks) ≤ 2 ^ 64 := by
      unfold wholeOf at hrg
      split at hrg
      · rename_i g' hg'
        split at hrg
        · have := of_decide_eq_true (List.all_eq_true.mp hf _ (List.mem_of_find?_eq_some hg'))
          omega
        · cases hrg
      · cases hrg
    have e : (bufAt s a + BitVec.ofNat 64 (8 * ((r * blocks + g) * 12800 + (8 * j + w))) + BitVec.ofNat 64 t).toNat = (bufAt s a).toNat + (8 * ((r * blocks + g) * 12800 + (8 * j + w)) + t) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Stop.dmem_data, toMem_get? hf, e, byteAt_whole hrg (by omega)]
    have h3 := beq_iff_eq.mp h2
    rw [show (bufAt s a).toNat - rg.base + (8 * ((r * blocks + g) * 12800 + (8 * j + w)) + t) = (bufAt s a).toNat - rg.base + 8 * ((r * blocks + g) * 12800) + 8 * (8 * j + w) + t by omega, h3, byte_of_word _ ht]
    rw [leBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
    exact congrArg some (UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]))
  · rw [beq_iff_eq] at h; omega

theorem natAt_of_bytes {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : UInt64} (h : ∀ t < 8, d.get? (a + BitVec.ofNat 64 t) = some ((leBytes 8 x.toNat).getD t 0)) (hr : ∀ t < 8, R (a + BitVec.ofNat 64 t)) :
    NatAt R d a 8 x.toNat := by
  have hl : ∀ n, (leBytes 8 n).length = 8 := fun n ↦ by simp [leBytes]
  refine ⟨Nat.lt_of_lt_of_eq x.toNat_lt (by norm_num), fun i hi ↦ ?_, fun i hi ↦ hr i (by rwa [hl] at hi)⟩
  rw [h i (by rwa [hl] at hi), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **`ExtentAt`** of the extent `x`, whose words have the bits of the states' images. -/
theorem extentIs_of {a : BitVec 64} {x : Extent} {base : Nat → Array KeccakState} (h1 : extentIsB s rd a x.first x.blocks = true) (h2 : extentWordsB s a x.blocks base = true)
    (hx : ∀ r ≤ 24, ∀ g < x.blocks, ∀ j < 1600, ∀ w < 8, ∀ b < 64, (x.words ((r * x.blocks + g) * 12800 + (8 * j + w))).toBitVec.getLsbD b = bitOf (imageState ((base g).getD (64 * w + b) zeroState) r) j)
    (hs : ∀ g < x.blocks, (base g).size = 512) : ExtentAt (InRegions rd) s.data.dmem a x := by
  simp only [extentIsB, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h1
  have f1 := wordR_of a3
  have f2 := wordR_of a5
  rw [show wordVal s (a + BitVec.ofNat 64 24) 8 = x.first from a4] at f1
  rw [show wordVal s (a + BitVec.ofNat 64 32) 8 = x.blocks from a6] at f2
  refine ⟨vecR_of a1 (by rw [List.length_map, List.length_range, a2]; rfl) fun i hi _ hr ↦ ?_, f1, f2⟩
  rw [List.length_map, List.length_range] at hi
  have hi : i < 320000 * x.blocks := hi
  rw [List.getElem_map, List.getElem_range]
  have hB : 0 < x.blocks := by omega
  -- the round, the block, the position and the word of `i`
  have hq : i / 12800 < 25 * x.blocks := by omega
  have hr' : i / 12800 / x.blocks ≤ 24 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq))
  have hg : i / 12800 % x.blocks < x.blocks := Nat.mod_lt _ hB
  have ei : (i / 12800 / x.blocks * x.blocks + i / 12800 % x.blocks) * 12800 + (8 * (i % 12800 / 8) + i % 12800 % 8) = i := by
    rw [Nat.mul_comm (i / 12800 / x.blocks), Nat.div_add_mod]; omega
  have hj : i % 12800 / 8 < 1600 := by omega
  have hw : i % 12800 % 8 < 8 := by omega
  have hb := extentWords_at h2 hr' hg hj hw
  have hv : sliceWord ((base (i / 12800 % x.blocks)).map fun y ↦ imageState y (i / 12800 / x.blocks)) (i % 12800 / 8) (i % 12800 % 8) = x.words i := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := hx _ hr' _ hg _ hj _ hw b hb
    rw [ei] at this
    rw [sliceWord_bit _ hb, this]
    have hk : 64 * (i % 12800 % 8) + b < (base (i / 12800 % x.blocks)).size := by rw [hs _ hg]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hk]
    rfl
  rw [ei, hv] at hb
  exact natAt_of_bytes hb hr

end

/-! ## The column and its inputs -/

theorem layCol_word {e : Stop} {i : Nat} (hi : i < (e.reg .r9).toNat) : ProverAsm.Model.KeccakGkr.Witness.colBuf (layCol e) i = UInt64.ofNat (wordVal e (e.reg .r8 + BitVec.ofNat 64 (8 * i)) 8) := by
  rw [ProverAsm.Model.KeccakGkr.Witness.colBuf, layCol, ksOf, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem layInputs_get {e s : Stop} {x : Nat} (hx : x < layWritten e * 512) : inputOf (layInputs e s) x = layState e (layShape s).n x := by
  rw [inputOf, layInputs, Array.getElem?_ofFn, dite_eq_left hx]
  rfl

theorem layState_lane (e : Stop) (n x : Nat) {l : Nat} (hl : l < 25) : Keccak.lane (layState e n x) l = UInt64.ofNat (wordVal e (e.reg .r8 + BitVec.ofNat 64 (8 * (l * n + x))) 8) := by
  rw [lane_eq _ hl, layState, Vector.getElem_ofFn]

/-- **The premises of C9.05**, from `layerParts`. -/
theorem layerWitness_of {e s : Stop} (h : (layerParts e s).all (·.2 ()) = true) :
    let shape := layShape s; let W := (layInstances e + 511) / 512 * 512; let inputs := layInputs e s; let col := layCol e; let w := reg s.data .rdi
    shape.Valid ∧ (∀ l < 25, ∀ x < W, ProverAsm.Model.KeccakGkr.Witness.colBuf col (l * shape.n + x) = Keccak.lane (inputOf inputs x) l) ∧ (∀ x, W ≤ x → inputOf inputs x = zeroState) ∧
      (reg s.data .rsi).toNat ≤ 24 ∧ (reg s.data .rdx).toNat < shape.nBlocks ∧ StackOk s.data 16 ∧ s.data.df = false ∧
      WitnessMAt (InRegions (layRd e s)) s.data.dmem w (fromCommitted shape (layInstances e) (ProverAsm.Model.KeccakGkr.Witness.colBuf col) fun _ ↦ 0) ∧ NoWrap w 88 ∧
      (∀ i < 88, InRegions (layRd e s) (w + BitVec.ofNat 64 i) ∧ (s.data.dmem.get? (w + BitVec.ofNat 64 i)).isSome) ∧ (∀ p, InRegions (layRd e s) p → (s.data.dmem.get? p).isSome) ∧
      ∀ p, scratchRet s.data 16 p → ¬ InRegions (layRd e s) p := by
  simp only [layerParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5, ⟨b6, b7⟩, ⟨b8, b9⟩, c1, c2, c3, c4⟩ := h
  have hv : (layShape s).Valid := ⟨of_decide_eq_true a1, of_decide_eq_true a2, of_decide_eq_true a3⟩
  obtain ⟨f1, f2⟩ := of_decide_eq_true a4
  have hcol : ∀ l < 25, ∀ x < (layInstances e + 511) / 512 * 512, ProverAsm.Model.KeccakGkr.Witness.colBuf (layCol e) (l * (layShape s).n + x) = Keccak.lane (inputOf (layInputs e s) x) l := fun l hl x hx ↦ by
    have hx : x < layWritten e * 512 := hx
    have hm := Nat.mul_le_mul_right (layShape s).n (show l + 1 ≤ 25 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [layInputs_get hx, layState_lane e _ _ hl, layCol_word (by omega)]
  have hpad : ∀ x, (layInstances e + 511) / 512 * 512 ≤ x → inputOf (layInputs e s) x = zeroState := fun x hx ↦ inputOf_ge (by rw [layInputs, Array.size_ofFn]; exact hx)
  have hn := (layShape s).n_eq hv
  have hW : layWritten e ≤ (layShape s).nBlocks := by omega
  have layer := fun {r g j w b : Nat} (hr : r ≤ 24) (hg : g < (layShape s).nBlocks) (hj : j < 1600) (hw : w < 8) (hb : b < 64) ↦ fromCommitted_layer hv (fun _ ↦ 0) hcol hpad hr hg hj hw hb
  have hf := fits_of_mapped c2
  have n24 := wordR_of b6
  rw [show wordVal s (s.reg .rdi + BitVec.ofNat 64 80) 8 = layWritten e from of_decide_eq_true b7] at n24
  refine ⟨hv, hcol, hpad, ?_, ?_, stack_of a7, df_of a8, ?_, ?_, ?_, fun p hp ↦ isSome_of_all c3 hp, fun p hs hp ↦ offStack_of c4 p hp hs⟩
  · rw [Stop.reg_data]; exact of_decide_eq_true a5
  · rw [Stop.reg_data]; exact of_decide_eq_true a6
  · rw [Stop.reg_data]
    refine ⟨?_, ?_, wordR_of b8, wordR_of b9, n24⟩
    · rw [fromCommitted_extents]
      refine vecR_of b1 (of_decide_eq_true b2).symm fun i hi _ _ ↦ ?_
      obtain rfl : i = 0 := by simpa using hi
      refine extentIs_of (base := fun g ↦ Array.ofFn (n := 512) fun i ↦ layState e (layShape s).n (g * 512 + i)) b3 b4 (fun r hr g hg j hj w hw b hb ↦ ?_) fun g _ ↦ Array.size_ofFn
      have hg : g < layWritten e := hg
      have := layer hr (Nat.lt_of_lt_of_le hg hW) hj hw hb
      rw [layer_extent (fromCommitted_extents _ _ _ _) (Nat.not_le.mpr hg) (by show g < 0 + layWritten e; omega)] at this
      have hk : 64 * w + b < 512 := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk, Option.getD_some, ← layInputs_get (s := s) (show g * 512 + (64 * w + b) < layWritten e * 512 by omega)]
      exact this
    · by_cases hlt : layWritten e < (layShape s).nBlocks
      · rw [ite_eq_left hlt, Bool.and_eq_true] at b5
        obtain ⟨x, lanes, hp, hx1, hx2, -, -⟩ := padding_spec hv (fun _ ↦ 0) hlt
        have hpf : (fromCommitted (layShape s) (layInstances e) (ProverAsm.Model.KeccakGkr.Witness.colBuf (layCol e)) fun _ ↦ 0).padding = some x := by
          show ((padding (layShape s) (layWritten e) fun _ ↦ 0).map (·.1)) = _
          rw [hp]; rfl
        rw [hpf]
        refine extentIs_of (base := fun _ ↦ Array.replicate 512 zeroState) (by rw [hx1, hx2]; exact b5.1) (by rw [hx2]; exact b5.2) (fun r hr g hg j hj w hw b hb ↦ ?_) fun _ _ ↦ Array.size_replicate
        rw [hx2] at hg ⊢
        obtain rfl : g = 0 := by omega
        have := layer (g := layWritten e) hr hlt hj hw hb
        rw [layer_padding hpf (g := layWritten e) (Nat.le_refl _), Extent.round, hx1, hx2, Nat.add_sub_cancel, hpad _ (by show layWritten e * 512 ≤ _; omega)] at this
        have hk : 64 * w + b < 512 := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hk, Option.getD_some, Nat.add_zero]
        exact this
      · rw [ite_eq_right hlt, Bool.and_eq_true] at b5
        have hpf : (fromCommitted (layShape s) (layInstances e) (ProverAsm.Model.KeccakGkr.Witness.colBuf (layCol e)) fun _ ↦ 0).padding = none := by
          show ((padding (layShape s) (layWritten e) fun _ ↦ 0).map (·.1)) = _
          rw [padding, ite_eq_right hlt]; rfl
        rw [hpf]
        have := wordR_of b5.1
        rw [show wordVal s (layPad s) 8 = ProverAsm.Statement.vecNoneTag from of_decide_eq_true b5.2] at this
        exact this
  · rw [Stop.reg_data]; exact noWrap_of c1
  · rw [Stop.reg_data]
    refine fun i hi ↦ ⟨?_, mappedAt_of c2 i hi⟩
    rw [layRd, List.append_assoc, List.append_assoc, inRegions_append]
    exact .inl ⟨_, List.mem_singleton_self _, inRange_off hi⟩

end

end ProverX64V3Clmul.Runtime.RealRun

#guard_axioms ProverX64V3Clmul.Runtime.RealRun.layerWitness_of
