module

public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaimOf
public import ProverX64V3Clmul.Runtime.RealRun.FoldGroupAt
import ProverAsm.Heavy

/-!
# `FoldGroupAt.lean`'s checks give `FoldGroupPre`

`foldGroupPre_of`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.FoldGroup LeanVM.Parameters
open ProverAsm.Statement.Commit (off UsizeAt KsAt)
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

section
variable {s : Stop} {N : Nat}

theorem foldWord_at {a : BitVec 64} {n o : Nat} (hm : mappedAtB s a n = true) (ho : o + 8 ≤ n) : UsizeAt s.data.dmem (off a o) (foldWord s a o) :=
  usizeAt_val (fits_of_mapped hm) fun i hi ↦ by
    have := mappedAt_of hm (o + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem foldWord_lt (hf : fits s.dataRegions = true) (a : BitVec 64) (o : Nat) : foldWord s a o < 2 ^ 64 := wordVal_lt hf _

theorem foldWord_word {a : BitVec 64} {n o : Nat} (hm : mappedAtB s a n = true) (ho : o + 8 ≤ n) : WordAt s.data.dmem (a + BitVec.ofNat 64 o) 8 (foldWord s a o) :=
  wordAt_val (fits_of_mapped hm) fun i hi ↦ by
    have := mappedAt_of hm (o + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem nibbles_of {nib : BitVec 64} {ws : Array E} (h : nibblesB s N nib ws = true) {e h' i : Nat} (he : e < 24 * N) (hh : h' < 2) (hi : i < 32) :
    s.data.dmem.get? (off nib (64 * e + 32 * h' + i)) = some ((ProverAsm.Mle.bitFoldNew ws).nibbles e h' i) := by
  rw [nibblesB, Bool.and_eq_true] at h
  have h3 := allBelow_iff.mp (allBelow_iff.mp (allBelow_iff.mp h.2 e he) h' hh) i hi
  unfold off
  rw [Stop.dmem_data, toMem_get? h.1]
  exact eq_of_beq h3

theorem slots_get (hN : N ≠ 8) {i : Nat} (hi : i < N / 8) : (foldSlots s N).getD i 0 = foldWord s (s.reg .r8) (8 * i) := by
  rw [foldSlots, ite_eq_right hN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

theorem slots_length (hN : N ∈ chunkCounts) : (foldSlots s N).length = N / 8 := by
  unfold foldSlots
  split
  · rename_i h; subst h; rfl
  · rw [List.length_map, List.length_range]

theorem foldArgs_of (hN : N ∈ chunkCounts) (h1 : (s.reg .rsp).toNat + 24 ≤ 2 ^ 64) (h2 : mappedAtB s (s.reg .rsp + 8#64) 16 = true)
    (h3 : N = 8 ∨ mappedAtB s (s.reg .r8) (8 * (N / 8)) = true ∧ NoWrap (s.reg .r8) (8 * (N / 8))) (h4 : N = 64 → (s.reg .r9).toNat = 8) :
    FoldArgs N (foldSlots s N) (foldStart s N) (foldOut s N) s.data := by
  have hl := slots_length (s := s) hN
  have hf := fits_of_mapped h2
  have w8 : WordAt s.data.dmem (s.reg .rsp + 8#64) 8 (foldWord s (s.reg .rsp) 8) := wordAt_val hf fun i hi ↦ mappedAt_of h2 i (by omega)
  have w16 : WordAt s.data.dmem (s.reg .rsp + 16#64) 8 (foldWord s (s.reg .rsp) 16) := wordAt_val hf fun i hi ↦ by
    have := mappedAt_of h2 (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (s.reg .rsp), show (8#64 + BitVec.ofNat 64 8 : BitVec 64) = 16#64 by decide] at this
  have out : ∀ o, (BitVec.ofNat 64 (foldWord s (s.reg .rsp) o)).toNat = foldWord s (s.reg .rsp) o := fun o ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldWord_lt hf _ _)]
  have arr : N ≠ 8 → NoWrap (s.reg .r8) (8 * (foldSlots s N).length) ∧ ∀ i < (foldSlots s N).length, UsizeAt s.data.dmem (off (s.reg .r8) (8 * i)) ((foldSlots s N).getD i 0) := fun h ↦ by
    have h3 := h3.resolve_left h
    rw [hl]
    exact ⟨h3.2, fun i hi ↦ by rw [slots_get h hi]; exact foldWord_at h3.1 (by omega)⟩
  refine ⟨hl, by rw [Stop.rsp_data]; exact h1, ?_⟩
  simp only [Stop.reg_data, Stop.rsp_data]
  simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, by rw [show foldOut s 8 = BitVec.ofNat 64 (foldWord s (s.reg .rsp) 8) from rfl, out]; exact w8⟩
  · exact ⟨(arr (by decide)).1, (arr (by decide)).2, rfl, by rw [show foldOut s 16 = BitVec.ofNat 64 (foldWord s (s.reg .rsp) 8) from rfl, out]; exact w8⟩
  · exact ⟨(arr (by decide)).1, (arr (by decide)).2, rfl, by rw [show foldOut s 32 = BitVec.ofNat 64 (foldWord s (s.reg .rsp) 8) from rfl, out]; exact w8⟩
  · exact ⟨by rw [hl]; exact h4 rfl, (arr (by decide)).1, (arr (by decide)).2, w8, by rw [show foldOut s 64 = BitVec.ofNat 64 (foldWord s (s.reg .rsp) 16) from rfl, out]; exact w16⟩

/-- Each slot's 64 words are inside `committed`, for the ghosts of `foldGroupPre_of`. -/
theorem foldSlots_of (h : foldSlotsB s N = true) : ∀ x ∈ foldSlots s N, x * (s.reg .rcx).toNat + foldStart s N + 64 ≤ (foldCs s).length := fun x hx ↦ by
  rw [foldCs, ksOf, List.length_map, List.length_range]
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- **`FoldGroupPre N S`** from `foldParts`. -/
theorem foldGroupPre_of [Kraken.Labels] {S : Nat} (h : (foldParts N S s).all (·.2 ()) = true) : FoldGroupPre N S (foldWs s N) (foldCs s) (s.reg .rcx).toNat (foldSlots s N) (foldStart s N) (foldOut s N) s.data := by
  simp only [foldParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨a0, a1, a2, ⟨⟨⟨⟨a3, a4⟩, a5⟩, a6⟩, a7⟩, a8, ⟨a9, b0⟩, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5, b6, ⟨b7, b8⟩, ⟨⟨b9, c0⟩, c1⟩, ⟨c2, c3⟩, c4, c5⟩ := h
  have hN : N ∈ chunkCounts := List.contains_iff_mem.mp a0
  have hf := fits_of_mapped a3
  have hcs : (foldCs s).length = (s.reg .rdx).toNat := by rw [foldCs, ksOf, List.length_map, List.length_range]
  have data : ∀ {p}, DataFp N (s.reg .rdi) (foldNib s) (s.reg .rsi) (foldCs s).length p → InRegions (foldData s N) p := fun {p} h ↦ by
    rw [hcs] at h
    simp only [foldData, inRegions_cons]
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (by rw [h]; unfold InRange; rw [BitVec.sub_self]; decide))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  have args : ∀ {p}, ArgsFp N s.data p → InRegions (foldArgR s N) p := fun {p} h ↦ by
    unfold ArgsFp at h
    rw [Stop.rsp_data, Stop.reg_data] at h
    rw [foldArgR, inRegions_cons]
    exact h.imp_right fun ⟨h8, h⟩ ↦ by rw [ite_eq_right h8]; exact ⟨_, List.mem_singleton_self _, h⟩
  have outR : ∀ {p}, InRange (foldOut s N) outBytes p → InRegions [(foldOut s N, outBytes)] p := fun h ↦ ⟨_, List.mem_singleton_self _, h⟩
  refine ⟨foldNib s, ?_⟩
  simp only [Stop.reg_data]
  refine ⟨stack_of a1, by rw [callRuleB, Bool.and_eq_true, decide_eq_true_eq] at a2; exact ⟨by rw [Stop.rsp_data]; exact a2.1, df_of a2.2⟩, by rw [foldWs, List.length_map, List.length_range], ⟨?_, ?_, ?_, noWrap_of a6, noWrap_of a7, fun e he h hh i hi ↦ nibbles_of a8 he hh hi⟩, ksAt_self a9 (noWrap_of b0), hcs.symm, trivial,
    foldArgs_of hN (of_decide_eq_true b1) b2 ?_ (of_decide_eq_true b4), fun x hx ↦ of_decide_eq_true (List.all_eq_true.mp b5 x hx), ?_, wordAt_of b7, noWrap_of b8, mappedAt_of b9, noWrap_of c0, by rw [Stop.rsp_data]; exact apart_of c1,
    fun p hp ↦ ?_, fun p hp hd ↦ regionsApart_of c4 p (args hp) (data hd), fun p hp hs ↦ offStack_of c5 p (outR hp) ?_⟩
  · rw [foldNib, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldWord_lt hf _ _)]
    exact foldWord_at a3 (by decide)
  · rw [← of_decide_eq_true a4]; exact foldWord_at a3 (by decide)
  · have := foldWord_at a3 (o := 48) (by decide)
    rwa [of_decide_eq_true a5] at this
  · rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at b3
    exact b3.imp_right fun h ↦ ⟨h.1, noWrap_of h.2⟩
  · have h := wordAt_of b6
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 0 (by decide))
    have h2 := h.2
    simp only [ProverAsm.Runtime.wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hy, Option.getD_some, pow_zero, mul_one, add_zero] at h2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hy
    rw [hy]
    exact congrArg some (UInt8.toNat_inj.mp h2)
  · have hr : InRegions (foldData s N ++ foldArgR s N) p := by rw [inRegions_append]; exact hp.imp data args
    exact ⟨offStack_of c2 p hr, fun h ↦ regionsApart_of c3 p hr (outR h)⟩
  · unfold scratch at hs
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs (by omega)

end

end

end ProverX64V3Clmul.Runtime.RealRun

#guard_axioms ProverX64V3Clmul.Runtime.RealRun.foldSlots_of
#guard_axioms ProverX64V3Clmul.Runtime.RealRun.foldGroupPre_of
