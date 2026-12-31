module

public import ProverAsm.Model.End.CallShape
public import ProverX64V3Clmul.Execute.ExecOnce.SegCall1229
public import ProverX64V3Clmul.Execute.ExecOnce.SrcCall
public import ProverAsm.Model.End.Repr
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverX64V3Clmul.Shim.EntryImage
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# What the interpreters' calls take, from `execute_once`'s own entry (x86-64)

`EntrySeg` for a call `c` whose program and witness are laid out as the pinned build does (`shimRepr`), from the facts
of `c`'s entry alone. The witness's blocks are its elements' (`elemsBlocks`), or any blocks that hold the witness (`WitnessIn`); the caller's
`Vec<Lanes>` has length `0` and any buffer.

- `shimRepr_cap`: a witness element's columns are within their capacity;
- `witOf_slice`: the witness's array (`WitOf`);
- `witSrc_seed`, `witSrc_in`: the witness's columns are in the elements' blocks, or in the blocks that hold it (`WitSrc`);
- `entrySeg_seed`: `EntrySeg`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (SliceAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (restrict restrict_eq)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open LeanVM.Parameters (E)

public section

/-- Two offsets, one after the other. -/
private theorem off_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The columns of a witness element are within their capacity**, the word at `24`. -/
theorem shimRepr_cap [CallShape] {d : DataMem} {e : BitVec 64} {x : String × List (List E)} (h : callRepr.witnessElem d e x) :
    ∃ cap, WordAt d (e + 24#64) 8 cap ∧ x.2.length ≤ cap := by
  have h : ProverAsm.Model.End.Repr.ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x := h
  obtain ⟨hm, -, hc⟩ := h
  obtain ⟨-, -, hle, -⟩ := hc
  refine ⟨_, ⟨fun i hi ↦ ?_, rfl⟩, ?_⟩
  · have h1 := hm (24 + i) (by omega)
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off_add, ← restrict_eq h1]
    exact h1
  · refine Nat.le_trans hle (Nat.le_of_eq ?_)
    refine (ProverAsm.Model.End.Repr.wordOf_agree fun i hi ↦ ?_).symm
    have h1 := hm (24 + i) (by omega)
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off_add]
    exact (restrict_eq h1).symm

/-- An element's window of a block does not wrap. -/
private theorem win_noWrap {a : BitVec 64} {n m o k : Nat} (h : NoWrap a n) (h1 : o + k ≤ n) (hm : m = k) :
    NoWrap (a + BitVec.ofNat 64 o) m := by
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The witness's array**: its names, its columns' addresses and numbers. -/
theorem witOf_slice [CallShape] {c : Call} {w : List (String × List (List E))} (hnm : c.names = w.map (·.1))
    (hw : SliceAt 48 8 callRepr.witnessElem c.m0.dmem c.wit.toNat w) : WitOf c w (witWe c) := by
  have col : ∀ i (hi : i < w.length), (witWe c i).1 ≠ 0 ∧ (witWe c i).2 = w[i].2.length := fun i hi ↦ by
    obtain ⟨a, h0, h1, h2, -⟩ := shimRepr_cols (elem_at hw hi)
    refine ⟨?_, h2.2⟩
    show BitVec.ofNat 64 (wordOf c.m0.dmem (c.entryAt i + 32#64) 8) ≠ 0
    rw [show wordOf c.m0.dmem (c.entryAt i + 32#64) 8 = a.toNat from h1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h0
  exact ⟨hnm, fun i hi ↦ (col i hi).1, fun i hi ↦ (col i hi).2⟩

/-- The 24 bytes of three words. -/
private theorem three {d : DataMem} {a : BitVec 64} {v0 v1 v2 : Nat} (h0 : WordAt d a 8 v0) (h1 : WordAt d (a + 8#64) 8 v1) (h2 : WordAt d (a + 16#64) 8 v2) :
    ∀ k < 24, (d.get? (a + BitVec.ofNat 64 k)).isSome := fun k hk ↦ by
  rcases Nat.lt_or_ge k 8 with h | h
  · exact h0.1 k h
  rcases Nat.lt_or_ge k 16 with h' | h'
  · have := h1.1 (k - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_add, show 8 + (k - 8) = k by omega] at this
  · have := h2.1 (k - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_add, show 16 + (k - 16) = k by omega] at this

/-- Bytes in blocks that end below the top of the address space do not wrap. -/
private theorem noWrap_in {wb : List Region} {a : BitVec 64} {n : Nat} (hb : ∀ b ∈ wb, b.1.toNat + b.2 < 2 ^ 64)
    (h : ∀ i < n, InRegions wb (a + BitVec.ofNat 64 i)) : NoWrap a n := by
  unfold NoWrap
  refine Classical.byContradiction fun hc ↦ ?_
  have ha := a.isLt
  obtain ⟨b, hbm, hr⟩ := h (2 ^ 64 - 1 - a.toNat) (by omega)
  have h1 := hb b hbm
  have h2 := b.1.isLt
  have hq : (a + BitVec.ofNat 64 (2 ^ 64 - 1 - a.toNat)).toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold InRange at hr
  rw [BitVec.toNat_sub, hq] at hr
  omega

open ProverX64V3Clmul.Shim.EntryImage in
/-- **The witness's columns are in the blocks that hold the witness.** In the memory without a byte that is in none of the blocks, the witness is still there, so none of its
words has that byte. -/
theorem witSrc_in [CallShape] {c : Call} {w : List (String × List (List E))} {wb : List Region} (hb : ∀ b ∈ wb, b.1.toNat + b.2 < 2 ^ 64)
    (hw : ProverX64V3Clmul.Shim.WitnessIn callRepr c.m0.dmem c.wit.toNat w wb) : WitSrc wb c.m0.dmem w (witWe c) := by
  intro i hi j hj
  obtain ⟨a, -, h1, -, h3⟩ := shimRepr_cols (elem_at (hw _ fun _ _ _ _ ↦ rfl) hi)
  obtain ⟨v, hv, hq⟩ := h3 j hj
  have ea : (witWe c i).1 = a := by
    show BitVec.ofNat 64 (wordOf c.m0.dmem (c.entryAt i + 32#64) 8) = a
    rw [show wordOf c.m0.dmem (c.entryAt i + 32#64) 8 = a.toNat from h1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ea]
  have key : ∀ q, ¬ InRegions wb q → (∀ k < 24, a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 k ≠ q) ∧
      ∀ t < w[i].2[j].length, ∀ k < 24, v.ptr + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 k ≠ q := by
    intro q hn
    have ne : ∀ {p : BitVec 64}, ((c.m0.dmem.erase q).get? p).isSome → p ≠ q := fun h e ↦ by
      rw [e, get?_erase_self] at h
      cases h
    have back : ∀ {p : BitVec 64} {n y : Nat}, WordAt (c.m0.dmem.erase q) p n y → WordAt c.m0.dmem p n y := fun h ↦
      h.of_agree fun i hi ↦ (get?_erase_ne (ne (h.1 i hi))).symm
    obtain ⟨a', -, g1, -, g3⟩ := shimRepr_cols (elem_at
      (hw (c.m0.dmem.erase q) fun b hb i hi ↦ get?_erase_ne fun e ↦ hn ⟨b, hb, e ▸ inRange_offset hi⟩) hi)
    obtain rfl : a' = a := BitVec.eq_of_toNat_eq ((back g1).2.symm.trans h1.2)
    obtain ⟨v', ⟨u1, u2, u3, -⟩, uq⟩ := g3 j hj
    have ev : v'.ptr = v.ptr := BitVec.eq_of_toNat_eq ((back u2).2.symm.trans hv.2.1.2)
    refine ⟨fun k hk ↦ ne (three u1 u2 u3 k hk), fun t ht k hk ↦ ?_⟩
    obtain ⟨x1, x2, x3⟩ := uq t ht
    rw [← ev]
    exact ne (three x1 x2 x3 k hk)
  have r1 : ReadsIn (InRegions wb) (a + BitVec.ofNat 64 (24 * j)) 24 := fun k hk ↦
    Classical.byContradiction fun hn ↦ (key _ hn).1 k hk rfl
  have r2 : ReadsIn (InRegions wb) v.ptr (24 * w[i].2[j].length) := fun k hk ↦ Classical.byContradiction fun hn ↦
    (key _ hn).2 (k / 24) (by omega) (k % 24) (Nat.mod_lt _ (by decide)) (by rw [off_add, Nat.div_add_mod])
  exact ⟨noWrap_in hb r1, v, hv, r1, noWrap_in hb r2, r2, hq⟩

/-- **The witness's columns**, in the elements' blocks. -/
theorem witSrc_seed [CallShape] {c : Call} {w : List (String × List (List E))}
    (hnw : ∀ b ∈ elemsBlocks c.m0.dmem c.wit 0 c.n, NoWrap b.1 b.2) (hnm : c.names = w.map (·.1))
    (hw : SliceAt 48 8 callRepr.witnessElem c.m0.dmem c.wit.toNat w) :
    WitSrc (elemsBlocks c.m0.dmem c.wit 0 c.n) c.m0.dmem w (witWe c) := by
  have hn : c.n = w.length := by rw [show c.n = c.names.length from rfl, hnm, List.length_map]
  have f : ∀ {a : BitVec 64} {k v : Nat}, WordAt c.m0.dmem (a + BitVec.ofNat 64 (8 * k)) 8 v →
      fieldOf c.m0.dmem a k = v := fun h ↦ h.2
  -- The columns' array: its address, its number, and the element's blocks among the witness's.
  have col : ∀ i (hi : i < w.length), ∃ a : BitVec 64, witWe c i = (a, w[i].2.length) ∧
      ∀ j (hj : j < w[i].2.length), NoWrap (a + BitVec.ofNat 64 (24 * j)) 24 ∧
        ProverAsm.Model.End.VecIn (InRegions (elemsBlocks c.m0.dmem c.wit 0 c.n)) c.m0.dmem
          (a + BitVec.ofNat 64 (24 * j)) 24 (LanesAt c.m0.dmem) w[i].2[j] := fun i hi ↦ by
    have he : callRepr.witnessElem c.m0.dmem (c.entryAt i) w[i] := elem_at hw hi
    obtain ⟨a, -, h1, h2, h3⟩ := shimRepr_cols he
    obtain ⟨cap, hc, hle⟩ := shimRepr_cap he
    have mem : ∀ {b}, b ∈ elemBlocks c.m0.dmem (c.entryAt i) → b ∈ elemsBlocks c.m0.dmem c.wit 0 c.n := fun hb ↦
      List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩
    have f3 : fieldOf c.m0.dmem (c.entryAt i) 3 = cap := f (k := 3) hc
    have f4 : fieldOf c.m0.dmem (c.entryAt i) 4 = a.toNat := f (k := 4) h1
    have f5 : fieldOf c.m0.dmem (c.entryAt i) 5 = w[i].2.length := f (k := 5) h2
    have ha : BitVec.ofNat 64 a.toNat = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨a, ?_, fun j hj ↦ ?_⟩
    · show (BitVec.ofNat 64 (wordOf c.m0.dmem (c.entryAt i + 32#64) 8), wordOf c.m0.dmem (c.entryAt i + 40#64) 8) = _
      rw [h1.2, h2.2, ha]
    · obtain ⟨v, ⟨w1, w2, w3, w4⟩, hq⟩ := h3 j hj
      -- The header is in the columns' array, the values in the column's block.
      have hb1 : (a, 24 * cap) ∈ elemsBlocks c.m0.dmem c.wit 0 c.n := mem (List.mem_append_right _ (by
        rw [f3, f4, vecBlock, ite_eq_right (by omega), ha]
        exact List.mem_singleton.mpr rfl))
      have n1 := win_noWrap (o := 24 * j) (k := 24) (hnw _ hb1) (by dsimp only; omega) rfl
      refine ⟨n1, v, ⟨w1, w2, w3, w4⟩, fun t ht ↦ ⟨_, hb1, ?_⟩, ?_⟩
      · rw [off_add]
        exact ProverAsm.Runtime.inRange_add (by dsimp only; omega)
      by_cases hv : w[i].2[j].length = 0
      · refine ⟨?_, fun t ht ↦ absurd ht (by rw [hv]; exact Nat.not_lt_zero t), hq⟩
        rw [hv]
        unfold NoWrap
        have := v.ptr.isLt
        omega
      · have g0 : fieldOf c.m0.dmem (a + BitVec.ofNat 64 (24 * j)) 0 = v.cap.toNat :=
          f (k := 0) (by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact w1)
        have g1 : fieldOf c.m0.dmem (a + BitVec.ofNat 64 (24 * j)) 1 = v.ptr.toNat := f (k := 1) w2
        have hb2 : (v.ptr, 24 * v.cap.toNat) ∈ elemsBlocks c.m0.dmem c.wit 0 c.n :=
          mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j, List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [f5]; omega⟩, by
              rw [f4, ha, g0, g1, vecBlock, ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
              exact List.mem_singleton.mpr rfl⟩)))
        refine ⟨?_, fun t ht ↦ ⟨_, hb2, ProverAsm.Runtime.inRange_add (by dsimp only; omega)⟩, hq⟩
        have := hnw _ hb2
        unfold NoWrap at this ⊢
        dsimp only at this
        omega
  intro i hi j hj
  obtain ⟨a, e, hc⟩ := col i hi
  rw [e]
  exact hc j hj

variable [Host] {c : Call} {p : ProverAsm.Model.Shim.Program} {pb : List Region}

/-- **`EntrySeg` from the entry's own facts**: the program of the pinned layout, the witness's columns in the blocks `wb`, the caller's
`Vec<Lanes>` of length `0` with the buffer `hk`. `hP` is the layout's (`ProgramLaws`). -/
theorem entrySeg_seed [CallShape] {wb : List Region} {hk : VecHdr} (hP : ProgramLaws callRepr) (he : Entry c) (hlv : EntryLive c) (hro : EntryRo c) (hlo : LoopRo c)
    (hI : SegRunImage c.m0.dmem) (hq : EntryReadsOf c wb (hk.block lanesBytes)) (hprog : callRepr.programAt c.m0.dmem c.prog p pb)
    (h1 : WitSrc wb c.m0.dmem p.decoded.witness (witWe c)) (h2 : WitOf c p.decoded.witness (witWe c))
    (hbl : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live) (hf : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0) (hvec : VecHdrAt c.m0.dmem c.vec hk 0) :
    ∃ ctrl N ops, HintMapAt (ProgIn c) c.m0.dmem c.prog p.decoded.hints ctrl N ∧
      EntrySeg c (p.decoded.compiled p.decoded.hints) p.decoded.witness wb hk (PlanJob.hintPtr c ctrl N) ops := by
  obtain rfl : pb = programBlocks c.m0.dmem c.prog := hprog.2.2
  have hPI : ProgramIn (ProgIn c) c.m0.dmem c.prog p :=
    hP.program hprog he.prog.2.1 (fun b hb ↦ (he.ok.2.2.1.2.2 b (hq.live b (List.mem_append_left _ hb)).1).2.1)
      fun b hb ↦ (he.ok.2.2.1.2.2 b (hq.live b (List.mem_append_left _ hb)).1).1
  obtain ⟨ops, hops⟩ := progSrc_of (c := c) (hs := p.decoded.hints) hPI he.prog.2.1
  obtain ⟨ctrl, N, hM⟩ := hintMapAt_of hPI.2.1
  exact ⟨ctrl, N, ops, hM, {
    entry := he
    live := hlv
    ro := hro
    image := hI
    loop := hlo
    reads := hq
    lanes := hbl
    vec := hvec
    vecForm := hf
    witOf := h2
    witSrc := h1
    hints := hintsAt_of hM
    prog := hops }⟩

end

#guard_axioms shimRepr_cap
#guard_axioms witOf_slice
#guard_axioms witSrc_in
#guard_axioms witSrc_seed
#guard_axioms entrySeg_seed

end ProverX64V3Clmul.Execute.ExecOnce
