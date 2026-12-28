module

public import ProverX64V3Clmul.Execute.ExecOnce.SegCall1229
public import ProverX64V3Clmul.Execute.ExecOnce.SrcCall
public import ProverAsm.Model.End.Repr
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# What the interpreters' calls take, from `execute_once`'s own entry (x86-64)

`EntrySeg` for a call `c` whose program and witness are laid out as the pinned build does (`shimRepr`), from the facts
of `c`'s entry alone. The witness's blocks are its elements' (`elemsBlocks`), and the caller's `Vec<Lanes>` is empty.

- `shimRepr_cap`: a witness element's columns are within their capacity;
- `witSrc_seed`: the witness's columns are in the elements' blocks (`WitSrc`), its array (`WitOf`);
- `entrySeg_seed`: `EntrySeg`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (SliceAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr restrict restrict_eq)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open LeanVM.Parameters (E)

public section

/-- Two offsets, one after the other. -/
private theorem off_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The columns of a witness element are within their capacity**, the word at `24`. -/
theorem shimRepr_cap {d : DataMem} {e : BitVec 64} {x : String × List (List E)} (h : shimRepr.witnessElem d e x) :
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

/-- **The witness's columns and its array**, in the elements' blocks. -/
theorem witSrc_seed {c : Call} {w : List (String × List (List E))}
    (hnw : ∀ b ∈ elemsBlocks c.m0.dmem c.wit 0 c.n, NoWrap b.1 b.2) (hnm : c.names = w.map (·.1))
    (hw : SliceAt 48 8 shimRepr.witnessElem c.m0.dmem c.wit.toNat w) :
    WitSrc (elemsBlocks c.m0.dmem c.wit 0 c.n) c.m0.dmem w (witWe c) ∧ WitOf c w (witWe c) := by
  have hn : c.n = w.length := by rw [show c.n = c.names.length from rfl, hnm, List.length_map]
  have f : ∀ {a : BitVec 64} {k v : Nat}, WordAt c.m0.dmem (a + BitVec.ofNat 64 (8 * k)) 8 v →
      fieldOf c.m0.dmem a k = v := fun h ↦ h.2
  -- The columns' array: its address, its number, and the element's blocks among the witness's.
  have col : ∀ i (hi : i < w.length), ∃ a : BitVec 64, a ≠ 0 ∧ witWe c i = (a, w[i].2.length) ∧
      ∀ j (hj : j < w[i].2.length), NoWrap (a + BitVec.ofNat 64 (24 * j)) 24 ∧
        ProverAsm.Model.End.VecIn (InRegions (elemsBlocks c.m0.dmem c.wit 0 c.n)) c.m0.dmem
          (a + BitVec.ofNat 64 (24 * j)) 24 (LanesAt c.m0.dmem) w[i].2[j] := fun i hi ↦ by
    have he : shimRepr.witnessElem c.m0.dmem (c.entryAt i) w[i] := elem_at hw hi
    obtain ⟨a, h0, h1, h2, h3⟩ := shimRepr_cols he
    obtain ⟨cap, hc, hle⟩ := shimRepr_cap he
    have mem : ∀ {b}, b ∈ elemBlocks c.m0.dmem (c.entryAt i) → b ∈ elemsBlocks c.m0.dmem c.wit 0 c.n := fun hb ↦
      List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩
    have f3 : fieldOf c.m0.dmem (c.entryAt i) 3 = cap := f (k := 3) hc
    have f4 : fieldOf c.m0.dmem (c.entryAt i) 4 = a.toNat := f (k := 4) h1
    have f5 : fieldOf c.m0.dmem (c.entryAt i) 5 = w[i].2.length := f (k := 5) h2
    have ha : BitVec.ofNat 64 a.toNat = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨a, h0, ?_, fun j hj ↦ ?_⟩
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
  refine ⟨fun i hi j hj ↦ ?_, hnm, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨a, -, e, hc⟩ := col i hi
    rw [e]
    exact hc j hj
  · obtain ⟨a, h0, e, -⟩ := col i hi
    rw [e]
    exact h0
  · obtain ⟨a, -, e, -⟩ := col i hi
    rw [e]

variable [Host] {c : Call} {p : ProverAsm.Model.Shim.Program} {pb : List Region}

/-- **`EntrySeg` from the entry's own facts**: the program and the witness of the pinned layout, the caller's
`Vec<Lanes>` empty. `hP` is the layout's (`ProgramLaws`). -/
theorem entrySeg_seed (hP : ProgramLaws shimRepr) (he : Entry c) (hlv : EntryLive c) (hro : EntryRo c) (hlo : LoopRo c)
    (hI : SegRunImage c.m0.dmem) (hq : EntryReads c []) (hprog : shimRepr.programAt c.m0.dmem c.prog p pb)
    (hnm : c.names = p.decoded.witness.map Prod.fst)
    (hw : SliceAt 48 8 shimRepr.witnessElem c.m0.dmem c.wit.toNat p.decoded.witness)
    (hvec : VecHdrAt c.m0.dmem c.vec ⟨0, 8⟩ 0) :
    ∃ ctrl N ops, HintMapAt (ProgIn c) c.m0.dmem c.prog p.decoded.hints ctrl N ∧
      EntrySeg c (p.decoded.compiled p.decoded.hints) p.decoded.witness (elemsBlocks c.m0.dmem c.wit 0 c.n) ⟨0, 8⟩
        (PlanJob.hintPtr c ctrl N) ops := by
  have hnwb : ∀ b ∈ callerBlks c, NoWrap b.1 b.2 := fun b hb ↦ (he.ok.2.2.1.2.2 b (hq.live b hb).1).2.1
  obtain rfl : pb = programBlocks c.m0.dmem c.prog := hprog.2.2
  have hPI : ProgramIn (ProgIn c) c.m0.dmem c.prog p :=
    hP.program hprog he.prog.2.1 fun b hb ↦ hnwb b (List.mem_append_left _ hb)
  obtain ⟨ops, hops⟩ := progSrc_of (c := c) (hs := p.decoded.hints) hPI he.prog.2.1
  obtain ⟨ctrl, N, hM⟩ := hintMapAt_of hPI.2.1
  obtain ⟨h1, h2⟩ := witSrc_seed (fun b hb ↦ hnwb b (List.mem_append_right _ hb)) hnm hw
  have hb : (⟨0, 8⟩ : VecHdr).block lanesBytes = [] := by simp [VecHdr.block]
  exact ⟨ctrl, N, ops, hM, {
    entry := he
    live := hlv
    ro := hro
    image := hI
    loop := hlo
    reads := hb ▸ hq.of
    lanes := fun b hb' ↦ by rw [hb] at hb'; cases hb'
    vec := hvec
    vecForm := by decide
    witOf := h2
    witSrc := h1
    hints := hintsAt_of hM
    prog := hops }⟩

end

#guard_axioms shimRepr_cap
#guard_axioms witSrc_seed
#guard_axioms entrySeg_seed

end ProverX64V3Clmul.Execute.ExecOnce
