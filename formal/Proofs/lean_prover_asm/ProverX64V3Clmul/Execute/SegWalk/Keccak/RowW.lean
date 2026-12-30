module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the row's words in the frame

- `cnts_zero`: the counts zeroed, two at a time;
- `CntsW.keep`, `RowW.keep`: kept by what keeps the frame's words there;
- `CntsW.snoc`: one more count stored;
- `Mid.rowsKept`: the rows' bytes before `keccak_steps`' push;
- `reads_cnts`: the reads advance their cells' counts; `readCountsN_append`: the counts of reads
  after reads.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (keccakReadsS)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN cntBump)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable {c : OpCtx} {d d' : DataMem}

/-- **The counts zeroed**, 8 bytes at a time. -/
theorem cnts_zero
    (h : ∀ i < 15, WordAt d (c.R + BitVec.ofNat 64 (2112 + 8 * i)) 8 0) : CntsW c d [] := by
  intro i hi
  show WordAt d _ 4 0
  refine wordAt_of_digits (by decide) fun j hj ↦ ?_
  have hw := FrameAddress.known_of_wordAt (x := 0#64) (h (i / 2) (by omega)) rfl (4 * (i % 2) + j)
    (by omega)
  rw [show 2112 + 8 * (i / 2) + (4 * (i % 2) + j) = 2112 + 4 * i + j by omega] at hw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hw]
  simp [Sym.byteOf]

/-- The counts are kept with the frame's words there. -/
theorem CntsW.keep {cs : List Nat} (h : CntsW c d cs)
    (hk : ∀ o v, 2112 ≤ o → o + 4 ≤ 2232 → WordAt d (c.R + BitVec.ofNat 64 o) 4 v →
      WordAt d' (c.R + BitVec.ofNat 64 o) 4 v) : CntsW c d' cs :=
  fun i hi ↦ hk _ _ (by omega) (by omega) (h i hi)

/-- The row's words are kept with the frame's words there. -/
theorem RowW.keep {w : List Nat × UInt64} (h : RowW c d w)
    (hk : ∀ o v, 2112 ≤ o → o + 4 ≤ 2232 → WordAt d (c.R + BitVec.ofNat 64 o) 4 v →
      WordAt d' (c.R + BitVec.ofNat 64 o) 4 v)
    (hf : ∀ v, WordAt d (c.R + 1792#64) 8 v → WordAt d' (c.R + 1792#64) 8 v) : RowW c d' w :=
  ⟨h.len, h.cnts.keep hk, hf _ h.fill⟩

/-- The counts are kept where memory agrees on them. -/
theorem CntsW.agree {cs : List Nat} (h : CntsW c d cs)
    (hag : ∀ o, 2112 ≤ o → o < 2232 → d'.get? (c.R + BitVec.ofNat 64 o) =
      d.get? (c.R + BitVec.ofNat 64 o)) : CntsW c d' cs := fun i hi ↦
  (h i hi).of_agree fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (by omega) (by omega)

/-- **One more count stored**, the others kept. -/
theorem CntsW.snoc {cs : List Nat} {v : Nat} (h : CntsW c d cs) {n : Nat} (hn : cs.length = n)
    (hw : WordAt d' (c.R + BitVec.ofNat 64 (2112 + 4 * n)) 4 v)
    (hag : ∀ o, 2112 ≤ o → o < 2232 → o < 2112 + 4 * n ∨ 2116 + 4 * n ≤ o →
      d'.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) :
    CntsW c d' (cs ++ [v]) := fun i hi ↦ by
  by_cases hin : i = n
  · subst hin
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.sub_self]
    exact hw
  · have e : (cs ++ [v]).getD i 0 = cs.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rcases Nat.lt_or_ge i n with h1 | h1
      · rw [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    rw [e]
    refine (h i hi).of_agree fun j hj ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (by omega) (by omega) (by omega)

/-- The row's words are kept where memory agrees from `R + 1792` on. -/
theorem RowP.agree {v : RowV} (h : RowP c d v)
    (hag : ∀ o, 1792 ≤ o → o < 2800 → d'.get? (c.R + BitVec.ofNat 64 o) =
      d.get? (c.R + BitVec.ofNat 64 o)) : RowP c d' v where
  cnts := h.cnts.agree fun o h1 h2 ↦ hag o (by omega) (by omega)
  fillW := h.fillW.of_agree fun i hi ↦ by
    rw [show (1792#64 : BitVec 64) = BitVec.ofNat 64 1792 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact hag _ (by omega) (by omega)
  placedW i hi := (h.placedW i hi).of_agree fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (by omega) (by omega)

/-- **The rows' bytes before `keccak_steps`' push** are the entry's. -/
theorem Mid.rowsKept [Host] {la : BitVec 64} {hk : VecHdr} {s : SegMem GPow} {m : MachineData}
    (H : OpPre c) (M : Mid c la hk s m) :
    ∀ p, InRegions (rowBlocks c.rs) p → m.dmem.get? p = c.m0.dmem.get? p := by
  obtain ⟨σ', h', tb', hst, -, -, hF, -⟩ := M.step
  refine Arith.rowBytes_of_step hst H.on.held H.on.rt.2.2.1 H.rows
    ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩ fun p hW ⟨b, hb, hpb⟩ ↦ ?_
  rcases hW with h | h
  · have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) :=
      stack_noWrap H.on.rt.1
    have hap : Apart b.1 b.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
      have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
        rw [H.rsp, BitVec.ofNat_add]; ring
      rw [e]
      exact H.rowsStack b hb
    exact not_inRange_of_apart' (H.rows.live b hb).2.2 hnw hap hpb h
  · exact not_inRange_of_apart' (H.rows.live b hb).2.2 hF.noWrap (H.rows.frame b hb) hpb h

/-! ## The model's counts -/

/-- **The counts of reads after reads.** -/
theorem readCountsN_append : ∀ (l l' : List Nat) (f : Nat → Nat),
    readCountsN (l ++ l') f = readCountsN l f ++ readCountsN l' (l.foldl cntBump f)
  | [], _, _ => rfl
  | a :: l, l', f => by
    rw [List.cons_append, readCountsN, readCountsN, readCountsN_append l l', List.foldl_cons,
      List.cons_append]

/-- **The reads advance their cells' counts.** -/
theorem reads_cnts : ∀ (cells : List Nat) (s : SegMem GPow) {rs : List (K × K)} {s' : SegMem GPow},
    keccakReadsS cells s = .ok (rs, s') → segCnt s' = cells.foldl cntBump (segCnt s)
  | [], s, rs, s', h => by
    rw [keccakReadsS_nil] at h
    cases h
    rfl
  | a :: cells, s, rs, s', h => by
    rw [keccakReadsS_cons] at h
    split at h
    · cases h
    · rcases hr : keccakReadsS cells (s.read a).2.2 with e | ⟨rs1, s1⟩
      · rw [hr] at h; cases h
      · rw [hr] at h
        simp only [ProverAsm.Model.Execute.Except.ok_bind', Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2, reads_cnts cells _ hr, Arith.segCnt_read, List.foldl_cons]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
