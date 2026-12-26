module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushE3
import Mathlib.Tactic.IntervalCases

/-!
# An opcode handler's row (x86-64): what the row's push reads and where it writes

- `chunks_apart`: two chunks of a table are apart;
- `cBk_slot`: a byte of the new row's place in an old chunk is the new row's slot (`Slot`);
- `row_frame`: at the row's room the frame's words the drain and the push do not write, and the
  bytes the table stages, are the piece's entry's (`RowFrame`), so the row's fields are computed
  from the entry;
- `postRow_fst`, `rowAt_post`: the table after the push, its chunks and its new row's address.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)

public section

/-- **Two chunks of a table are apart**, its blocks pairwise apart. -/
theorem chunks_apart {cs : List (VecHdr × Nat)} {t i j : Nat}
    (h : (cs.flatMap fun ch ↦ ch.1.block (rowBytes t)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hi : i < cs.length) (hj : j < cs.length) (hne : i ≠ j) {x y : Region}
    (hx : x ∈ cs[i].1.block (rowBytes t)) (hy : y ∈ cs[j].1.block (rowBytes t)) :
    Apart x.1 x.2 y.1 y.2 := by
  have h2 := List.pairwise_iff_getElem.1 (List.pairwise_flatMap.1 h).2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h2 i j hi hj hlt x hx y hy
  · exact Hints.apart_symm (h2 j i hj hi hlt y hy x hx)

/-- The table after the push has the chunks of the table before it. -/
theorem postRow_fst {y : RowTable} {n : Nat} (h : n / chunkRows < y.chunks.length) :
    (postRow y n).chunks.map Prod.fst = y.chunks.map Prod.fst := by
  refine List.ext_getElem (by simp [postRow]) fun i h1 h2 ↦ ?_
  simp only [postRow, List.map_set, List.getElem_map, List.getElem_set]
  split
  · next he => subst he; exact lastHdr_eq h
  · rfl

/-- A row's address, its chunk in range. -/
theorem rowAt_eq {x : RowTable} {t n : Nat} (h : n / chunkRows < x.chunks.length) :
    rowAt x t n = x.chunks[n / chunkRows].1.ptr + BitVec.ofNat 64 (rowBytes t * (n % chunkRows)) := by
  simp [rowAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The new row's address. -/
theorem rowAt_post {y : RowTable} {n t : Nat} (h : n / chunkRows < y.chunks.length) :
    rowAt (postRow y n) t n = (lastHdr y n).ptr + BitVec.ofNat 64 (rowBytes t * (n % chunkRows)) := by
  have h' : n / chunkRows < (postRow y n).chunks.length := by simpa [postRow] using h
  rw [rowAt_eq h']
  simp [postRow]

variable [Host] {k : Nat} {r : DC}

namespace DC

variable {g : Nat → BitVec 64} {st : MachineState} {b : PB} {σc : RtState} {y : RowTable}

omit [Host] in
/-- An old chunk's block is a block of one of the table's first chunks. -/
theorem mem_cBk {z : Region} (hz : z ∈ r.cBk) :
    ∃ (i : Nat) (hi : i < r.L), z ∈ r.xT.chunks[i].1.block (rowBytes r.t) := by
  obtain ⟨ch, hch, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch
  exact ⟨i, hi, hz⟩

/-- **The new row's place in an old chunk is the new row's slot.** -/
theorem cBk_slot (P : r.Loc) {d : MachineData} (H : r.Push b σc (y.blocks r.t) d)
    (pre : PreRow d.dmem r.tA y r.nR) (hpre : r.xT.chunks <+: y.chunks)
    (hk : r.nR / chunkRows < y.chunks.length) {p : BitVec 64}
    (hp : InRange (y.chunks[r.nR / chunkRows].1.ptr +
      BitVec.ofNat 64 (rowBytes r.t * (r.nR % chunkRows))) (rowBytes r.t) p)
    (hc : InRegions r.cBk p) : r.Slot p := by
  obtain ⟨z, hz, hin⟩ := hc
  obtain ⟨i, hi, hz'⟩ := mem_cBk hz
  have hiy : i < y.chunks.length := Nat.lt_of_lt_of_le hi hpre.length_le
  have hei : y.chunks[i] = r.xT.chunks[i] := (hpre.getElem hi).symm
  have hcnt : r.xT.count = r.nR := P.rows.counts r.t r.Tok.ht
  have hLn := (P.rows.tables r.t r.Tok.ht).nChunks
  rw [hcnt] at hLn
  change r.L = _ at hLn
  have hcapk := pre.caps _ hk
  have hyb : (y.chunks[r.nR / chunkRows].1.ptr, rowBytes r.t * y.chunks[r.nR / chunkRows].1.cap.toNat) ∈
      y.chunks[r.nR / chunkRows].1.block (rowBytes r.t) :=
    block_of_room (L := 0) (by rw [hcapk]; decide)
  have hyB : (y.chunks[r.nR / chunkRows].1.ptr,
      rowBytes r.t * y.chunks[r.nR / chunkRows].1.cap.toNat) ∈ y.blocks r.t :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hk, hyb⟩)
  have hzB : z ∈ y.blocks r.t :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hiy, by rw [hei]; exact hz'⟩)
  have hnw1 := (H.blk hyB).2.1
  have hmod : r.nR % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  have hpB : InRange y.chunks[r.nR / chunkRows].1.ptr
      (rowBytes r.t * y.chunks[r.nR / chunkRows].1.cap.toNat) p :=
    inRange_of_off hnw1 (o := rowBytes r.t * (r.nR % chunkRows)) (k := rowBytes r.t)
      (by rw [hcapk, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hmod) hp
  have hie : i = r.nR / chunkRows := by
    by_contra hne
    have hpw := (List.pairwise_append.1 (List.pairwise_append.1 H.disj.2).2.1).2.1
    exact not_inRange_of_apart' (H.blk hzB).2.1 hnw1
      (chunks_apart hpw hiy hk hne (by rw [hei]; exact hz') hyb) hin hpB
  subst hie
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · unfold chunkRows at *; omega
  · rw [rowAt_eq (x := r.xT) hi, ← hei]
    exact hp

/-- A frame byte at `R + j`, as a number. -/
theorem frame_byte (P : r.Loc) {j : Nat} (hj : j < 2744) :
    (r.c.R + BitVec.ofNat 64 j).toNat = r.c.R.toNat + j ∧
      InRange (frameReg r.c.R).1 (frameReg r.c.R).2 (r.c.R + BitVec.ofNat 64 j) := by
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  have e : (r.c.R + BitVec.ofNat 64 j).toNat = r.c.R.toNat + j :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨e, ?_⟩
  show InRange (r.c.R - 8#64) 2808 _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e]
  omega

/-- **The frame at the row's room** against the piece's entry (`RowFrame`). -/
theorem row_frame (P : r.Loc) (hA : r.At k (rowCut r.T) r.qRow g st) :
    r.RowFrame st.data.dmem := by
  obtain ⟨hg, -, b, σc, y, ⟨hb, H, pre, -⟩, h29, -, h35⟩ := hA.p
  have hrb : r.T.rb = rowBytes r.t := r.Tok.hrb
  have hrs : (rowCut r.T).rs = rs0 ++ [(29, 24), (35, r.T.rb)] := rfl
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  have hk : r.nR / chunkRows < y.chunks.length := by rw [pre.nChunks]; omega
  have hcap := pre.caps _ hk
  have hmod : r.nR % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  rw [lastHdr_eq hk] at h35
  have hOm : (y.outer.ptr, 24 * y.outer.cap.toNat) ∈ y.blocks r.t :=
    List.mem_append_left _ (block_of_room (L := r.nR / chunkRows) (by have := pre.outer.2.2.2; omega))
  have hCm : (y.chunks[r.nR / chunkRows].1.ptr,
      rowBytes r.t * y.chunks[r.nR / chunkRows].1.cap.toNat) ∈ y.blocks r.t :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hk,
      block_of_room (L := 0) (by rw [hcap]; decide)⟩)
  constructor
  · intro o n v hon hoff hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [add_lit_ofNat]
    obtain ⟨e, hf⟩ := frame_byte P (j := o + i) (by omega)
    refine hA.frame _ fun hc ↦ ?_
    have hO : ¬ r.O (r.c.R + BitVec.ofNat 64 (o + i)) := frame_not_O P hf
    have hU : ¬ Unm r.m (r.c.R + BitVec.ofNat 64 (o + i)) :=
      not_isNone_of_isSome (mapped_byte P.fr.mapped hf)
    rcases hc with ⟨q, hq, b', sz, hb', hlo, hhi⟩ | (h | h) | h | h
    · have hd : (rowCut r.T).dirty = kitDirty ++ r.T.dirty ++ [(3, 0, 24), (4, 0, r.T.rb)] := rfl
      have hb2 : ((rowCut r.T).envAt k g st.data).regions[q.1]? = some (b', sz) := hb'
      rw [hreg] at hb2
      rw [hd, List.mem_append] at hq
      rcases hq with hq | hq
      · have h1 := List.all_eq_true.1 hoff q hq
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
        rcases h1 with ⟨h1, hle⟩ | ⟨h0, hle⟩
        · -- the segment
          rw [h1] at hb2
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
          exact not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf
            ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
        · -- the frame's written ranges
          rw [h0] at hb2
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [e8, e] at hlo hhi
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> dsimp only at hb2 hlo hhi <;>
          simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
        · -- the last chunk's header
          have hnwO := (H.blk hOm).2.1
          have hlt : 24 * (r.nR / chunkRows) + 24 ≤ 24 * y.outer.cap.toNat := by
            have := pre.outer.2.2.2; omega
          have hs := nw_sub hnwO hlt (by decide)
          refine H.not_frame P hb hOm (inRange_of_off hnwO hlt ?_) hf
          rw [h29] at hlo hhi
          exact (ProverX64V3Clmul.Runtime.inRange_iff hs.1).2 ⟨by omega, by omega⟩
        · -- the row's place
          have hnwC := (H.blk hCm).2.1
          have hlt : rowBytes r.t * (r.nR % chunkRows) + rowBytes r.t ≤
              rowBytes r.t * y.chunks[r.nR / chunkRows].1.cap.toNat := by
            rw [hcap, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hmod
          have hs := nw_sub hnwC hlt (rowBytes_bounds _).1
          refine H.not_frame P hb hCm (inRange_of_off hnwC hlt ?_) hf
          rw [h35] at hlo hhi
          rw [hrb] at hhi
          exact (ProverX64V3Clmul.Runtime.inRange_iff hs.1).2 ⟨by omega, by omega⟩
    · exact hO h
    · exact hU h
    · exact hO h
    · exact hU h
  · intro s hs o n v hon hw
    have hle := r.Tok.hstg s hs
    refine wordAt_move hw fun i hi ↦ ?_
    rw [add_lit_ofNat, add_lit_ofNat, Nat.add_assoc, Nat.add_assoc]
    obtain ⟨e, hf⟩ := frame_byte P (j := s.1 + (o + i)) (by omega)
    refine (H.fr _ hf fun h ↦ ?_).trans (hb.stage s hs (o + i) (by omega))
    rcases h with h | h | h
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h; omega
    · obtain ⟨hnw, et, h1, -⟩ := tA_nums P
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, et, e] at h; omega
    · obtain ⟨e', -⟩ := frame_byte P (j := 1536) (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e']; omega), e', e] at h; omega

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
