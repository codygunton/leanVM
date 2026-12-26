module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushSrc

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the row's push

- `hdr_room`: the last chunk has room (`n % 2^14 < 2^14`), so the a chunk's `grow_one` leaf of `wHdr`
  is never taken (`hdr_full`);
- `hdr_row`: the last chunk's header to the row's room (`rowCut`), region 4 the row's slot;
- `row_end`: the row's push (`rowMemOk`: the count `n + 1`, the last chunk's length) to the back
  edge, the table after the push (`postRow_at`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (add1_64 eq64)

public section

/-- A row's slot in a chunk of `2^14` rows: `rb (m + 1) ≤ rb 2^14` for `m < 2^14`. -/
theorem slot_le (rb : Nat) {m : Nat} (h : m < chunkRows) : rb * m + rb ≤ rb * chunkRows := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h

/-- A table before the push where memory agrees everywhere. -/
theorem PreRow.congr {d d' : DataMem} {a : BitVec 64} {y : RowTable} {n : Nat} (h : PreRow d a y n)
    (he : ∀ p, d'.get? p = d.get? p) : PreRow d' a y n :=
  { h with
    outer := ProverX64V3Clmul.Hints.VecHdrAt.of_agree h.outer fun p _ ↦ he p
    chunks := fun i hi ↦ ProverX64V3Clmul.Hints.VecHdrAt.of_agree (h.chunks i hi) fun p _ ↦ he p
    count := h.count.of_agree fun _ _ ↦ he _ }

variable [Host] {k : Nat} {r : DC}

namespace DC

variable {T : DT} {g : Nat → BitVec 64} {st : MachineState} {b : PB} {σc : RtState}
  {y : RowTable}

omit [Host] in
/-- The last chunk at a table before the push: its index, cap, length, header. -/
theorem last_chunk {d : DataMem} (pre : PreRow d r.tA y r.nR) :
    ∃ hk : (r.nR / chunkRows) < y.chunks.length, y.chunks[(r.nR / chunkRows)].1.cap.toNat = chunkRows ∧
      y.chunks[(r.nR / chunkRows)].2 = r.nR % chunkRows ∧
      VecHdrAt d (y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows))) y.chunks[(r.nR / chunkRows)].1 y.chunks[(r.nR / chunkRows)].2 := by
  have hk : (r.nR / chunkRows) < y.chunks.length := by rw [pre.nChunks]; omega
  refine ⟨hk, pre.caps _ hk, ?_, pre.chunks _ hk⟩
  rw [pre.lens _ hk]
  unfold chunkRows; omega

omit [Host] in
/-- The blocks of a table before the push: the chunks' `Vec`'s, the last chunk's. -/
theorem pre_blocks {d : DataMem} (pre : PreRow d r.tA y r.nR) :
    (y.outer.ptr, 24 * y.outer.cap.toNat) ∈ y.blocks r.t ∧
      ∃ hk : (r.nR / chunkRows) < y.chunks.length,
        (y.chunks[(r.nR / chunkRows)].1.ptr, rowBytes r.t * y.chunks[(r.nR / chunkRows)].1.cap.toNat) ∈
          y.blocks r.t ∧
        (y.outer.ptr, 24 * y.outer.cap.toNat) ∈ y.outer.block 24 ∧
        (y.chunks[(r.nR / chunkRows)].1.ptr, rowBytes r.t * y.chunks[(r.nR / chunkRows)].1.cap.toNat) ∈
          y.chunks.flatMap fun ch ↦ ch.1.block (rowBytes r.t) := by
  obtain ⟨hk, hcap, -⟩ := last_chunk pre
  have hO : (y.outer.ptr, 24 * y.outer.cap.toNat) ∈ y.outer.block 24 :=
    block_of_room (L := (r.nR / chunkRows)) (by have := pre.outer.2.2.2; omega)
  have hC : (y.chunks[(r.nR / chunkRows)].1.ptr, rowBytes r.t * y.chunks[(r.nR / chunkRows)].1.cap.toNat) ∈
      y.chunks.flatMap fun ch ↦ ch.1.block (rowBytes r.t) := by
    refine List.mem_flatMap.2 ⟨y.chunks[(r.nR / chunkRows)], List.getElem_mem hk, ?_⟩
    exact block_of_room (L := 0) (by rw [hcap]; decide)
  exact ⟨List.mem_append_left _ hO, hk, List.mem_append_right _ hC, hO, hC⟩

/-- **The last chunk has room**: `rowRoomC` at the last chunk's header. -/
theorem hdr_room (hA : r.At k (hdrCut T) r.qHdr g st) :
    rowRoomC.eval ((hdrCut T).envAt k g st.data) = true := by
  obtain ⟨hg, -, b, σc, y, ⟨-, -, pre, -⟩, h29⟩ := hA.p
  obtain ⟨hk, hcap, hlen, w0, -, w16, -⟩ := last_chunk pre
  have hreg := RC.regions_gh (k := k) (B := hdrCut T) (more := [(29, 24)]) rfl hg (d := st.data)
  have hb3 : ((hdrCut T).envAt k g st.data).base 3 = g 29 := Env.base_eq (by rw [hreg]; rfl)
  rw [h29] at hb3
  have l0 := Arith.Reads.load_of (off := 0) hb3 (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0)
  have l16 := Arith.Reads.load_of (off := 16) hb3 (by rw [← e16]; exact w16)
  show (!CmpOp.apply .eq .W64 ((Sym.load 3 16 8).eval _) ((Sym.load 3 0 8).eval _)) = true
  rw [l16, l0, hcap, hlen, eq64 (by unfold chunkRows; omega) (by decide)]
  have : r.nR % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  omega

/-- **The a chunk's `grow_one` leaf is never taken.** -/
theorem hdr_full (hA : r.At k (hdrCut T) r.qHdr g st)
    (hc : CondsOk ((hdrCut T).envAt k g st.data) [(rowRoomC, false)]) : False := by
  have h1 : rowRoomC.eval ((hdrCut T).envAt k g st.data) = false := hc.1
  rw [hdr_room hA] at h1
  cases h1

/-- **The last chunk's header to the row's room.** -/
theorem hdr_row (P : r.Loc) (hTr : r.T = T) (W : DWR T) {st' : MachineState}
    (hA : r.At k (hdrCut T) r.qHdr g st)
    (hm : Match ((hdrCut T).envAt k g st.data) W.hdr0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + (rowCut T).i)) :
    r.At k (rowCut T) r.qRow (gOf (σRow T) ((hdrCut T).envAt k g st.data)) st' := by
  subst hTr
  obtain ⟨hg, hdf, b, σc, y, ⟨hb, H, pre, hpre⟩, h29⟩ := hA.p
  set E := (hdrCut r.T).envAt k g st.data with hE
  have hchk := W.ok
  simp only [rowChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true] at hchk
  obtain ⟨⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hk', hso⟩ := RC.leaf_same hA hm hok
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ↦ hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  have H' := H.write P hb hk' (X := fun _ ↦ False) (fun a _ ↦ hsame a) (fun _ h ↦ h.elim)
    (fun _ h _ ↦ h.elim) (fun _ h _ ↦ h.elim)
  obtain ⟨hk, hcap, hlen, -, w8, w16, -⟩ := last_chunk pre
  obtain ⟨hOm, _hk2, hCm, hOo, hCc⟩ := pre_blocks pre
  have hreg := RC.regions_gh (k := k) (B := hdrCut r.T) (more := [(29, 24)]) rfl hg (d := st.data)
  have hb3 : E.base 3 = g 29 := Env.base_eq (by rw [hreg]; rfl)
  have hb3' : E.base 3 = y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows)) := hb3.trans h29
  have l16 : (Sym.load 3 16 8).eval E = BitVec.ofNat 64 (r.nR % chunkRows) := by
    rw [Arith.Reads.load_of (off := 16) hb3' (by rw [← e16]; exact w16), hlen]
  have l8 : (Sym.load 3 8 8).eval E = y.chunks[(r.nR / chunkRows)].1.ptr := by
    rw [Arith.Reads.load_of (off := 8) hb3' (by rw [← e8]; exact w8), ofNat_toNat64]
  have hmod : r.nR % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  set g' := gOf (σRow r.T) E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := hdrCut r.T) (d := st.data) (by rfl) hg
  have h51 : g' 51 = BitVec.ofNat 64 (r.nR % chunkRows) := (gOf_of rfl).trans l16
  have h35 : g' 35 =
      y.chunks[(r.nR / chunkRows)].1.ptr + BitVec.ofNat 64 (rowBytes r.t * (r.nR % chunkRows)) := by
    rw [hg', gOf_of (σ := σRow r.T) (j := 35) rfl, eval_mkAdd64, l8, r.Tok.rowOff_eval _ _ _ l16 hmod]
  have h29' : g' 29 = g 29 := Arith.Reads.RC.gOf_keep rfl
  -- the blocks: the chunks' `Vec`'s and the last chunk's, apart
  have hnbO := H'.blk hOm
  have hnbC := H'.blk hCm
  have hpw := (List.pairwise_append.1 H'.disj.2).2.1
  have hOC : Apart y.outer.ptr (24 * y.outer.cap.toNat) y.chunks[(r.nR / chunkRows)].1.ptr
      (rowBytes r.t * y.chunks[(r.nR / chunkRows)].1.cap.toNat) := (List.pairwise_append.1 hpw).2.2 _ hOo _ hCc
  have hOcap : (r.nR / chunkRows) + 1 ≤ y.outer.cap.toNat := by
    have := pre.outer.2.2.2; have := pre.nChunks; omega
  have hap : Apart (g' 35) (rowBytes r.t) (g' 29) 24 := by
    rw [h35, h29', h29]
    refine apart_sub hnbC.2.1 (by rw [hcap]; exact slot_le _ hmod) (rowBytes_bounds _).1
      (Hints.apart_symm (apart_sub hnbO.2.1 (by omega) (by decide) hOC))
  have hrb : r.T.rb = rowBytes r.t := r.Tok.hrb
  have hreg2 := RC.regions_gh (k := k) (B := rowCut r.T) (more := [(29, 24), (35, r.T.rb)]) rfl hg2
    (d := st'.data)
  have hb3n : ((rowCut r.T).envAt k g' st'.data).base 3 = g 29 :=
    (Env.base_eq (by rw [hreg2]; rfl)).trans h29'
  have hal1 := hA.m.aliases (.var 50) 3 0 rfl
  have hal2 := hA.m.aliases (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8))) 3 24 rfl
  rw [← hE, hb3] at hal1 hal2
  refine RC.next hA hm hpc hok (by simpa using hcov) W.hb_hdr (by rfl)
    (fresh2_nb (more := [(29, 24)]) P hb H' (B := rowCut r.T) (j := 35) (len := r.T.rb)
      (by rw [hrb]; exact (rowBytes_bounds _).1) rfl ro2_mkCut (mem_born (by simp)) hg2
      (fun q hq ↦ by rw [List.mem_singleton.1 hq, hrb]; exact hap) hCm
      (o := rowBytes r.t * (r.nR % chunkRows)) (by dsimp only; rw [hcap, hrb]; exact slot_le _ hmod)
      h35) ?_ rfl
    ⟨b, σc, y, ⟨hb, H', pre.congr hsame, hpre⟩, h29'.trans h29, h51, by rw [lastHdr_eq hk]; exact h35⟩
  intro q hq
  simp only [rowCut, mkCut, lastAl, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g' 50 = _
    rw [hb3n]
    exact hal1
  · show (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8))).eval _ = _
    rw [hb3n, eval_mkAdd64, eval_mkBin]
    rw [eval_mkAdd64, eval_mkBin] at hal2
    exact hal2
  · show (mkAdd64 (.load 3 8 8) (r.T.rowOff (.var 51))).eval _ = _
    have hb4 : ((rowCut r.T).envAt k g' st'.data).base 4 = g' 35 := Env.base_eq (by rw [hreg2]; rfl)
    have l8' : (Sym.load 3 8 8).eval ((rowCut r.T).envAt k g' st'.data) =
        y.chunks[(r.nR / chunkRows)].1.ptr := by
      rw [Arith.Reads.load_of (off := 8) (hb3n.trans h29) (by
        rw [← e8]; exact w8.of_agree fun _ _ ↦ hsame _), ofNat_toNat64]
    rw [eval_mkAdd64, l8', r.Tok.rowOff_eval ((rowCut r.T).envAt k g' st'.data) (.var 51) _ h51 hmod, hb4,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h35]

/-- **The row's push**: to the back edge. -/
theorem row_end (P : r.Loc) (hTr : r.T = T) (W : DWR T)
    (hrl : r.nR < 2 ^ 32) {st' : MachineState} (hA : r.At k (rowCut T) r.qRow g st)
    (hm : Match ((rowCut T).envAt k g st.data) W.row st'.data)
    (hpc : st'.pc = Host.addrOf (k + (endCut T).i)) :
    r.At k (endCut T) r.qEnd (gOf [] ((rowCut T).envAt k g st.data)) st' := by
  subst hTr
  obtain ⟨hg, hdf, b, σc, y, ⟨hb, H, pre, hpre⟩, h29, h51, h35⟩ := hA.p
  set E := (rowCut r.T).envAt k g st.data with hE
  have hrb : r.T.rb = rowBytes r.t := r.Tok.hrb
  have hrs : (rowCut r.T).rs = rs0 ++ [(29, 24), (35, r.T.rb)] := rfl
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have h3 : E.regions[3]? = some (g 29, 24) := by rw [hreg]; rfl
  have h4 : E.regions[4]? = some (g 35, rowBytes r.t) := by rw [hreg, ← hrb]; rfl
  have hchk := W.ok
  simp only [rowChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true] at hchk
  obtain ⟨-, hok, hcov⟩ := hchk
  obtain ⟨hk', hso⟩ := RC.leaf_same hA hm hok
  obtain ⟨hk, hcap, hlen, -⟩ := last_chunk pre
  obtain ⟨hOm, _hk2, hCm, hOo, hCc⟩ := pre_blocks pre
  have hnbO := H.blk hOm
  have hnbC := H.blk hCm
  have hpw := (List.pairwise_append.1 H.disj.2).2.1
  have hOC : Apart y.outer.ptr (24 * y.outer.cap.toNat) y.chunks[(r.nR / chunkRows)].1.ptr
      (rowBytes r.t * y.chunks[(r.nR / chunkRows)].1.cap.toNat) := (List.pairwise_append.1 hpw).2.2 _ hOo _ hCc
  have hOcap : y.chunks.length ≤ y.outer.cap.toNat := pre.outer.2.2.2
  have hkL : (r.nR / chunkRows) + 1 = y.chunks.length := by have := pre.nChunks; omega
  have hmod : r.nR % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  obtain ⟨hnwA, -⟩ := tA_nums P
  rw [lastHdr_eq hk] at h35
  -- the writes
  have hcls : ∀ a, InLim E (limRow r.T) a → InRange (r.tA + BitVec.ofNat 64 24) 8 a ∨
      InRange (y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows) + 16)) 8 a ∨
      InRange (y.chunks[(r.nR / chunkRows)].1.ptr + BitVec.ofNat 64 (rowBytes r.t * (r.nR % chunkRows)))
        (rowBytes r.t) a := by
    intro a ha
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only at hin
    · rw [Env.base_eq h0, show r.T.off + 32 = r.T.off + 8 + 24 by omega, tA_eq rfl,
        show r.T.off + 8 + 24 + 8 - (r.T.off + 8 + 24) = 8 by omega] at hin
      exact .inl hin
    · rw [Env.base_eq h3, h29, add_lit_ofNat] at hin
      exact .inr (.inl hin)
    · rw [Env.base_eq h4, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h35] at hin
      simp only [Nat.sub_zero, hrb] at hin
      exact .inr (.inr hin)
  have hX : ∀ a, InLim E (limRow r.T) a → r.PW a ∨ InRegions (y.blocks r.t) a := by
    intro a ha
    rcases hcls a ha with h | h | h
    · exact .inl (pw_tA P (inRange_of_off hnwA (o := 24) (k := 8) (by decide) h))
    · exact .inr ⟨_, hOm, inRange_of_off hnbO.2.1 (o := 24 * (r.nR / chunkRows) + 16) (k := 8) (by omega) h⟩
    · exact .inr ⟨_, hCm, inRange_of_off hnbC.2.1 (o := rowBytes r.t * (r.nR % chunkRows))
        (k := rowBytes r.t) (by rw [hcap]; exact slot_le _ hmod) h⟩
  have hTin : ∀ a, InRange (r.tA + BitVec.ofNat 64 24) 8 a → InRange r.tA 32 a := fun a h ↦
    inRange_of_off hnwA (o := 24) (k := 8) (by decide) h
  have hOin : ∀ a, InRange (y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows) + 16)) 8 a →
      InRange y.outer.ptr (24 * y.outer.cap.toNat) a := fun a h ↦
    inRange_of_off hnbO.2.1 (o := 24 * (r.nR / chunkRows) + 16) (k := 8) (by omega) h
  have hCin : ∀ a, InRange (y.chunks[(r.nR / chunkRows)].1.ptr +
      BitVec.ofNat 64 (rowBytes r.t * (r.nR % chunkRows))) (rowBytes r.t) a →
      InRange y.chunks[(r.nR / chunkRows)].1.ptr
        (rowBytes r.t * y.chunks[(r.nR / chunkRows)].1.cap.toNat) a := fun a h ↦
    inRange_of_off hnbC.2.1 (o := rowBytes r.t * (r.nR % chunkRows)) (k := rowBytes r.t)
      (by rw [hcap]; exact slot_le _ hmod) h
  have H' := H.write P hb hk' hso hX (fun a ha hc ↦ by
      rcases hcls a ha with h | h | h
      · obtain ⟨z, hz, hin⟩ := hc
        exact (BaseOk.rb_not_frame P (mem_ob (List.mem_append_right _ hz)) hin
          (BaseOk.tA_frame P (hTin a h))).elim
      · obtain ⟨z, hz, hin⟩ := hc
        obtain ⟨ch, hch, hz⟩ := List.mem_flatMap.1 hz
        have hzc : z ∈ y.chunks.flatMap fun ch ↦ ch.1.block (rowBytes r.t) :=
          List.mem_flatMap.2 ⟨ch, hpre.subset hch, hz⟩
        exact (not_inRange_of_apart' hnbO.2.1 (H.blk (List.mem_append_right _ hzc)).2.1
          ((List.pairwise_append.1 hpw).2.2 _ hOo z hzc) (hOin a h) hin).elim
      · exact cBk_slot P H pre hpre hk h hc)
    fun a ha hf ↦ by
      rcases hcls a ha with h | h | h
      · exact .inr (.inl (hTin a h))
      · exact (H.not_frame P hb hOm (hOin a h) hf).elim
      · exact (H.not_frame P hb hCm (hCin a h) hf).elim
  -- the words
  have hcnt : WordAt st'.data.dmem (r.tA + 24#64) 8 (r.nR + 1) := by
    have hl : (Sym.load 0 (r.T.off + 32) 8).eval E = BitVec.ofNat 64 r.nR :=
      tA_load (k := k) rfl hrs hg (o := r.T.off + 32) (j := 24) (by omega)
        (by rw [← e24]; exact pre.count)
    have := Pool.Fixups.wordAt_of_write hm h0 (r := 0) (off := r.T.off + 32) (n := 8)
      (by rw [r.Tok.hoff]; have := (show ∀ u < 6, rowsOff u ≤ 1424 by decide) _ r.Tok.ht; omega)
      (v := .bin .add .W64 (.load 0 (r.T.off + 32) 8) (.lit 1)) (fun i hi ↦ (W.mRow i hi).1)
      (by show BinOp.apply .add .W64 ((Sym.load 0 (r.T.off + 32) 8).eval E) _ = _
          rw [hl]; exact add1_64 _)
      (by show _ < 2 ^ 64; omega) (by decide)
    rwa [show r.T.off + 32 = r.T.off + 8 + 24 by omega, tA_eq rfl, ← e24] at this
  have hlen' : WordAt st'.data.dmem (y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows)) + 16#64) 8
      (r.nR % chunkRows + 1) := by
    have := Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 16) (n := 8) (by decide)
      (v := .bin .add .W64 (.var 51) (.lit 1)) (fun i hi ↦ (W.mRow i hi).2)
      (by show BinOp.apply .add .W64 (g 51) _ = _; rw [h51]; exact add1_64 _)
      (by show _ < 2 ^ 64; unfold chunkRows at *; omega) (by decide)
    rwa [h29, ← e16] at this
  have hkeep : ∀ a, ¬ InLim E (limRow r.T) a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ hso a ha
  have hagA : ∀ i < 24, st'.data.dmem.get? (r.tA + BitVec.ofNat 64 i) =
      st.data.dmem.get? (r.tA + BitVec.ofNat 64 i) := by
    intro i hi
    refine hkeep _ fun ha ↦ ?_
    have hin := (tA_byte P (j := i) (by omega)).1
    rcases hcls _ ha with h | h | h
    · have h1 := inR_num hnwA (o := 24) (n := 8) (by decide) (by decide) h
      have := toNat_off hnwA (o := i) (by omega)
      omega
    · exact H.not_tA P hb hOm (inRange_of_off hnbO.2.1 (o := 24 * (r.nR / chunkRows) + 16) (k := 8) (by omega) h) hin
    · exact H.not_tA P hb hCm (inRange_of_off hnbC.2.1 (o := rowBytes r.t * (r.nR % chunkRows))
        (k := rowBytes r.t) (by rw [hcap]; exact slot_le _ hmod) h) hin
  have hagO : ∀ p, InRange y.outer.ptr (24 * y.chunks.length) p →
      ¬ InRange (y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows) + 16)) 8 p →
      st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hp hn
    have hpO : InRange y.outer.ptr (24 * y.outer.cap.toNat) p := by
      unfold InRange at hp ⊢; omega
    refine hkeep _ fun ha ↦ ?_
    rcases hcls _ ha with h | h | h
    · exact H.not_tA P hb hOm hpO (inRange_of_off hnwA (o := 24) (k := 8) (by decide) h)
    · exact hn h
    · exact not_inRange_of_apart' hnbO.2.1 hnbC.2.1 hOC hpO (inRange_of_off hnbC.2.1
        (o := rowBytes r.t * (r.nR % chunkRows)) (k := rowBytes r.t)
        (by rw [hcap]; exact slot_le _ hmod) h)
  have hnwOL : NoWrap y.outer.ptr (24 * y.chunks.length) := by
    have := hnbO.2.1; unfold NoWrap at this ⊢; dsimp only at this; omega
  have post := postRow_at pre hnwOL hcnt hlen' hagA hagO
  refine RC.next hA hm hpc hok hcov W.hb_row (by decide)
    (fresh2_none (by simp [endCut, mkCut, rs0])) (fun q hq ↦ by simp [endCut, mkCut] at hq) rfl
    ⟨b, σc, postRow y r.nR, hb, by rw [postRow_blocks (by omega)]; exact H', post, rfl,
      by rw [postRow_fst hk]; exact hpre.map _, fun fs hfs f hf ↦ ?_⟩
  -- the row's fields
  obtain ⟨s, hs, hv, hlt⟩ := hfs k g st.data hg (row_frame P hA) f hf
  have hfl := List.all_eq_true.1 W.mFld _ hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
  obtain ⟨⟨hle, h8⟩, hw⟩ := hfl
  refine ⟨hrb ▸ hle, ?_⟩
  have := Pool.Fixups.wordAt_of_write hm h4 (r := 4) (off := f.1) (n := f.2.1) (hrb ▸ hle) (v := s)
    (fun i hi ↦ by simpa using List.all_eq_true.1 hw i (List.mem_range.2 hi)) hv hlt h8
  rwa [h35, ← lastHdr_eq hk, ← rowAt_post hk] at this

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
