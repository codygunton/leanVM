module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushE2
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the new chunk's header

- `pushed_hdrS`: the new chunk's room to its header's store (`hdrStore`), region 3 the header's
  slot in the chunks' `Vec`'s block;
- `hdrS_hdr`: the header's store (`hdrSMem`: `CHUNK`, the block, length `0`; the chunks' length
  `L + 1`), to the last chunk's header (`hdrCut`), the table before the push (`preRow_new`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (add1_64)

public section

theorem ofNat_toNat64 (p : BitVec 64) : BitVec.ofNat 64 p.toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem e8 (x : BitVec 64) : x + 8#64 = x + BitVec.ofNat 64 8 := rfl
theorem e16 (x : BitVec 64) : x + 16#64 = x + BitVec.ofNat 64 16 := rfl
theorem e24 (x : BitVec 64) : x + 24#64 = x + BitVec.ofNat 64 24 := rfl

variable [Host] {k : Nat} {r : DC}

namespace DC

variable {T : DT} {g : Nat → BitVec 64} {st : MachineState} {b : PB} {σc : RtState}
  {nb : List Region}

omit [Host] in
/-- A byte of a range inside a region that does not wrap, as numbers. -/
theorem inR_num {b p : BitVec 64} {M o n : Nat} (hnw : NoWrap b M) (h : o + n ≤ M) (hn : 0 < n)
    (hp : InRange (b + BitVec.ofNat 64 o) n p) : b.toNat + o ≤ p.toNat ∧ p.toNat < b.toNat + o + n := by
  have e := toNat_off hnw (o := o) (by omega)
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hp
  exact hp

/-- A byte of a block of the push is no frame byte. -/
theorem Push.not_frame (P : r.Loc) (hb : r.BaseOk b) {d : MachineData} (H : r.Push b σc nb d)
    {y : Region} (hy : y ∈ nb) {p : BitVec 64} (hin : InRange y.1 y.2 p) :
    ¬ InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p := fun hf ↦ by
  rcases H.byte hb hy hin with h | h
  · exact frame_not_O P hf h
  · exact not_isNone_of_isSome (mapped_byte P.fr.mapped hf) h

/-- A byte of a block of the push is not table `t`'s. -/
theorem Push.not_tA (P : r.Loc) (hb : r.BaseOk b) {d : MachineData} (H : r.Push b σc nb d)
    {y : Region} (hy : y ∈ nb) {p : BitVec 64} (hin : InRange y.1 y.2 p) : ¬ InRange r.tA 32 p :=
  fun h ↦ H.not_frame P hb hy hin (BaseOk.tA_frame P h)

omit [Host] in
/-- The rows' blocks of the push: the chunks' `Vec`'s, then the chunks'. -/
theorem nb_new (p : BitVec 64) (o' : VecHdr) :
    (⟨o', r.xT.chunks ++ [newChunk p], r.nR⟩ : RowTable).blocks r.t =
      o'.block 24 ++ (r.cBk ++ [(p, r.cb)]) := by
  simp only [RowTable.blocks, List.flatMap_append, List.flatMap_singleton, newChunk, cBk]
  congr 2
  simp only [VecHdr.block, show (BitVec.ofNat 64 chunkRows = 0) ↔ False by decide, ↓reduceIte,
    cb]
  rw [Nat.mul_comm]
  rfl

omit [Host] in
/-- A `Vec`'s block with room: one region. -/
theorem block_of_room {h : VecHdr} {sz L : Nat} (hL : L < h.cap.toNat) :
    (h.ptr, sz * h.cap.toNat) ∈ h.block sz := by
  unfold VecHdr.block
  split
  · next h0 => rw [h0] at hL; simp at hL
  · exact List.mem_singleton_self _

/-- **The new chunk's room to its header's store.** -/
theorem pushed_hdrS (P : r.Loc) (hTr : r.T = T) (W : DW T)
    {st' : MachineState} (hA : r.At k (pushedCut T) r.qPushed g st)
    (hm : Match ((pushedCut T).envAt k g st.data) W.pushed st'.data)
    (hpc : st'.pc = Host.addrOf (k + (hdrStore T).i)) :
    r.At k (hdrStore T) r.qHdrS (gOf (σHdrS T) ((pushedCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hmod, b, σc, o', N, h49⟩ := hA.p
  set E := (pushedCut T).envAt k g st.data with hE
  have hrs : (pushedCut T).rs = rs0 ++ [] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, drainDChecks, drainedChecks, newChecks, rowChecks,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hk, hso⟩ := RC.leaf_same hA hm hok
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ↦ hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  have hptr : (Sym.load 0 (T.off + 16) 8).eval E = o'.ptr := by
    rw [tA_load (k := k) hTr hrs hg (o := T.off + 16) (j := 8) (by omega) (by rw [← e8]; exact N.outer.2.1),
      ofNat_toNat64]
  set g' := gOf (σHdrS T) E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := pushedCut T) (d := st.data) (by rfl) hg
  have h48 : g' 48 = g 48 := Arith.Reads.RC.gOf_keep rfl
  have h49' : g' 49 = BitVec.ofNat 64 r.L := (Arith.Reads.RC.gOf_keep rfl).trans h49
  have h53 : g' 53 = o'.ptr := (gOf_of rfl).trans hptr
  have hn3 : n3S.eval E = BinOp.apply .add .W64 (BitVec.ofNat 64 r.L)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 r.L) (BitVec.ofNat 64 2)) := by
    show BinOp.apply .add .W64 (E.vars 49) (BinOp.apply .mul .W64 (E.vars 49) _) = _
    rw [show E.vars 49 = g 49 from rfl, h49]; rfl
  have h28 : g' 28 = o'.ptr + BitVec.ofNat 64 (24 * r.L) := by
    rw [hg', gOf_of (σ := σHdrS T) (j := 28) rfl, eval_mkAdd64, eval_mkBin, hptr, hn3]
    exact n3_8 _ _
  have H' := N.push.write P N.base hk (X := fun _ ↦ False) (fun a _ ↦ hsame a) (fun _ h ↦ h.elim)
    (fun _ h _ ↦ h.elim) (fun _ h _ ↦ h.elim)
  have hreg := RC.regions_gh (k := k) (B := hdrStore T) (more := [(28, 24)]) rfl hg2 (d := st'.data)
  refine RC.next hA hm hpc hok (by simpa using hcov) W.hb_pushed (by rfl)
    (fresh2_nb (more := []) P N.base H' (B := hdrStore T) (j := 28) (len := 24) (by decide) rfl
      ro2_mkCut (mem_born (by decide)) hg2
      (fun q hq ↦ by cases hq) (List.mem_append_left _ (block_of_room N.room))
      (o := 24 * r.L) (by dsimp only; have := N.room; omega) h28) ?_ rfl
    ⟨hmod, b, σc, o', ⟨N.base,
      by rw [show gOf (σHdrS T) ((pushedCut T).envAt k g st.data) 48 = g 48 from h48]; exact H',
      by rw [show gOf (σHdrS T) ((pushedCut T).envAt k g st.data) 48 = g 48 from h48]; exact N.p0,
      N.room, ProverX64V3Clmul.Hints.VecHdrAt.of_agree N.outer fun p _ ↦ hsame p,
      fun i hi ↦ ProverX64V3Clmul.Hints.VecHdrAt.of_agree (N.old i hi) fun p _ ↦ hsame p,
      N.count.of_agree fun i _ ↦ hsame _, N.cap, N.align.1,
      by rw [show gOf (σHdrS T) ((pushedCut T).envAt k g st.data) 48 = g 48 from h48]; exact N.align.2⟩, h49', h53, h28⟩
  intro q hq
  simp only [hdrStore, mkCut, List.mem_singleton] at hq
  subst hq
  show (mkAdd64 (.var 53) (mkBin .mul .W64 n3S (.lit 8))).eval _ = _ + BitVec.ofInt 64 0
  rw [eval_mkAdd64, eval_mkBin, Env.base_eq (by rw [hreg]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h28]
  show g' 53 + BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 49)
    (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
  rw [h53, h49']
  exact n3_8 _ _

/-- **The new chunk's header's store**: to the last chunk's header. -/
theorem hdrS_hdr (P : r.Loc) (hTr : r.T = T) (W : DW T)
    {st' : MachineState} (hA : r.At k (hdrStore T) r.qHdrS g st)
    (hm : Match ((hdrStore T).envAt k g st.data) W.hdrS st'.data)
    (hpc : st'.pc = Host.addrOf (k + (hdrCut T).i)) :
    r.At k (hdrCut T) r.qHdr (gOf σHdrN ((hdrStore T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hmod, b, σc, o', N, h49, h53, h28⟩ := hA.p
  set E := (hdrStore T).envAt k g st.data with hE
  have hrs : (hdrStore T).rs = rs0 ++ [(28, 24)] := rfl
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have h3 : E.regions[3]? = some (g 28, 24) := by rw [hreg]; rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, drainDChecks, drainedChecks, newChecks, rowChecks,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hk, hso⟩ := RC.leaf_same hA hm hok
  have hmem := W.mHdrS
  have hb := N.base
  have H := N.push
  -- the table's numbers
  have RT := P.rows.tables r.t r.Tok.ht
  have hcnt0 : r.xT.count = r.nR := P.rows.counts r.t r.Tok.ht
  have hLn : r.L = r.nR / chunkRows := by
    have h1 := RT.nChunks
    rw [hcnt0] at h1
    show (r.c.rs r.t).chunks.length = _
    rw [h1]
    unfold chunkRows at *
    omega
  have hroom := N.room
  have hcap8 := N.cap
  have hoB : (o'.ptr, 24 * o'.cap.toNat) ∈ o'.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) :=
    List.mem_append_left _ (block_of_room hroom)
  obtain ⟨-, hnwO, -⟩ := H.blk hoB
  have hnwO' : o'.ptr.toNat + 24 * o'.cap.toNat ≤ 2 ^ 64 := hnwO
  obtain ⟨hnwA, eA, -, -, h8, htop⟩ := tA_nums P
  -- the writes
  have hcls : ∀ a, InLim E (limHdrS T) a →
      InRange (r.tA + BitVec.ofNat 64 16) 8 a ∨ InRange (o'.ptr + BitVec.ofNat 64 (24 * r.L)) 24 a := by
    intro a ha
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    simp only [limHdrS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at hin
    · rw [Env.base_eq h0, show T.off + 24 = T.off + 8 + 16 by omega, tA_eq hTr,
        show T.off + 8 + 16 + 8 - (T.off + 8 + 16) = 8 by omega] at hin
      exact .inl hin
    · rw [Env.base_eq h3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h28] at hin
      exact .inr hin
  have hX : ∀ a, InLim E (limHdrS T) a → r.PW a ∨ InRegions (o'.block 24 ++ (r.cBk ++ [(g 48, r.cb)])) a := by
    intro a ha
    rcases hcls a ha with h | h
    · exact .inl (pw_tA P (inRange_of_off hnwA (o := 16) (k := 8) (by decide) h))
    · exact .inr ⟨_, hoB, inRange_of_off hnwO (o := 24 * r.L) (k := 24) (by omega) h⟩
  have hpwN := List.pairwise_append.1 (List.pairwise_append.1 H.disj.2).2.1
  have H' := H.write P hb hk hso hX (fun a ha ⟨z, hz, hin⟩ ↦ by
      rcases hcls a ha with h | h
      · exact (BaseOk.rb_not_frame P (mem_ob (List.mem_append_right _ hz)) hin
          (BaseOk.tA_frame P (inRange_of_off hnwA (o := 16) (k := 8) (by decide) h))).elim
      · exact (not_inRange_of_apart' hnwO
          (H.blk (List.mem_append_right _ (List.mem_append_left _ hz))).2.1
          (hpwN.2.2 _ (block_of_room hroom) z (List.mem_append_left _ hz))
          (inRange_of_off hnwO (o := 24 * r.L) (k := 24) (by omega) h) hin).elim)
    fun a ha hf ↦ by
      rcases hcls a ha with h | h
      · exact .inr (.inl (inRange_of_off hnwA (o := 16) (k := 8) (by decide) h))
      · exact (H.not_frame P hb hoB (inRange_of_off hnwO (o := 24 * r.L) (k := 24) (by omega) h)
          hf).elim
  -- the kept bytes: neither `tA + 16` nor the new header
  have hkeep : ∀ a, ¬ InRange (r.tA + BitVec.ofNat 64 16) 8 a →
      ¬ InRange (o'.ptr + BitVec.ofNat 64 (24 * r.L)) 24 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a h1 h2 ↦ hso a fun ha ↦ (hcls a ha).elim h1 h2
  have tA_out : ∀ j < 32, ¬ InRange (o'.ptr + BitVec.ofNat 64 (24 * r.L)) 24 (r.tA + BitVec.ofNat 64 j) :=
    fun j hj hin ↦ H.not_tA P hb hoB (inRange_of_off hnwO (o := 24 * r.L) (k := 24) (by omega) hin)
      (tA_byte P hj).1
  have tA16 : ∀ j < 32, (j < 16 ∨ 24 ≤ j) → ¬ InRange (r.tA + BitVec.ofNat 64 16) 8 (r.tA + BitVec.ofNat 64 j) := by
    intro j hj hj' hin
    have e1 := toNat_off hnwA (o := 16) (by omega)
    have e2 := toNat_off hnwA (o := j) hj
    unfold NoWrap at hnwA
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e2] at hin
    omega
  have oldOut : ∀ i < r.L, ∀ j < 24, ¬ InRange (r.tA + BitVec.ofNat 64 16) 8
      (o'.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) ∧
      ¬ InRange (o'.ptr + BitVec.ofNat 64 (24 * r.L)) 24 (o'.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := by
    intro i hi j hj
    have hin : InRange o'.ptr (24 * o'.cap.toNat) (o'.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := by
      rw [add_lit_ofNat]; exact inRange_off0 (by omega)
    refine ⟨fun h ↦ H.not_tA P hb hoB hin (inRange_of_off hnwA (o := 16) (k := 8) (by decide) h), fun h ↦ ?_⟩
    have h1 := inR_num hnwO (o := 24 * r.L) (n := 24) (by omega) (by decide) h
    have e2 := toNat_off2 hnwO (o := 24 * i) (o' := j) (by omega)
    rw [e2] at h1
    omega
  -- the words written
  have wLen : WordAt st'.data.dmem (r.tA + BitVec.ofNat 64 16) 8 (r.L + 1) := by
    have := Pool.Fixups.wordAt_of_write hm h0 (r := 0) (off := T.off + 24) (n := 8)
      (by rw [← hTr, r.Tok.hoff]
          have := (show ∀ u < 6, rowsOff u ≤ 1424 by decide) _ r.Tok.ht; omega)
      (v := .bin .add .W64 (.var 49) (.lit 1))
      (fun i hi ↦ by
        rw [hmem]; simp only [hdrSMem, findWrite, true_and]
        split
        · rw [Nat.add_sub_cancel_left]
        · omega)
      (by show BinOp.apply .add .W64 (g 49) _ = _; rw [h49]; exact add1_64 _)
      (by have := o'.cap.isLt; show _ < 2 ^ 64; omega) (by decide)
    rwa [show T.off + 24 = T.off + 8 + 16 by omega, tA_eq hTr] at this
  have wr : ∀ {off : Nat} {v : Sym} {x : Nat}, off + 8 ≤ 24 →
      (∀ i < 8, findWrite 3 (off + i) W.hdrS.mem = some (v, i)) → v.eval E = BitVec.ofNat 64 x →
      x < 2 ^ 64 → WordAt st'.data.dmem (o'.ptr + BitVec.ofNat 64 (24 * r.L) + BitVec.ofNat 64 off) 8 x :=
    fun hle hw hv hx ↦ by
      have := Pool.Fixups.wordAt_of_write hm h3 hle hw hv (by show _ < 256 ^ 8; omega) (by decide)
      rwa [h28] at this
  have wCap : WordAt st'.data.dmem (o'.ptr + BitVec.ofNat 64 (24 * r.L)) 8 16384 := by
    have := wr (off := 0) (v := .lit 16384) (by decide)
      (fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl) rfl (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have wPtr : WordAt st'.data.dmem (o'.ptr + BitVec.ofNat 64 (24 * r.L) + 8#64) 8 (g 48).toNat :=
    wr (off := 8) (v := .var 48) (by decide)
      (fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl)
      (ofNat_toNat64 _).symm (g 48).isLt
  have wZ : WordAt st'.data.dmem (o'.ptr + BitVec.ofNat 64 (24 * r.L) + 16#64) 8 0 :=
    wr (off := 16) (v := .lit 0) (by decide)
      (fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl) rfl (by decide)
  -- the table before the push
  have hout : VecHdrAt st'.data.dmem r.tA o' (r.L + 1) := by
    obtain ⟨w0, w8', -, -⟩ := N.outer
    refine ⟨w0.of_agree fun j hj ↦ hkeep _ (tA16 j (by omega) (by omega)) (tA_out j (by omega)),
      w8'.of_agree fun j hj ↦ ?_, by rw [e16]; exact wLen, by omega⟩
    rw [e8, add_lit_ofNat]
    exact hkeep _ (tA16 _ (by omega) (by omega)) (tA_out _ (by omega))
  have hold : ∀ i (hi : i < r.xT.chunks.length),
      VecHdrAt st'.data.dmem (o'.ptr + BitVec.ofNat 64 (24 * i)) r.xT.chunks[i].1 r.xT.chunks[i].2 :=
    fun i hi ↦ ProverX64V3Clmul.Hints.VecHdrAt.of_agree (N.old i hi) fun p hp ↦ by
      rw [← base_off (o'.ptr + BitVec.ofNat 64 (24 * i)) p]
      unfold InRange at hp
      exact hkeep _ (oldOut i hi _ hp).1 (oldOut i hi _ hp).2
  have hnew : VecHdrAt st'.data.dmem (o'.ptr + BitVec.ofNat 64 (24 * r.xT.chunks.length))
      ⟨BitVec.ofNat 64 chunkRows, g 48⟩ 0 := ⟨wCap, wPtr, wZ, Nat.zero_le _⟩
  have hcnt : WordAt st'.data.dmem (r.tA + 24#64) 8 r.nR := by
    refine N.count.of_agree fun j hj ↦ ?_
    rw [e24, add_lit_ofNat]
    exact hkeep _ (tA16 _ (by omega) (by omega)) (tA_out _ (by omega))
  have pre := preRow_new RT hcnt0 hmod hout hold hnew hcnt hcap8 N.align.1 N.align.2
  -- the ghosts
  set g' := gOf σHdrN E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := hdrStore T) (d := st.data) (by decide) hg
  have hn1 : (Sym.bin .add .W64 (.var 49) (.lit 1)).eval E = BitVec.ofNat 64 (r.L + 1) := by
    show BinOp.apply .add .W64 (g 49) _ = _; rw [h49]; exact add1_64 _
  have h29 : g' 29 = o'.ptr + BitVec.ofNat 64 (24 * r.L) :=
    (gOf_of rfl).trans (lastHdr_eval (Pv := .var 53) h53 hn1 (by have := o'.cap.isLt; omega))
  have h50 : g' 50 = g' 29 := (gOf_of rfl).trans (gOf_of rfl).symm
  have h53' : g' 53 = o'.ptr := (Arith.Reads.RC.gOf_keep rfl).trans h53
  have h52 : g' 52 = BinOp.apply .add .W64 (BitVec.ofNat 64 (r.L + 1))
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 (r.L + 1)) (BitVec.ofNat 64 2)) := by
    rw [hg', gOf_of (σ := σHdrN) (j := 52) rfl]
    show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.var 49) (.lit 1)).eval E) (BinOp.apply .mul .W64
      ((Sym.bin .add .W64 (.var 49) (.lit 1)).eval E) _) = _
    rw [hn1]; rfl
  have h48' : g' 48 = g 48 := Arith.Reads.RC.gOf_keep rfl
  have hnb : (⟨o', r.xT.chunks ++ [newChunk (g 48)], r.nR⟩ : RowTable).blocks r.t =
      o'.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) := nb_new _ _
  have hreg2 := RC.regions_gh (k := k) (B := hdrCut T) (more := [(29, 24)]) rfl hg2 (d := st'.data)
  refine RC.next hA hm hpc hok hcov W.hb_hdrS (by decide)
    (fresh2_nb (more := []) P hb H' (B := hdrCut T) (j := 29) (len := 24) (by decide) rfl
      ro2_mkCut (mem_born (by decide)) hg2
      (fun q hq ↦ by cases hq) hoB (o := 24 * r.L) (by dsimp only; omega) h29) ?_ rfl
    ⟨b, σc, ⟨o', r.xT.chunks ++ [newChunk (g 48)], r.nR⟩, ⟨hb, by rw [hnb]; exact H', pre,
      List.prefix_append _ _⟩,
      h29.trans (by rw [hLn])⟩
  intro q hq
  simp only [hdrCut, mkCut, lastAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb3 : ((hdrCut T).envAt k g' st'.data).base 3 = g' 29 := Env.base_eq (by rw [hreg2]; rfl)
  rcases hq with rfl | rfl
  · show g' 50 = _ + BitVec.ofInt 64 0
    rw [hb3, h50, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8))).eval _ = _ + BitVec.ofInt 64 24
    rw [eval_mkAdd64, eval_mkBin, hb3, h29]
    show g' 53 + BinOp.apply .mul .W64 (g' 52) (BitVec.ofNat 64 8) = _
    rw [h53', h52, n3_8, BitVec.add_assoc, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add]
    congr 2

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
