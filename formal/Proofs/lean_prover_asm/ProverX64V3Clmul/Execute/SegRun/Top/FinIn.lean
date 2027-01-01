module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinCut
public import ProverX64V3Clmul.Pool.FinishCall.OutDrops
import ProverAsm.Heavy

/-!
# `finish`'s premises at the cut `AtFin` (x86-64)

From `FinCut`, for `finish`'s values `finG`: `FinPre` (`FinCut.finPre`), what the passes read outside the outputs (`FinCut.passOff`), and the outputs'
blocks as their drops free them (`FinCut.outsHeap`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunRoRegions segRunFrame AppendRoAt appendRoRegions)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks tableHdr memBytes)
open ProverX64V3Clmul.Pool.FinishCall (ASrc FinG SiteG outA live_eq live_mapped inRange_first)
open ProverX64V3Clmul.Trace.Append (Tbl centry chunksOf InLive)
open ProverX64V3Clmul.Trace.Append.Body (inRange_of_add)
open ProverX64V3Clmul.DropGlue.RunVec2 (runVec2Free runVec2Reads RunVec2Ok)
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {d : DataMem} {bl own : List Region}
  {tb : Option GPowHdr} {obl : Nat → List Region} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr}
  {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat}
  {n : Nat → Nat} {hd : Nat → List Region}

omit [Host] in
/-- A block of a list of one is what a `Vec`'s capacity is not zero for. -/
theorem cap_ne {h : VecHdr} {size : Nat} {b : Region} (hb : b ∈ h.block size) : h.cap ≠ 0 ∧ b = (h.ptr, size * h.cap.toNat) := by
  unfold VecHdr.block at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · exact ⟨‹_›, List.mem_singleton.1 hb⟩

omit [Host] in
/-- `RowSet::append`'s vtables are among its read-only objects. -/
theorem vt_append [Kraken.Labels] (t : Tbl) : (t.vtLabel, t.kind) ∈ appendVts := by
  cases t <;> decide

omit [Host] in
theorem vt_ro [Kraken.Labels] (t : Tbl) : (t.vt + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, vt_append t, rfl⟩)))

omit [Host] in
theorem tls_ro [Kraken.Labels] : (addrOf inTaskTlsld, 16) ∈ segRunRoRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))

namespace FinCut

/-! ## The stack -/

/-- **`FinStack`.** -/
theorem finStack (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) : (finG c P σ l d obl fx z).FinStack := by
  obtain ⟨it, hS⟩ := K.slots
  have hs := K.site.ctx.stack
  have hb := (K.lay.la.2.2 _ (K.lay.live_own (K.lay.own _ (.head _)))).2.2.2.2.2
  dsimp only at hb
  exact
    { frame := hs.frame
      align := hs.align
      sr := K.fit.sr
      sm := K.fit.sm
      sa := K.fit.sa
      sap := K.fit.sap
      sw := K.fit.sw
      sd := K.fit.sd
      L55 := by
        show wordOf d (c.R + 16#64) 8 < 2 ^ 55
        omega
      low := hs.low
      noLive := fun q hq ⟨b, hb, hin⟩ ↦
        not_inRange_of_apart (K.so.stackLive b hb) (K.lay.la.2.2 b hb).2.1 K.so.stack_noWrap ((stk_iff c d q).1 hq) hin
      wL := K.parts.wL
      wBase := K.parts.wBase
      wEnd := K.wEnd
      wSv := hS.la
      wMask := by
        have h := hS.mask
        norm_num at h ⊢
        exact h
      wRows := hS.rows }

/-! ## The pool -/

/-- What `finish` may give back is the call's. -/
theorem rs0_given (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64} (hq : InRegions (finG c P σ l d obl fx z).rs0 q) :
    InRegions (bl ++ own) q ∨ InRegions (objRegions c) q ∨ InRange (Top.site c P σ l d).it 1 q := by
  have e0 : (finG c P σ l d obl fx z).h0 = hk := hdrAt_vec K.lay.steps
  have V := K.lay.vals
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inl ⟨_, la_obj c, hq⟩)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inr hq)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inl ⟨_, ra_obj c, rows_ra hq⟩)
  refine .inl ⟨r, ?_, hq⟩
  rcases List.mem_append.1 hr with hr | hr
  · rw [e0] at hr
    exact List.mem_append_left _ (K.lay.blMem r (List.mem_append_right _ hr))
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨t, -, hr⟩ := List.mem_flatMap.1 hr
    refine List.mem_append_left _ (K.lay.blMem r (List.mem_append_left _ (FinLay.outer_run (F := finG c P σ l d obl fx z) K.lay t ?_)))
    rcases List.mem_append.1 hr with hr | hr
    · have hr : r ∈ ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).hc0 t).block 24 := hr
      rw [V.hc0] at hr
      exact List.mem_append_left _ hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).c0 t := List.mem_range.1 hi
      rw [V.c0] at hi
      show ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).cp0 t i, t.cb) ∈ _
      rw [V.cp0 t i hi]
      exact List.mem_append_right _ (chunk_mem (K.lay.tabs t) t hi)
  · exact List.mem_append_right _ (K.lay.own r hr)

/-- **`FinPool`.** -/
theorem finPool (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) : (finG c P σ l d obl fx z).FinPool c.rt where
  entry t := K.site.entry K.so (fun _ hq ↦ K.rs0_given hq) (vt_ro t)
  pub :=
    { topo := K.site.ctx.topo
      inTask := K.site.clear
      cellW := K.site.ctx.cellW
      w0 := by
        obtain ⟨_, _, -, -, -, -, h1⟩ := K.site.ready.1.1
        exact h1
      topoNw := K.site.ctx.topoNw
      poolNw := K.site.ctx.poolNw
      panicNw := K.site.ctx.panicNw
      itStatics := fun hs ↦ (K.site.ctx.stat (.inl hs)).it (BarFix.self _)
      itCell := fun hs ↦ (K.site.ctx.stat (.inr hs)).it (BarFix.self _)
      itOwn := K.site.ctx.itOff.1
      itGot := K.site.ctx.itOff.2.1 }
  tlt := K.site.ctx.tlt
  itM := K.site.ctx.itM
  itOff := K.site.ctx.itOff
  roPass hT q hq hw := K.site.image q (.inr (.inr ⟨hT, .inl hq⟩)) (K.pass_live hw)

/-! ## The steps and the lanes -/

/-- **`FinSteps`.** -/
theorem finSteps (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) (hB : ∀ b ∈ bl ++ own, ∀ i < c.threads, b ≠ lineBlock (l i)) : (finG c P σ l d obl fx z).FinSteps := by
  have e0 : hdrAt d c.la = hk := hdrAt_vec K.lay.steps
  have hs := K.lay.steps
  have eN : wordOf d (c.la + 16#64) 8 = nk := hs.2.2.1.2
  have blk : ∀ {b}, b ∈ hk.block 200 → b ∈ bl := fun hb ↦ K.lay.blMem _ (List.mem_append_right _ hb)
  have laNw : NoWrap c.la 24 := K.objs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (la_obj c))))
  have cap : 200 * hk.cap.toNat < 2 ^ 63 ∧ Mapped d hk.ptr (200 * nk) := by
    by_cases h0 : hk.cap = 0
    · have h1 : hk.cap.toNat = 0 := by rw [h0]; rfl
      have h2 := hs.2.2.2
      refine ⟨by omega, fun i hi ↦ by omega⟩
    · have hb := K.lay.la.2.2 _ (K.lay.live_bl (blk (mem_vecBlock hk 200 h0)))
      exact ⟨Nat.lt_trans hb.2.2.2.1 (by decide), fun i hi ↦ hb.1 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hs.2.2.2))⟩
  have L := fun j (hj : j < wordOf d (c.R + 16#64) 8) ↦ (K.lay.out j hj).lanes
  have eln : ∀ j, j < wordOf d (c.R + 16#64) 8 → (finG c P σ l d obl fx z).ln j = (hl j).ptr := fun j hj ↦
    ptrAt_eq (by have := (L j hj).2.1; rwa [show outA (ptrAt d (c.R + 24#64)) j + 560#64 + 8#64 = outA (ptrAt d (c.R + 24#64)) j + 568#64 from
      (ad_add _ 560 8).symm] at this)
  have w576 : ∀ j, j < wordOf d (c.R + 16#64) 8 → WordAt d (outA (ptrAt d (c.R + 24#64)) j + 576#64) 8 (n j) := fun j hj ↦ by
    have := (L j hj).2.2.1
    rwa [show outA (ptrAt d (c.R + 24#64)) j + 560#64 + 16#64 = outA (ptrAt d (c.R + 24#64)) j + 576#64 from (ad_add _ 560 16).symm] at this
  have enl : ∀ j, j < wordOf d (c.R + 16#64) 8 → (finG c P σ l d obl fx z).nl j = n j := fun j hj ↦ by
    have := (w576 j hj).2
    exact this
  -- output `j`'s lanes are in its block
  have lnB : ∀ j, j < wordOf d (c.R + 16#64) 8 → n j ≠ 0 → ((hl j).ptr, 200 * (hl j).cap.toNat) ∈ (hl j).block 200 ∧
      200 * n j ≤ 200 * (hl j).cap.toNat := fun j hj h0 ↦ by
    have h1 := (L j hj).2.2.2
    refine ⟨mem_vecBlock _ 200 fun h2 ↦ ?_, Nat.mul_le_mul_left _ h1⟩
    rw [h2] at h1
    exact h0 (Nat.eq_zero_of_le_zero h1)
  have hobl : ∀ j, j < wordOf d (c.R + 16#64) 8 → ∀ b ∈ (hl j).block 200, b ∈ own := fun j hj b hb ↦
    K.lay.obl_own hj ((K.lay.kinds hj).1 b (.inr (.inr (.inl hb))))
  exact
    { hdr := by
        show VecHdrAt d c.la (hdrAt d c.la) (wordOf d (c.la + 16#64) 8)
        rw [e0, eN]
        exact hs
      cap63 := by
        show 200 * (hdrAt d c.la).cap.toNat < _
        rw [e0]
        exact cap.1
      bytes := bytesOf_at (by
        show Mapped d (hdrAt d c.la).ptr (200 * wordOf d (c.la + 16#64) 8)
        rw [e0, eN]
        exact cap.2)
      B0len := bytesOf_length _ _ _
      blen := by
        show (bytesOf _ _ _).length ≤ 200 * (hdrAt d c.la).cap.toNat
        rw [bytesOf_length, e0, eN]
        exact Nat.mul_le_mul_left _ hs.2.2.2
      blk := fun b hb ↦ by
        have hb : b ∈ (hdrAt d c.la).block 200 := hb
        rw [e0] at hb
        exact ⟨K.lay.live_bl (blk hb), hB b (List.mem_append_left _ (blk hb))⟩
      svNw := laNw
      outNw := (K.lay.la.2.2 _ (K.lay.live_own (K.lay.own _ (.head _)))).2.2.2.2.2
      outLn := fun j hj ↦ by
        have := (L j hj).2.1
        rw [show outA (ptrAt d (c.R + 24#64)) j + 560#64 + 8#64 = outA (ptrAt d (c.R + 24#64)) j + 568#64 from (ad_add _ 560 8).symm] at this
        exact ptr_self this
      outNl := fun j hj ↦ word_self (w576 j hj)
      lnNw := fun j hj ↦ by
        rw [eln j hj, enl j hj]
        unfold NoWrap
        by_cases h0 : n j = 0
        · have := (hl j).ptr.isLt
          omega
        · obtain ⟨h1, h2⟩ := lnB j hj h0
          have := (K.lay.la.2.2 _ (K.lay.live_own (hobl j hj _ h1))).2.2.2.2.2
          dsimp only at this
          omega
      lanes := fun j hj q hq ↦ by
        rw [eln j hj, enl j hj] at hq
        have h0 : n j ≠ 0 := fun h0 ↦ by
          rw [h0] at hq
          exact absurd hq (Nat.not_lt_zero _)
        obtain ⟨h1, h2⟩ := lnB j hj h0
        have hq := (Nat.lt_of_lt_of_le hq h2)
        have ho := hobl j hj _ h1
        exact ⟨K.firm_blk (List.mem_append_right _ ho) (K.own_steps ho) hq, K.not_pass (K.lay.live_own ho) (K.kind_out hj (.inl h1)) hq⟩
      svOff := fun q hq ↦ ⟨(K.site.objs q ⟨_, la_obj c, hq⟩).1, fun hw ↦ K.obj_live (la_obj c) hq (K.pass_live hw), fun ⟨b, hb, hin⟩ ↦ by
        have hb : b ∈ (hdrAt d c.la).block 200 := hb
        rw [e0] at hb
        exact K.obj_live (la_obj c) hq ⟨b, K.lay.live_bl (blk hb), hin⟩⟩
      stepsOff := fun q ⟨b, hb, hq⟩ ↦ by
        have hb : b ∈ (hdrAt d c.la).block 200 := hb
        rw [e0] at hb
        exact ⟨(K.site.blk_quiet K.so (List.mem_append_left _ (blk hb)) hq).1,
          K.not_pass (K.lay.live_bl (blk hb)) (K.kind_run (List.mem_append_right _ hb)) hq⟩ }

/-! ## The bytes -/

/-- The pc of a source's row is none of the bytes that a pass writes. -/
theorem pc_keep (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) (t : Tbl) {j : Nat} (hj : j < wordOf d (c.R + 16#64) 8) {i : Nat} (hi : i < (X j t).chunks.length) {r : Nat}
    (hr : r < 16384) {b : Nat} (hb : b < 4) : ¬ (finG c P σ l d obl fx z).PassW ((X j t).chunks[i].ptr + BitVec.ofNat 64 (t.kind.size * r) +
      BitVec.ofNat 64 t.kind.pcOff + BitVec.ofNat 64 b) := by
  have hcb := K.lay.chunk_obl t hj hi
  have ho := (K.lay.kinds hj).1 _ (.inr (.inl hcb))
  have hlv := K.lay.live_own (K.lay.obl_own hj ho)
  have hlt := (K.lay.la.2.2 _ hlv).2.2.2.2.2
  dsimp only at hlt
  have hcbe : t.cb = t.kind.size * 16384 := Nat.mul_comm _ _
  have hpc : t.kind.pcOff + 4 ≤ t.kind.size := by cases t <;> decide
  have hrow : t.kind.size * r + t.kind.size ≤ t.kind.size * 16384 := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  rw [← ad_add, ← ad_add]
  have hin : InRange (X j t).chunks[i].ptr t.cb ((X j t).chunks[i].ptr + BitVec.ofNat 64 (t.kind.size * r + (t.kind.pcOff + b))) :=
    inRange_ofLt (by omega)
  rintro (⟨k, hk', x, hx, hq⟩ | hq)
  · -- a fixup's count
    obtain ⟨_, _, _, _, _, _, _, hS, -⟩ := K.parts.outs.segs k hk'
    obtain ⟨t', i', hi', r', hr', f, hf, e⟩ := fix_at (K.lay.out k hk').tabs hS hx
    have hco := Pool.FinishCall.countOff_le hf
    rw [size_idx] at hco
    have hcb' := K.lay.chunk_obl t' hk' hi'
    have ho' := (K.lay.kinds hk').1 _ (.inr (.inl hcb'))
    have h1 : t'.kind.size * r' + t'.kind.size ≤ t'.kind.size * 16384 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hr'
    have h2 : t'.cb = t'.kind.size * 16384 := Nat.mul_comm _ _
    have h3 : t'.cb ≤ 2 ^ 64 := by cases t' <;> decide
    rw [e] at hq
    have hq' := inRange_of_add hq (N := t'.cb) (by omega) h3
    have eb := live_eq K.lay.la hlv (K.lay.live_own (K.lay.obl_own hk' ho')) hin hq'
    have e1 : (X j t).chunks[i].ptr = (X k t').chunks[i'].ptr := congrArg Prod.fst eb
    have e2 : t.cb = t'.cb := congrArg Prod.snd eb
    rw [← e1] at hq
    have hkind : t.kind.size = t'.kind.size := by
      cases t <;> cases t' <;> first | rfl | exact absurd e2 (by decide)
    have hoff : ∀ u < 4, ∀ v < 4, t.kind.pcOff + u ≠ countOff t'.idx f + v := fun u hu v hv he ↦ by
      unfold FieldOk at hf
      unfold countOff at he
      cases t <;> cases t' <;> first
        | exact absurd e2 (by decide)
        | (simp [Tbl.idx, Tbl.kind, RowKind.pcOff] at he hf; omega)
    obtain ⟨v, hv, ev⟩ : ∃ v < 4, t.kind.size * r + t.kind.pcOff + b = t'.kind.size * r' + countOff t'.idx f + v := by
      have hlt' : (X j t).chunks[i].ptr.toNat + t'.cb < 2 ^ 64 := e2 ▸ hlt
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hq
      exact ⟨t.kind.size * r + t.kind.pcOff + b - (t'.kind.size * r' + countOff t'.idx f), by omega, by omega⟩
    rw [← hkind] at ev hco
    have hsz : 0 < t.kind.size := by omega
    have m1 := congrArg (· % t.kind.size) ev
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m1
    exact hoff b hb v hv m1
  · -- a count
    refine absurd hin ?_
    obtain ⟨b', hb', hin'⟩ := K.pass_counts hq
    intro hin
    have eb := live_eq K.lay.la hlv (K.lay.live _ (K.kind_mem (.inr hb'))) hin hin'
    subst eb
    rcases hb' with ⟨k, hk', h1⟩ | ⟨-, h1, -⟩
    · by_cases ek : k = j
      · subst ek
        exact ((K.lay.kinds hj).2.2.1 _ h1).1 hcb
      · exact K.lay.obl_ne hk' hj ek ((K.lay.kinds hk').1 _ (.inl h1)) ho
    · exact K.lay.disj _ h1 (K.lay.obl_own hj ho)

/-- What `RowSet::append` reads but the sources' rows and offsets. -/
theorem reads (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64} (hq : (finG c P σ l d obl fx z).Reads q) :
    (finG c P σ l d obl fx z).Firm q ∧ ¬ (finG c P σ l d obl fx z).PassW q := by
  have V := K.lay.vals
  have ro : ∀ {r}, r ∈ segRunRoRegions → InRange r.1 r.2 q → (finG c P σ l d obl fx z).Firm q ∧ ¬ (finG c P σ l d obl fx z).PassW q := fun hr hq ↦
    K.firm_off (K.site.ro q ⟨_, hr, hq⟩).1 (K.ro_live hr hq) (K.ro_obj hr hq (la_obj c))
  have stat : Statics q ∨ InRange P.cell 8 q → ¬ InLive σ q → (finG c P σ l d obl fx z).Firm q ∧ ¬ (finG c P σ l d obl fx z).PassW q := fun h1 h2 ↦
    ⟨⟨K.site.ctx.stat h1, fun ⟨b, hb, hin⟩ ↦ h2 ⟨b, by
      have hb : b ∈ (hdrAt d c.la).block 200 := hb
      rw [hdrAt_vec K.lay.steps] at hb
      exact K.lay.live_bl (K.lay.blMem b (List.mem_append_right _ hb)), hin⟩, fun hv ↦ by
        have := K.site.objs q ⟨_, la_obj c, hv⟩
        exact h1.elim this.2.1 this.2.2.1⟩, fun hw ↦ h2 (K.pass_live hw)⟩
  rcases hq with hq | ⟨t, i, hi, hq⟩ | ⟨t, hq⟩ | hq | hq | hq | ⟨t, j, hj, i, hi, hq⟩ | hq
  · have hr := rows_ra hq
    exact K.firm_off (K.site.objs q ⟨_, ra_obj c, hr⟩).1 (K.obj_live (ra_obj c) hr) (K.ra_la hr)
  · have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).c0 t := hi
    have hq : InRange (centry ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).hc0 t).ptr i + 8#64) 8 q := hq
    rw [V.c0] at hi
    rw [V.hc0] at hq
    have hcap := (K.lay.tabs t).1.2.2.2
    have h0 : (tableHdr rh t.idx).outer.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hcap
      exact absurd (Nat.lt_of_lt_of_le hi hcap) (Nat.not_lt_zero _)
    have hb : ((tableHdr rh t.idx).outer.ptr, 24 * (tableHdr rh t.idx).outer.cap.toNat) ∈ rowSetBlocks rh :=
      FinLay.outer_run (F := finG c P σ l d obl fx z) K.lay t (List.mem_append_left _ (mem_vecBlock _ 24 h0))
    have hbl := K.lay.blMem _ (List.mem_append_left _ hb)
    have hlt := (K.lay.la.2.2 _ (K.lay.live_bl hbl)).2.2.2.2.2
    dsimp only at hlt
    have hq := inRange_of_add (N := 24 * (tableHdr rh t.idx).outer.cap.toNat) (o := 24 * i + 8) (by rw [ad_add]; exact hq) (by omega) (by omega)
    exact ⟨K.firm_blk (List.mem_append_left _ hbl) (fun h1 ↦ (List.nodup_append.1 K.lay.blNodup).2.2 _ hb _ h1 rfl) hq,
      K.not_pass (K.lay.live_bl hbl) (K.kind_run (List.mem_append_left _ hb)) hq⟩
  · exact ro (vt_ro t) hq
  · exact ro tls_ro hq
  · exact stat (.inl hq) (K.site.image q (.inl hq))
  · exact stat (.inr hq) (K.cell_live hq)
  · have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).nc t j := hi
    have hq : InRange ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).cp t j + BitVec.ofNat 64 (24 * i) + 8#64) 16 q := hq
    rw [V.nc t j hj] at hi
    rw [V.cp t j hj] at hq
    have hcap := ((K.lay.out j hj).tabs t).1.2.2.2
    have h0 : (X j t).outer.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hcap
      exact absurd (Nat.lt_of_lt_of_le hi hcap) (Nat.not_lt_zero _)
    have hb := (K.lay.out j hj).outer t _ (mem_vecBlock _ 24 h0)
    have ho := K.lay.obl_own hj ((K.lay.kinds hj).1 _ (.inr (.inr (.inr hb))))
    have hlt := (K.lay.la.2.2 _ (K.lay.live_own ho)).2.2.2.2.2
    dsimp only at hlt
    have hq := inRange_of_add (N := 24 * (X j t).outer.cap.toNat) (o := 24 * i + 8) (by rw [ad_add]; exact hq) (by omega) (by omega)
    exact ⟨K.firm_blk (List.mem_append_right _ ho) (K.own_steps ho) hq, K.not_pass (K.lay.live_own ho) (K.kind_out hj (.inr hb)) hq⟩
  · have ho := K.lay.own _ (.head _)
    exact ⟨K.firm_blk (List.mem_append_right _ ho) (K.own_steps ho) hq, K.not_pass (K.lay.live_own ho) K.kind_arr hq⟩

/-- **`FinBytes`.** -/
theorem finBytes (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) (hB : (finG c P σ l d obl fx z).FinBlks) : (finG c P σ l d obl fx z).FinBytes := by
  have V := K.lay.vals
  have same : ∀ {r}, r ∈ segRunRoRegions → ∀ {q}, InRange r.1 r.2 q → InRange (c.ra + 48#64) 192 q → False := fun {_} hr {_} h1 h2 ↦
    K.ro_obj hr h1 (ra_obj c) (rows_ra h2)
  exact
    { reads := fun q hq ↦ K.reads hq
      srcs := fun q ⟨t, j, hj, i, hi, hq⟩ ↦ by
        have key : ∀ {b : Region}, b ∈ (finG c P σ l d obl fx z).A.Bs → ∀ {a k}, InBlock b a k → InRange a k q → (finG c P σ l d obl fx z).Firm q :=
          fun {b} hb {a k} hin hq ↦ by
            have ho := K.lay.own b hb
            have hlt := (K.lay.la.2.2 _ (K.lay.live_own ho)).2.2.2.2.2
            unfold InBlock at hin
            refine K.firm_blk (List.mem_append_right _ ho) (K.own_steps ho) ?_
            rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq ⊢
            omega
        rcases hq with hq | hq
        · obtain ⟨b, hb, hin⟩ := hB.srcB t j hj i hi
          exact key hb hin hq
        · obtain ⟨b, hb, hin⟩ := hB.offsB t j hj i hi
          exact key hb hin hq
      pcKeep := fun t j hj i hi r hr b hb ↦ by
        have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).nc t j := hi
        have hr : r < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).cl t j i := hr
        show ¬ (finG c P σ l d obl fx z).PassW ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).src t j i + _ + _ + _)
        rw [V.nc t j hj] at hi
        rw [V.cl t j hj i hi] at hr
        rw [V.src t j hj i hi]
        exact K.pc_keep t hj hi (Nat.lt_of_lt_of_le hr (Nat.min_le_left _ _)) hb
      noLive := fun q hq ↦ by
        rcases hq with hq | ⟨t, hq⟩ | hq | hq | hq | hq
        · exact K.obj_live (ra_obj c) (rows_ra hq)
        · exact K.ro_live (vt_ro t) hq
        · exact K.site.image q (.inl hq)
        · exact K.site.image q (.inr (.inl hq))
        · exact K.cell_live hq
        · exact K.ro_live tls_ro hq
      hdrApart := fun q hq ↦
        have hQ := K.site.objs q ⟨_, ra_obj c, rows_ra hq⟩
        ⟨fun ⟨t, h1⟩ ↦ same (vt_ro t) h1 hq, hQ.2.1, hQ.2.2.1, fun h1 ↦ same tls_ro h1 hq⟩
      vt := fun t ↦ (K.append.1 _ (vt_append t)).1
      vtNw := fun t ↦ (K.append.1 _ (vt_append t)).2
      xtlsNw := K.append.2.1
      xtlsOff := K.append.2.2 }

/-! ## `finish`'s premises -/

/-- **`FinPre`**: what holds where `finish` starts. -/
theorem finPre (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) : (finG c P σ l d obl fx z).FinPre c.rt := by
  have hl : ∀ b ∈ bl ++ own, ∀ i < c.threads, b ≠ lineBlock (l i) := fun b hb i hi e ↦ K.site.blks b hb (.inl ⟨i, hi, e⟩)
  have hB : (finG c P σ l d obl fx z).FinBlks := FinLay.finBlks (F := finG c P σ l d obl fx z) K.lay rfl (hdrAt_vec K.lay.steps) hl
  exact
    { stack := K.finStack
      pool := K.finPool
      steps := K.finSteps hl
      rows := FinLay.finRows (F := finG c P σ l d obl fx z) K.lay rfl rfl
      blks := hB
      bytes := K.finBytes hB }

/-- **`PassOff`**: `IN_TASK`'s address in the frame, and what the passes read outside the outputs. -/
theorem passOff (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) : PassOff (finG c P σ l d obl fx z) c.ra := by
  have Q : ∀ q, PassFixed (finG c P σ l d obl fx z) c.ra q → QuietRo (Top.site c P σ l d) q := by
    have k : ∀ {q}, Quiet (Top.site c P σ l d) q → QuietRo (Top.site c P σ l d) q := fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
    rintro q (hq | hq | hq | hq | hq)
    · exact K.site.ro q ⟨_, ro_jt, hq⟩
    · exact K.site.ro q ⟨_, ro_fixVt, hq⟩
    · exact K.site.ro q ⟨_, ro_cntVt, hq⟩
    · exact k (K.site.objs q ⟨_, ra_obj c, inRange_of_add (N := runBytes) (o := 32) hq (by decide) (by decide)⟩)
    · obtain ⟨m, h1, h2, -⟩ := K.tot
      have hq : InRange (ptrAt d (c.ra + 32#64)) (4 * wordOf d (c.ra + 40#64) 8) q := hq
      rw [K.psize] at hq
      exact k (K.site.blk_quiet K.so (List.mem_append_left _ h1) (Nat.lt_of_lt_of_le hq h2))
  exact ⟨K.site.inTask, fun q hq ↦ (Q q hq).1, fun _ q hq ↦ K.site.quietRo_pool (Q q hq), fun q hq hs ↦ (Q q hq).1.stk ((stk_iff c d q).2 hs)⟩

/-- **`OutsHeap`**: the outputs' blocks as their drops free them. -/
theorem outsHeap (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) : (finG c P σ l d obl fx z).OutsHeap obl := by
  have V := K.lay.vals
  -- live blocks at one address are one
  have one : ∀ {b b' : Region}, b ∈ own → b' ∈ own → b.1 = b'.1 → b = b' := fun {b b'} h1 h2 e ↦ by
    have p1 := (K.lay.la.2.2 b (K.lay.live_own h1)).2.2.2.2.1
    have p2 := (K.lay.la.2.2 b' (K.lay.live_own h2)).2.2.2.2.1
    exact live_eq K.lay.la (K.lay.live_own h1) (K.lay.live_own h2) (inRange_first p1) (e ▸ inRange_first p2)
  have cntB : ∀ {j}, j < wordOf d (c.R + 16#64) 8 → ((hc j).ptr, 4 * (hc j).cap.toNat) ∈ (hc j).block 4 := fun {j} hj ↦ by
    have hv := (K.lay.out j hj).counts.2.2.2
    refine mem_vecBlock _ 4 fun h0 ↦ ?_
    rw [h0] at hv
    exact absurd (Nat.lt_of_lt_of_le K.lay.pcs0 hv) (Nat.not_lt_zero _)
  have inO : ∀ {j}, j < wordOf d (c.R + 16#64) 8 → ∀ {b}, b ∈ (hc j).block 4 ∨ b ∈ chunksOfTabs (X j) ∨ b ∈ (hl j).block 200 ∨ b ∈ hd j → b ∈ own :=
    fun {_} hj {b} hb ↦ K.lay.obl_own hj ((K.lay.kinds hj).1 b hb)
  have nCnt : ∀ {j k}, j < wordOf d (c.R + 16#64) 8 → k < wordOf d (c.R + 16#64) 8 → ∀ {b}, b ∈ (hc j).block 4 → b ∉ chunksOfTabs (X k) :=
    fun {j k} hj hk {b} h1 h2 ↦ by
      by_cases e : j = k
      · subst e
        exact ((K.lay.kinds hj).2.2.1 b h1).1 h2
      · exact K.lay.obl_ne hj hk e ((K.lay.kinds hj).1 b (.inl h1)) ((K.lay.kinds hk).1 b (.inr (.inl h2)))
  exact
    { pos := K.lay.pos
      cap := K.wCap
      bs := rfl
      nodup := K.lay.nodup
      chunk := fun t j hj i hi ↦ by
        have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).nc t j := hi
        show ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).src t j i, t.cb) ∈ _
        rw [V.nc t j hj] at hi
        rw [V.src t j hj i hi]
        exact (K.lay.kinds hj).1 _ (.inr (.inl (K.lay.chunk_obl t hj hi)))
      cntOff := fun _ j hj t k hk' i hi e ↦ by
        have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).nc t k := hi
        have e : (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).op j =
          (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).src t k i := e
        rw [V.nc t k hk'] at hi
        rw [V.op j hj, V.src t k hk' i hi] at e
        have hb := K.lay.chunk_obl t hk' hi
        exact nCnt hj hk' (cntB hj) (one (inO hj (.inl (cntB hj))) (inO hk' (.inr (.inl hb))) e ▸ hb)
      ok := fun j hj ↦ (K.lay.out j hj).ok fun b hb ↦ Nat.lt_trans (K.lay.la.2.2 b (K.lay.live_own (K.lay.obl_own hj hb))).2.2.2.1 (by decide)
      free := fun j hj ↦ (K.lay.out j hj).free
      reads := fun j hj r hr ↦ by
        obtain ⟨b, hb, hw⟩ := (K.lay.out j hj).reads r hr
        have ho := (K.lay.kinds hj).1 b (.inr (.inr (.inr hb)))
        have hk0 := K.kind_out hj (.inr hb)
        refine ⟨b, ho, hw, fun t k hk' i hi e ↦ ?_, fun _ k hk' e ↦ ?_⟩
        · have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).nc t k := hi
          have e : b.1 = (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).src t k i := e
          rw [V.nc t k hk'] at hi
          rw [V.src t k hk' i hi] at e
          have hb' := K.lay.chunk_obl t hk' hi
          exact hk0 (.inl ⟨k, hk', one (K.lay.obl_own hj ho) (inO hk' (.inr (.inl hb'))) e ▸ hb'⟩)
        · have e : b.1 = (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).op k := e
          rw [V.op k hk'] at e
          exact hk0 (.inr (.inl ⟨k, hk', one (K.lay.obl_own hj ho) (inO hk' (.inl (cntB hk'))) e ▸ cntB hk'⟩)) }

end FinCut

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.finPre
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.passOff
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.outsHeap
