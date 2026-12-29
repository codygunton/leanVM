module

public import ProverX64V3Clmul.Pool.FinishCall.AppendCall
public import ProverX64V3Clmul.Pool.FinishCall.FixPre
public import ProverX64V3Clmul.Pool.FinishCall.CntPre
public import ProverX64V3Clmul.Trace.Append.Body.RowsModel

/-!
# What `finish` finds at its start: its own blocks, and the run's old rows kept (x86-64)

`FinEntry` is the part of the cut `AtFin` of `segments::run` (branch union-2, `Execute/SegRun/Top/Cuts.lean`) that `finish`'s
code after the passes needs and `FinPre` does not say: where the counts are, and that `steps`' header is in no live block. It is an
INPUT: `AtFin` is not on this base. Each field names its producer there.

From it, with no more input:

- `FinEntry.passW`: the two passes write in the outputs' blocks and the run's counts only: a fixup's count is in a chunk of rows
  (`seg_in`, from `FixPre.segs`), a serial count in an output's counts or the run's;
- `FinPre.blk_still`: a byte of the `RowSet`'s and the outputs' blocks is one that only the passes may write;
- `Here.old_rows`: the run's rows, in memory at `L567`, are there at `RowSet::append`'s call.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Trace (Row)
open ProverAsm.Contract.Layout (XrowAt SrowAt DrowAt JrowAt KrowAt)
open ProverX64V3Clmul.Trace.Append (Tbl InLive centry not_own_of_live RowMem RowsIn xrow_mem srow_mem drow_mem jrow_mem krow_mem
  inBlock_inRange)
open ProverX64V3Clmul.Trace.Append.Body (inRange_of_add)

@[expose] public section

/-- **The rows of a `RowSet` at `a`**, as the tables read them: its six `Rows<T>`, 32 bytes apart (`Tbl.H`). -/
structure RowSetIn (d : DataMem) (a : BitVec 64) (t : ProverAsm.Model.Witness.Tables.Trace) : Prop where
  xor : RowsIn 24 XrowAt d (a + BitVec.ofNat 64 Tbl.xor.H) t.xor
  mul : RowsIn 24 XrowAt d (a + BitVec.ofNat 64 Tbl.mul.H) t.mul
  set : RowsIn 16 SrowAt d (a + BitVec.ofNat 64 Tbl.set.H) t.set
  deref : RowsIn 24 DrowAt d (a + BitVec.ofNat 64 Tbl.deref.H) t.deref
  jump : RowsIn 24 JrowAt d (a + BitVec.ofNat 64 Tbl.jump.H) t.jump
  keccak : RowsIn 176 KrowAt d (a + BitVec.ofNat 64 Tbl.kec.H) t.keccak

namespace FinG

/-- **What `finish` finds at `L567`, beyond `FinPre`.** INPUT facts of the cut `AtFin` (union-2), none stated by a theorem of this
base. The producer of each there:
- `cnts`: each output's counts' block holds a count for each of the `P` pcs: `AtFin.model` (`OutAt.run`, `RunAt.counts`), the
  block among the function's (`ownLive`); that they are as many as the run's is `OutsHeld.counts`, a clause of the branch union-2b;
- `tot`: the run's counts are in a live block, none of the `RowSet`'s or the outputs': `ObjsHeld` (`RunAt.counts`), `disj`;
- `svLive`: `steps`' header, an object of the caller, is in no live block: `Sofar.objsLive`. -/
structure FinEntry (F : FinG) : Prop where
  cnts : ∀ j < F.L, F.P ≠ 0 → ∃ n, (F.A.op j, n) ∈ F.A.Bs ∧ 4 * F.P ≤ n
  tot : F.P ≠ 0 → ∃ b ∈ F.σ.live, b ∉ F.A.sfBlks ++ F.A.Bs ∧ InBlock b F.tot (4 * F.P)
  svLive : ∀ q, InRange F.sv 24 q → ¬ InLive F.σ q

end FinG

end

public section

/-! ## Rows kept -/

/-- **A table's rows stay** where memory agrees on its `RowSet` words, its chunks' buffer and its chunks. -/
theorem rowsIn_of_agree {α γ : Type} [Row α] {k : RowKind} {toT : α → γ} {rowAt : DataMem → BitVec 64 → γ → Prop}
    (hk : RowMem k toT rowAt) {d d' : DataMem} {a : BitVec 64} {rows : Array γ} (h : RowsIn k.size rowAt d a rows)
    {hc : VecHdr} {n : Nat} {cp : Nat → BitVec 64} (hv : RawVecAt d a hc) (hn : WordAt d (a + 16#64) 8 n)
    (hp : ∀ c < n, WordAt d (centry hc.ptr c + 8#64) 8 (cp c).toNat) (hcap : n ≤ hc.cap.toNat) (h63 : 24 * hc.cap.toNat < 2 ^ 63)
    (e1 : ∀ q, InRange a 32 q → d'.get? q = d.get? q) (e2 : ∀ q, InRange hc.ptr (24 * hc.cap.toNat) q → d'.get? q = d.get? q)
    (e3 : ∀ c < n, ∀ q, InRange (cp c) (16384 * k.size) q → d'.get? q = d.get? q) : RowsIn k.size rowAt d' a rows := by
  have hw : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
    fun ho h ↦ h.of_agree fun i hi ↦ e1 _ (inRange_word (by decide) (by omega))
  obtain ⟨h0, p, n', h1, h2, hr⟩ := h
  obtain rfl : n' = n := Trace.Append.wordAt_eq h2 hn
  obtain rfl : p = hc.ptr := BitVec.eq_of_toNat_eq (Trace.Append.wordAt_eq h1 hv.2)
  refine ⟨hw (by decide) h0, hc.ptr, n', hw (o := 8) (by decide) h1, hw (o := 16) (by decide) h2, fun i hi ↦ ?_⟩
  obtain ⟨hc', hnw, q, len, hq, hl, hlt, hqw, ha⟩ := hr i hi
  have he : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (centry hc.ptr (i / 16384) + BitVec.ofNat 64 o) 8 v →
      WordAt d' (centry hc.ptr (i / 16384) + BitVec.ofNat 64 o) 8 v := fun ho h ↦ h.of_agree fun i' hi' ↦ e2 _ (by
    unfold centry
    rw [add_ofNat_add_ofNat]
    exact inRange_word (by omega) (by omega))
  obtain rfl : q = cp (i / 16384) := BitVec.eq_of_toNat_eq (Trace.Append.wordAt_eq hq (hp _ hc'))
  refine ⟨hc', hnw, cp (i / 16384), len, he (o := 8) (by decide) hq, he (o := 16) (by decide) hl, hlt, hqw,
    hk.agree ha fun b hb ↦ e3 _ hc' _ ?_⟩
  have hs : k.size ≤ 176 := by cases k <;> decide
  have h1 : k.size * (i % 16384) + k.size ≤ 16384 * k.size := by
    have := Nat.mul_le_mul_left k.size (show i % 16384 + 1 ≤ 16384 by omega)
    rwa [Nat.mul_succ, Nat.mul_comm k.size 16384] at this
  exact inRange_word (by omega) (by omega)

theorem Tbl.mem_all (tb : Tbl) : tb ∈ Tbl.all := by cases tb <;> decide

/-- A table of the fixups' discriminants. -/
theorem tbl_of_idx {t : Nat} (h : t < 6) : ∃ tb : Tbl, tb.idx = t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨.xor, rfl⟩, ⟨.mul, rfl⟩, ⟨.set, rfl⟩, ⟨.deref, rfl⟩, ⟨.jump, rfl⟩, ⟨.kec, rfl⟩]

theorem rowSize_idx (tb : Tbl) : rowSize tb.idx = tb.kind.size := by cases tb <;> rfl

theorem countOff_le {t i : Nat} (h : FieldOk t i) : countOff t i + 4 ≤ rowSize t := by
  unfold FieldOk at h
  unfold countOff rowSize
  split_ifs at h ⊢ <;> omega

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {rs : BitVec 64}

/-! ## Where the passes write -/

/-- **A fixup's count is a count of a row of its output**: field `f` of row `r` of a chunk. -/
theorem seg_at (h : F.FinPre rt) (hx : F.FixPre sb) {k : Nat} (hk : k < F.L) {x : BitVec 64 × Nat} (hxm : x ∈ F.fx k) :
    ∃ tb : Tbl, ∃ c < F.A.nc tb k, ∃ r < F.A.cl tb k c, ∃ f, FieldOk tb.idx f ∧
      x.1 = F.A.src tb k c + BitVec.ofNat 64 (tb.kind.size * r + countOff tb.idx f) := by
  obtain ⟨s, fp, ctrl, t, cp, nch, addr, hA, -⟩ := hx.segs k hk
  rw [hA.list] at hxm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxm
  obtain ⟨tb, htb⟩ := tbl_of_idx (hA.fixup i i.2).tableLt
  obtain ⟨hc, hf, dp, len, hdp, hlen, hlt, ha⟩ := hA.count i i.2
  obtain ⟨w1, w2⟩ := hA.chunks _ (hA.fixup i i.2).tableLt
  generalize s.fixups[i.1] = f at *
  have ea : ∀ o, outA F.base k + 48#64 + BitVec.ofNat 64 (tb.H + o) =
      F.base + BitVec.ofNat 64 (584 * k) + BitVec.ofNat 64 (48 + o + 32 * f.table) := fun o ↦ by
    rw [← htb, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add_ofNat]
    congr 2
    unfold Tbl.H
    omega
  have hcp := h.rows.cp tb k hk
  have hnc := h.rows.nc tb k hk
  rw [ea] at hcp hnc
  obtain e1 : cp f.table = F.A.cp tb k := BitVec.eq_of_toNat_eq (Trace.Append.wordAt_eq w1 hcp)
  obtain e2 : nch f.table = F.A.nc tb k := Trace.Append.wordAt_eq w2 hnc
  rw [e1] at hdp hlen
  rw [e2] at hc
  have hs := h.rows.srcW tb k hk _ hc
  have hl := h.rows.cl tb k hk _ hc
  have ev : ∀ o, (F.A.Q F.base F.L 0 tb).vec k (f.row / 2 ^ 14) + BitVec.ofNat 64 o =
      F.A.cp tb k + BitVec.ofNat 64 (24 * (f.row / 2 ^ 14) + o) := fun o ↦ add_ofNat_add_ofNat _ _ _
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ev] at hs
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ev] at hl
  obtain rfl := Trace.Append.wordAt_eq hdp hs
  obtain rfl := Trace.Append.wordAt_eq hlen hl
  rw [← htb] at ha hf
  rw [rowSize_idx] at ha
  refine ⟨tb, _, hc, _, hlt, f.field, hf, ?_⟩
  dsimp only
  rw [ha, Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A fixup's count is in a chunk of its output's rows.** -/
theorem seg_in (h : F.FinPre rt) (hx : F.FixPre sb) {k : Nat} (hk : k < F.L) {q : BitVec 64} (hq : segReg F.fx k q) :
    ∃ tb : Tbl, ∃ c < F.A.nc tb k, InRange (F.A.src tb k c) (tb.kind.size * F.A.cl tb k c) q := by
  obtain ⟨x, hxm, hq⟩ := hq
  obtain ⟨tb, c, hc, r, hr, f, hf, ha⟩ := seg_at h hx hk hxm
  refine ⟨tb, c, hc, ?_⟩
  obtain ⟨b, hb, hin⟩ := h.blks.srcB tb k hk c hc
  have h63 := (h.app_pos (List.mem_append_right _ hb)).2
  have hsz := inBlock_size hin
  have hco := countOff_le hf
  rw [rowSize_idx] at hco
  have hr' : tb.kind.size * r + tb.kind.size ≤ tb.kind.size * F.A.cl tb k c := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  rw [ha] at hq
  exact inRange_of_add hq (by omega) (by omega)

/-- **The passes write in the outputs' blocks and the run's counts only.** -/
theorem FinEntry.passW (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) {q : BitVec 64}
    (hq : F.PassW q) : (∃ b ∈ F.A.Bs, InRange b.1 b.2 q) ∨ (F.P ≠ 0 ∧ InRange F.tot (4 * F.P) q) := by
  rcases hq with ⟨k, hk, hq⟩ | ⟨j, hj, i, -, hi, -, hq⟩
  · obtain ⟨tb, c, hc', hin⟩ := seg_in h hx hk hq
    obtain ⟨b, hb, hB⟩ := h.blks.srcB tb k hk c hc'
    exact .inl ⟨b, hb, inBlock_inRange hB (h.live.2.2 b (h.blks.live b (List.mem_append_right _ hb))).2.1 hin⟩
  · have hq' : InRange (countAddr F.tot F.seg j i) 4 q := hq
    have hP : F.P ≠ 0 := by omega
    have hnw := hc.totNw
    unfold countAddr at hq'
    split at hq'
    · exact .inr ⟨hP, inRange_of_add hq' (by omega) (by omega)⟩
    · have hi' : i - 1 < F.L := by omega
      rw [hc.seg _ hi'] at hq'
      obtain ⟨n, hb, hn⟩ := e.cnts _ hi' hP
      have h63 := (h.app_pos (List.mem_append_right _ hb)).2
      dsimp only at h63
      exact .inl ⟨_, hb, inRange_of_add hq' (by omega) (by omega)⟩

/-! ## The blocks' bytes -/

/-- **A byte of the `RowSet`'s or the outputs' blocks is one that only the passes may write**, and none of `steps`' block. -/
theorem FinPre.blk_still (h : F.FinPre rt) {b : BitVec 64 × Nat} (hb : b ∈ F.A.sfBlks ++ F.A.Bs) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : F.Still q ∧ ¬ InRegions (F.h0.block 200) q := by
  have hl := h.blks.live b hb
  have la := h.live
  have E := h.pool.entry .xor
  refine ⟨⟨live_mapped la hl hq, ⟨not_own_of_live la hl hq, fun l hs i hi hin ↦ ?_, fun i hi hin ↦ ?_⟩,
    fun hs ↦ h.stack.noLive q hs ⟨b, hl, hq⟩, fun hi ↦ h.bytes.noLive q (.inr (.inr (.inr (.inl hi)))) ⟨b, hl, hq⟩, fun hT ↦ ?_⟩,
    fun ⟨s, hs, hin⟩ ↦ h.blks.steps b hb (live_eq la hl (h.steps.blk s hs).1 hq hin ▸ hs)⟩
  · have e := BarFix.one hin
    exact E.rt.2.2.2.2.1.2.1 b hl l hs i hi (by rw [e]; exact hq)
  · rcases hin with hin | hin
    · exact (h.tls i hi).2.2.2.2.2.2 q (.inl hin) b hl hq
    · exact h.blks.lines b hb i hi (live_eq la hl ((h.tls i hi).2.1 (linePos hin)) hq hin)
  · have off : ∀ {q}, InRange b.1 b.2 q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := fun hq hp ↦
      (E.shared.2.2.2.1 _ hp).2.2.2 ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))), hq⟩
    refine ⟨fun hp ↦ off hq (.inl (.inl hp)), fun hp ↦ off hq ?_⟩
    rcases hp with hp | ⟨w, -, hw, hp⟩
    · exact .inr (.inr ⟨hT, hp⟩)
    · exact .inr (.inl ⟨w, hw, .inr hp⟩)

/-- Such a byte is `Firm`. -/
theorem FinEntry.blk_firm (e : F.FinEntry) (h : F.FinPre rt) {b : BitVec 64 × Nat} (hb : b ∈ F.A.sfBlks ++ F.A.Bs) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : F.Firm q :=
  have s := h.blk_still hb hq
  { s.1 with steps := s.2, sv := fun hv ↦ e.svLive q hv ⟨b, h.blks.live b hb, hq⟩ }

/-- **No pass writes a block of the `RowSet`.** -/
theorem FinEntry.sf_kept (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) {b : BitVec 64 × Nat}
    (hb : b ∈ F.A.sfBlks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ F.PassW q := fun hw ↦ by
  have hl := h.blks.live b (List.mem_append_left _ hb)
  rcases e.passW h hx hc hw with ⟨b', hb', hin⟩ | ⟨hP, hin⟩
  · exact h.blks.bsOther b' hb' (live_eq h.live hl (h.blks.live b' (List.mem_append_right _ hb')) hq hin ▸ hb)
  · obtain ⟨b', hl', hn, hB⟩ := e.tot hP
    have hin' := inBlock_inRange hB (h.live.2.2 b' hl').2.1 hin
    exact hn (List.mem_append_left _ (live_eq h.live hl hl' hq hin' ▸ hb))

/-! ## The run's old rows -/

section
variable {σ2 σ' : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 d1 dS : DataMem} {hh : VecHdr} {pp : BitVec 64} {m : MachineData}

/-- **A byte of the `RowSet`'s blocks at the call is `L567`'s.** -/
theorem Here.sf_same (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    {b : BitVec 64 × Nat} (hb : b ∈ F.A.sfBlks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : m.dmem.get? q = F.d.get? q :=
  H.firm0 ⟨e.blk_firm H.pre (List.mem_append_left _ hb) hq, e.sf_kept H.pre hx hc hb hq⟩

/-- One table of `old_rows`. -/
theorem Here.old_tab {α γ : Type} [Row α] {tb : Tbl} {toT : α → γ} {rowAt : DataMem → BitVec 64 → γ → Prop}
    (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hk : RowMem tb.kind toT rowAt) {rows : Array γ}
    (h : RowsIn tb.kind.size rowAt F.d (F.rows + BitVec.ofNat 64 tb.H) rows) :
    RowsIn tb.kind.size rowAt m.dmem (F.rows + BitVec.ofNat 64 tb.H) rows := by
  have hp := H.pre
  have mem : ∀ {b}, b ∈ F.A.sfBlk tb → b ∈ F.A.sfBlks := fun hb ↦ List.mem_flatMap.mpr ⟨tb, Tbl.mem_all tb, hb⟩
  refine rowsIn_of_agree hk h (hp.rows.vec tb) (hp.rows.clen tb) (hp.rows.ptrs tb) (hp.rows.c0cap tb) (hp.rows.cap63 tb)
    (fun q hq ↦ H.firm0 (hp.rows_firm (tb.hdr_rows hp.rows.sfNw hq))) (fun q hq ↦ ?_)
    fun c hc' q hq ↦ H.sf_same e hx hc (b := (F.A.cp0 tb c, tb.cb)) (mem (List.mem_append_right _
      (List.mem_map.mpr ⟨c, List.mem_range.mpr hc', rfl⟩))) hq
  have h0 : (F.A.hc0 tb).cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hq
    unfold InRange at hq
    simp at hq
  exact H.sf_same e hx hc (b := ((F.A.hc0 tb).ptr, 24 * (F.A.hc0 tb).cap.toNat)) (mem (List.mem_append_left _ (by
    simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton]))) hq

/-- **The run's rows at `RowSet::append`'s call are `L567`'s.** -/
theorem Here.old_rows (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    {t : ProverAsm.Model.Witness.Tables.Trace} (h : RowSetIn F.d F.rows t) : RowSetIn m.dmem F.rows t where
  xor := H.old_tab (tb := .xor) e hx hc xrow_mem h.xor
  mul := H.old_tab (tb := .mul) e hx hc xrow_mem h.mul
  set := H.old_tab (tb := .set) e hx hc srow_mem h.set
  deref := H.old_tab (tb := .deref) e hx hc drow_mem h.deref
  jump := H.old_tab (tb := .jump) e hx hc jrow_mem h.jump
  keccak := H.old_tab (tb := .kec) e hx hc krow_mem h.keccak

end

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.rowsIn_of_agree
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.seg_at
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.seg_in
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.FinEntry.passW
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.FinPre.blk_still
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.FinEntry.sf_kept
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.old_rows
