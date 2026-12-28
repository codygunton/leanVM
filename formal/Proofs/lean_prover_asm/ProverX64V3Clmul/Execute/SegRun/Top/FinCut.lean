module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinBlk
import ProverAsm.Heavy

/-!
# `finish`'s bytes at the cut `AtFin` (x86-64)

`FinCut` joins what is known where `finish` starts: `AtFin`'s parts, the layout `FinLay` of the outputs and the run's rows, and the pool `AtSite`. From
it, for `finish`'s values `finG`:

- `FinCut.pass_kind`: a byte that one of `finish`'s passes writes is in a chunk of an output's rows, an output's counts, or the run's counts;
- `FinCut.quiet_blk`, `quiet_obj`, `ro_live`, …: which bytes no pass writes and no part of a dispatch touches;.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunRoRegions segRunFrame AppendRoAt appendRoRegions)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks tableHdr memBytes)
open ProverX64V3Clmul.Pool.FinishCall (ASrc FinG SiteG outA live_eq live_mapped inRange_first)
open ProverX64V3Clmul.Trace.Append (Tbl centry chunksOf InLive)
open ProverX64V3Clmul.Trace.Append.Body (inRange_of_add)
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The callees' stacks fit** in the call's stack of `S` bytes below its frame, of which `drain` has `Sd`. -/
structure StackParts.Fit (z : StackParts) (S Sd : Nat) : Prop where
  sr : z.Sr ≤ S
  sm : z.Sm ≤ S
  sa : z.Sa ≤ S
  sap : z.Sap + 232 ≤ S
  sw : z.Sw ≤ z.Sap
  sd : Sd + drainFrame ≤ z.Sap

/-- **What is known where `finish` starts** (the module doc), at memory `d`. -/
structure FinCut [Host] (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) (bl own : List Region)
    (tb : Option GPowHdr) (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (z : StackParts) (rh : List RowsHdr)
    (Nr : Tbl → Nat) (hk : VecHdr) (nk : Nat) (hc hl : Nat → VecHdr) (X : Nat → Tbl → RowsHdr) (N : Nat → Tbl → Nat) (pcs : Nat)
    (n : Nat → Nat) (hd : Nat → List Region) : Prop where
  so : Sofar c σ (bl ++ own) tb d
  site : AtSite c P σ l tb (bl ++ own) d
  lay : FinLay c σ d bl own obl (wordOf d (c.R + 16#64) 8) (ptrAt d (c.R + 24#64)) rh Nr hk nk hc hl X N pcs n hd
  parts : Parts c d bl own (ptrAt d (c.R + 24#64)) obl (wordOf d (c.R + 16#64) 8) fx sb (ptrAt d (c.ra + 32#64)) (wordOf d (c.ra + 40#64) 8) rh
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl ++ own)
  tot : ∃ m, (ptrAt d (c.ra + 32#64), m) ∈ bl ∧ 4 * pcs ≤ m ∧ (ptrAt d (c.ra + 32#64), m) ∉ rowSetBlocks rh ∧
    (ptrAt d (c.ra + 32#64), m) ∉ hk.block 200
  psize : wordOf d (c.ra + 40#64) 8 = pcs
  wEnd : WordAt d (c.R + 104#64) 8 (outA (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8)).toNat
  wCap : WordAt d (c.R + 192#64) 8 (wordOf d (c.R + 16#64) 8)
  slots : ∃ it, HeadSlots c it d
  append : AppendRoAt d
  pre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0
  fit : z.Fit (c.S + WalkMem.walkFrame) P.Sd

/-- **The blocks that the passes write in**: a chunk of an output's rows, an output's counts, the run's counts. -/
def PassKind (L : Nat) (bl : List Region) (tot : BitVec 64) (rh : List RowsHdr) (hk : VecHdr) (hc : Nat → VecHdr) (X : Nat → Tbl → RowsHdr)
    (b : Region) : Prop :=
  (∃ k < L, b ∈ chunksOfTabs (X k)) ∨ (∃ k < L, b ∈ (hc k).block 4) ∨ (b.1 = tot ∧ b ∈ bl ∧ b ∉ rowSetBlocks rh ∧ b ∉ hk.block 200)

end

public section

/-! ## A fixup's count -/

/-- **A fixup's count is field `f` of row `r` of a chunk** of its output's rows. -/
theorem fix_at {d : DataMem} {o : BitVec 64} {s : ProverAsm.Model.Segments.Segment} {fp ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable ProverAsm.Model.Segments.Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} {X : Tbl → RowsHdr} {N : Tbl → Nat}
    (hR : ∀ tb : Tbl, RowsAt d (o + 48#64 + BitVec.ofNat 64 tb.H) (X tb) (N tb)) (h : SegFixupsAt d o s fp ctrl t cp nch addr l)
    {x : BitVec 64 × Nat} (hx : x ∈ l) :
    ∃ tb i, ∃ hi : i < (X tb).chunks.length, ∃ r < 16384, ∃ f, FieldOk tb.idx f ∧
      x.1 = (X tb).chunks[i].ptr + BitVec.ofNat 64 (tb.kind.size * r + countOff tb.idx f) := by
  rw [h.list] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨tb, htb⟩ := Pool.FinishCall.tbl_of_idx (h.fixup i i.2).tableLt
  obtain ⟨hc, hf, dp, len, hdp, hlen, hlt, ha⟩ := h.count i i.2
  obtain ⟨w1, w2⟩ := h.chunks _ (h.fixup i i.2).tableLt
  generalize s.fixups[i.1] = f at *
  have hN := hR tb
  have ea : ∀ k, o + 48#64 + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 k = o + BitVec.ofNat 64 (48 + k + 32 * f.table) := fun k ↦ by
    rw [← htb, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← ad_add, ← ad_add]
    congr 2
    unfold Tbl.H
    omega
  have hp := hN.1.2.1
  have hn := hN.1.2.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ea] at hp
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ea] at hn
  have ecp : cp f.table = (X tb).outer.ptr := BitVec.eq_of_toNat_eq (w1.2.symm.trans hp.2)
  have enc : nch f.table = (X tb).chunks.length := w2.2.symm.trans hn.2
  have hc' : f.row / 2 ^ 14 < (X tb).chunks.length := enc ▸ hc
  have hv := (tab_vals hN).2.2.2 _ hc'
  have ev : ∀ k, centry (X tb).outer.ptr (f.row / 2 ^ 14) + BitVec.ofNat 64 k = cp f.table + BitVec.ofNat 64 (24 * (f.row / 2 ^ 14) + k) := fun k ↦ by
    rw [ecp, ad_add]
    rfl
  have hv1 := hv.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ev] at hv1
  have edp := hdp.2.symm.trans hv1.2
  refine ⟨tb, _, hc', f.row % 2 ^ 14, Nat.mod_lt _ (by decide), f.field, htb ▸ hf, ?_⟩
  dsimp only
  rw [ha, edp, ← htb, size_idx, Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {d : DataMem} {bl own : List Region}
  {tb : Option GPowHdr} {obl : Nat → List Region} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr}
  {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat}
  {n : Nat → Nat} {hd : Nat → List Region}

namespace FinCut

/-! ## Where the passes write -/

/-- The blocks of `PassKind` are the call's. -/
theorem kind_mem (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {b : Region}
    (hb : PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X b) : b ∈ bl ++ own := by
  rcases hb with ⟨k, hk, hb⟩ | ⟨k, hk, hb⟩ | ⟨-, hb, -⟩
  · exact List.mem_append_right _ (K.lay.obl_own hk ((K.lay.kinds hk).1 _ (.inr (.inl hb))))
  · exact List.mem_append_right _ (K.lay.obl_own hk ((K.lay.kinds hk).1 _ (.inl hb)))
  · exact List.mem_append_left _ hb

/-- A byte that the count pass writes is in a block of counts. -/
theorem pass_counts (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64}
    (hq : ∃ j < (finG c P σ l d obl fx z).P, slotReg (finG c P σ l d obl fx z).tot (finG c P σ l d obl fx z).seg (finG c P σ l d obl fx z).L j q) :
    ∃ b, ((∃ k < wordOf d (c.R + 16#64) 8, b ∈ (hc k).block 4) ∨
      (b.1 = ptrAt d (c.ra + 32#64) ∧ b ∈ bl ∧ b ∉ rowSetBlocks rh ∧ b ∉ hk.block 200)) ∧ InRange b.1 b.2 q := by
  obtain ⟨j, hj, i, -, hi, -, hq⟩ := hq
  have hq : InRange (countAddr (ptrAt d (c.ra + 32#64)) (finG c P σ l d obl fx z).seg j i) 4 q := hq
  have hj : j < pcs := K.psize ▸ hj
  have hi : i < wordOf d (c.R + 16#64) 8 + 1 := Nat.lt_of_lt_of_eq hi (Nat.zero_add _)
  unfold countAddr at hq
  split at hq
  · obtain ⟨m, h1, h2, h3, h4⟩ := K.tot
    have hlt := (K.lay.la.2.2 _ (K.lay.live_bl h1)).2.2.2.2.2
    dsimp only at hlt
    exact ⟨_, .inr ⟨rfl, h1, h3, h4⟩, inRange_of_add hq (by dsimp only; omega) (by dsimp only; omega)⟩
  · have hk' : i - 1 < wordOf d (c.R + 16#64) 8 := by omega
    have e : (finG c P σ l d obl fx z).seg (i - 1) = (hc (i - 1)).ptr := K.lay.vals.op _ hk'
    have hv := (K.lay.out _ hk').counts.2.2.2
    have h0 : (hc (i - 1)).cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hv
      exact absurd (Nat.lt_of_lt_of_le K.lay.pcs0 hv) (Nat.not_lt_zero _)
    have hb := mem_vecBlock (hc (i - 1)) 4 h0
    have hlt := (K.lay.la.2.2 _ (K.lay.live_own (K.lay.obl_own hk' ((K.lay.kinds hk').1 _ (.inl hb))))).2.2.2.2.2
    dsimp only at hlt
    rw [e] at hq
    exact ⟨_, .inl ⟨_, hk', hb⟩, inRange_of_add hq (by dsimp only; omega) (by dsimp only; omega)⟩

/-- **A byte that a pass writes is in a block of `PassKind`.** -/
theorem pass_kind (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64}
    (hq : (finG c P σ l d obl fx z).PassW q) :
    ∃ b, PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X b ∧ InRange b.1 b.2 q := by
  rcases hq with ⟨k, hk', x, hx, hq⟩ | hq
  · obtain ⟨_, _, _, _, _, _, _, hS, -⟩ := K.parts.outs.segs k hk'
    obtain ⟨t, i, hi, r, hr, f, hf, e⟩ := fix_at (K.lay.out k hk').tabs hS hx
    refine ⟨_, .inl ⟨k, hk', K.lay.chunk_obl t hk' hi⟩, ?_⟩
    have hco := Pool.FinishCall.countOff_le hf
    rw [size_idx] at hco
    have h1 : t.kind.size * r + t.kind.size ≤ t.kind.size * 16384 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hr
    have h2 : t.cb = t.kind.size * 16384 := Nat.mul_comm _ _
    have h3 : t.cb ≤ 2 ^ 64 := by cases t <;> decide
    rw [e] at hq
    exact inRange_of_add hq (by omega) h3
  · obtain ⟨b, hb, hin⟩ := K.pass_counts hq
    exact ⟨b, .inr hb, hin⟩

/-- A byte in no live block is one that no pass writes. -/
theorem pass_live (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64}
    (hq : (finG c P σ l d obl fx z).PassW q) : InLive σ q := by
  obtain ⟨b, hb, hin⟩ := K.pass_kind hq
  exact ⟨b, K.lay.live b (K.kind_mem hb), hin⟩

/-- A byte of a live block of another kind is one that no pass writes. -/
theorem not_pass (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {b : Region} (hb : b ∈ σ.live)
    (hn : ¬ PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X b) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ (finG c P σ l d obl fx z).PassW q := fun hw ↦ by
  obtain ⟨b', hb', hin⟩ := K.pass_kind hw
  exact hn (live_eq K.lay.la hb (K.lay.live _ (K.kind_mem hb')) hq hin ▸ hb')

/-- Neither a block of the run's rows nor the steps' is of those kinds. -/
theorem kind_run (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {b : Region}
    (hb : b ∈ rowSetBlocks rh ++ hk.block 200) : ¬ PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X b := by
  have hbl := K.lay.blMem b hb
  rintro (⟨k, hk', h1⟩ | ⟨k, hk', h1⟩ | ⟨-, -, h1, h2⟩)
  · exact K.lay.disj b hbl (K.lay.obl_own hk' ((K.lay.kinds hk').1 _ (.inr (.inl h1))))
  · exact K.lay.disj b hbl (K.lay.obl_own hk' ((K.lay.kinds hk').1 _ (.inl h1)))
  · exact (List.mem_append.1 hb).elim h1 h2

/-- A block of an output that is neither a chunk of rows nor its counts is of none of them. -/
theorem kind_out (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {j : Nat} (hj : j < wordOf d (c.R + 16#64) 8)
    {b : Region} (hb : b ∈ (hl j).block 200 ∨ b ∈ hd j) :
    ¬ PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X b := by
  have ho : b ∈ obl j := (K.lay.kinds hj).1 b (.inr (.inr hb))
  rintro (⟨k, hk', h1⟩ | ⟨k, hk', h1⟩ | ⟨-, h1, -⟩)
  · by_cases e : k = j
    · subst e
      have := (K.lay.kinds hj).2.2.2 b h1
      exact hb.elim this.1 this.2
    · exact K.lay.obl_ne hk' hj e ((K.lay.kinds hk').1 _ (.inr (.inl h1))) ho
  · by_cases e : k = j
    · subst e
      have := (K.lay.kinds hj).2.2.1 b h1
      exact hb.elim this.2.1 this.2.2
    · exact K.lay.obl_ne hk' hj e ((K.lay.kinds hk').1 _ (.inl h1)) ho
  · exact K.lay.disj b h1 (K.lay.obl_own hj ho)

/-- Nor is the outputs' array. -/
theorem kind_arr (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) :
    ¬ PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X (ptrAt d (c.R + 24#64), 584 * wordOf d (c.R + 16#64) 8) := by
  have hn := (List.nodup_cons.1 K.lay.nodup).1
  have key : ∀ k < wordOf d (c.R + 16#64) 8, (ptrAt d (c.R + 24#64), 584 * wordOf d (c.R + 16#64) 8) ∉ obl k := fun k hk' h1 ↦
    hn (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk', h1⟩)
  rintro (⟨k, hk', h1⟩ | ⟨k, hk', h1⟩ | ⟨-, h1, -⟩)
  · exact key k hk' ((K.lay.kinds hk').1 _ (.inr (.inl h1)))
  · exact key k hk' ((K.lay.kinds hk').1 _ (.inl h1))
  · exact K.lay.disj _ h1 (K.lay.own _ (.head _))

/-! ## The objects and the read-only data -/

/-- **An object's byte is in no live block.** -/
theorem obj_live (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {r : Region} (hr : r ∈ objRegions c) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ InLive σ q := fun ⟨b, hb, hin⟩ ↦
  not_inRange_of_apart (K.so.objsLive r hr b hb) (K.objs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ hr))))
    (K.lay.la.2.2 b hb).2.1 hin hq

theorem ra_obj (c : Ctx) : (c.ra, runBytes) ∈ objRegions c := .tail _ (.tail _ (.head _))

theorem la_obj (c : Ctx) : (c.la, 24) ∈ objRegions c := .tail _ (.tail _ (.tail _ (.head _)))

/-- The `RowSet` is in the run. -/
theorem rows_ra {q : BitVec 64} (hq : InRange (c.ra + 48#64) 192 q) : InRange c.ra runBytes q :=
  inRange_of_add (o := 48) hq (by decide) (by decide)

/-- The run is apart from the steps' header. -/
theorem ra_la (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64} (hq : InRange c.ra runBytes q) :
    ¬ InRange c.la 24 q := fun hq' ↦ by
  have hp := (List.pairwise_append.1 (List.pairwise_append.1 K.objs.2).1).1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
  have h1 : Apart c.ra runBytes c.la 24 := hp.2.2.2.1
  exact not_inRange_of_apart h1 (K.objs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (ra_obj c)))))
    (K.objs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (la_obj c))))) hq' hq

/-- **A read-only byte of the call is in no live block.** -/
theorem ro_live (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {r : Region} (hr : r ∈ segRunRoRegions) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ InLive σ q := fun ⟨b, hb, hin⟩ ↦ by
  have hB : RoByte c q := roByte_of hr hq
  rcases (K.so.swap b).1 hb with ⟨h1, -⟩ | h1
  · have h2 := (K.pre.segRo.2.1 r hr).2.2.2 (q - r.1).toNat hq
    rw [addr_of_sub'] at h2
    exact h2.2.2.2.2.2.2 b h1 hin
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact K.so.off_block hB h1 hin
    · refine (K.so.image q hB).2.1 (.inr ?_)
      revert h1
      unfold Hints.tableNew
      split
      · exact fun h1 ↦ ⟨_, rfl, b, h1, hin⟩
      · exact fun h1 ↦ absurd h1 List.not_mem_nil

/-- A read-only byte of the call is in none of its objects. -/
theorem ro_obj (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {r : Region} (hr : r ∈ segRunRoRegions) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) {o : Region} (ho : o ∈ objRegions c) : ¬ InRange o.1 o.2 q := fun hin ↦
  (K.so.image q (roByte_of hr hq)).1.2.2.2 ⟨o, List.mem_append_left _ ho, hin⟩

/-- `WORKER_ID` is in no live block. -/
theorem cell_live (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64} (hq : InRange P.cell 8 q) :
    ¬ InLive σ q := fun ⟨b, hb, hin⟩ ↦ by
  have hT : 0 < c.threads := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := K.site.ready.1.1
    exact h1
  have e : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := K.site.ready.1.2.2.2.2.1
  exact (K.site.ctx.tls 0 hT).2.2.2.2.2.2 q (.inr (.inl (e ▸ hq))) b hb hin

/-! ## Bytes that only the passes write -/

/-- **A quiet byte that is none of the steps'** header or block is `Firm`. -/
theorem firm {q : BitVec 64} (h1 : Quiet (Top.site c P σ l d) q) (h2 : ¬ InRegions (hk.block 200) q) (h3 : ¬ InRange c.la 24 q)
    (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) : (finG c P σ l d obl fx z).Firm q where
  toStill := h1.1
  steps := by
    show ¬ InRegions ((hdrAt d c.la).block 200) q
    rw [hdrAt_vec K.lay.steps]
    exact h2
  sv := h3

/-- A byte of a block of the call but the steps' is `Firm`. -/
theorem firm_blk (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {b : Region} (hb : b ∈ bl ++ own)
    (hs : b ∉ hk.block 200) {q : BitVec 64} (hq : InRange b.1 b.2 q) : (finG c P σ l d obl fx z).Firm q :=
  firm (K.site.blk_quiet K.so hb hq) (fun ⟨b', hb', hin⟩ ↦ hs (live_eq K.lay.la (K.lay.live b hb)
    (K.lay.live_bl (K.lay.blMem b' (List.mem_append_right _ hb'))) hq hin ▸ hb'))
    (fun hv ↦ K.obj_live (la_obj c) hv ⟨b, K.lay.live b hb, hq⟩) K

/-- A byte in no live block, quiet and none of the steps' header, is `Firm` and no pass writes it. -/
theorem firm_off (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {q : BitVec 64} (h1 : Quiet (Top.site c P σ l d) q)
    (h2 : ¬ InLive σ q) (h3 : ¬ InRange c.la 24 q) : (finG c P σ l d obl fx z).Firm q ∧ ¬ (finG c P σ l d obl fx z).PassW q :=
  ⟨firm h1 (fun ⟨b, hb, hin⟩ ↦ h2 ⟨b, K.lay.live_bl (K.lay.blMem b (List.mem_append_right _ hb)), hin⟩) h3 K, fun hw ↦ h2 (K.pass_live hw)⟩

/-- An output's block is not the steps'. -/
theorem own_steps (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) {b : Region} (hb : b ∈ own) : b ∉ hk.block 200 :=
  fun hs ↦ K.lay.disj b (K.lay.blMem b (List.mem_append_right _ hs)) hb

end FinCut

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.fix_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.pass_kind
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.ro_live
