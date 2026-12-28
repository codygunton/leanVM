module

public import ProverX64V3Clmul.Execute.SegRun.Top.AppRows
public import ProverX64V3Clmul.Pool.FinishCall.Entry
public import ProverX64V3Clmul.Execute.WalkMem.RowsAppend
import ProverAsm.Heavy

/-!
# `RowSet::append`'s end is steps' rows appended (x86-64)

`rowsAppended_of`: what the call leaves (`TabOut`, by its own values: chunks, their addresses, the tables'
ends) is `WalkMem.RowsAppended`, the `RowSet` going from the shape `rh` to `appHdrs hc cp E`, for steps whose
rows on each table are the parts' rows one after the other (`hE`), each with its bytecode count increased by
the part's offset at its pc (`hF`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt RowsAppended rowSetBlocks rowBytes stepRows
  tableHdr chunkRows)
open ProverX64V3Clmul.Trace.Append (Tbl Parts CallG AppendCallPre centry chunksOf)
open ProverX64V3Clmul.Trace.Append.Body (TabOut rowsE outBlk)
open ProverX64V3Clmul.Pool.FinishCall (tbl_of_idx)

@[expose] public section

/-- The header of a table of `E` rows: its chunks' `Vec` `hc`, chunk `c` at `cp c`. -/
def appHdr (hc : VecHdr) (cp : Nat → BitVec 64) (E : Nat) : RowsHdr :=
  ⟨hc, (List.range (chunksOf E)).map fun c ↦ ⟨16384#64, cp c⟩⟩

/-- The `RowSet`'s headers. -/
def appHdrs (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64) (E : Tbl → Nat) : List RowsHdr :=
  Tbl.all.map fun tb ↦ appHdr (hc tb) (cp tb) (E tb)

end

public section

theorem tbl_H (tb : Tbl) : tb.H = 32 * tb.idx := rfl

theorem tbl_idx_lt (tb : Tbl) : tb.idx < 6 := Nat.lt_succ_of_le tb.idx_le

theorem tbl_idx_inj {tb t : Tbl} (h : tb ≠ t) : tb.idx ≠ t.idx := by
  cases tb <;> cases t <;> first | exact absurd rfl h | decide

theorem rowBytes_get (tb : Tbl) (h : tb.idx < rowBytes.length) : rowBytes[tb.idx] = tb.kind.size := by
  cases tb <;> rfl

theorem tableHdr_app (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64) (E : Tbl → Nat) (tb : Tbl) :
    tableHdr (appHdrs hc cp E) tb.idx = appHdr (hc tb) (cp tb) (E tb) := by
  cases tb <;> rfl

theorem rowBytes_tbl (tb : Tbl) : rowBytes.getD tb.idx 0 = tb.kind.size := by cases tb <;> rfl

/-- A row's address, by the table's header or by its chunks' addresses. -/
theorem rowAddr_app {hc : VecHdr} {cp : Nat → BitVec 64} {E i : Nat} (tb : Tbl) (hi : i < E) :
    WalkMem.rowAddr (appHdr hc cp E) tb.kind.size i = ProverAsm.Runtime.rowAddr tb.kind cp i := by
  have h : i / 16384 < ((List.range (chunksOf E)).map fun c ↦ (⟨16384#64, cp c⟩ : VecHdr)).length := by
    rw [List.length_map, List.length_range]
    unfold chunksOf
    omega
  unfold WalkMem.rowAddr appHdr
  dsimp only
  rw [List.getD_eq_getElem?_getD, show i / chunkRows = i / 16384 from rfl, List.getElem?_eq_getElem h,
    List.getElem_map, List.getElem_range]
  rfl

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {G : CallG} {m : MachineData}

/-- **The call's values of a table are its `Rows`'** in the `RowSet`. -/
theorem sfGeo (h : AppendCallPre rt S Sw Sd G m) (tb : Tbl) {hr : RowsHdr} {n : Nat}
    (hR : RowsAt m.dmem (G.sf + BitVec.ofNat 64 tb.H) hr n) :
    G.start tb = n ∧ G.hc0 tb = hr.outer ∧ G.c0 tb = hr.chunks.length ∧
      ∀ c (hc : c < hr.chunks.length), G.cp0 tb c = (hr.chunks[c]).ptr := by
  obtain ⟨⟨h1, h2, h3, -⟩, h4, -, hC⟩ := hR
  have v := h.vec tb
  have e0 : G.hc0 tb = hr.outer := by
    have a1 := BitVec.eq_of_toNat_eq (v.1.2.symm.trans h1.2)
    have a2 := BitVec.eq_of_toNat_eq (v.2.2.symm.trans h2.2)
    generalize G.hc0 tb = x at a1 a2
    obtain ⟨xc, xp⟩ := x
    dsimp only at a1 a2
    rw [a1, a2]
  have e1 : G.c0 tb = hr.chunks.length := (h.clen tb).2.symm.trans h3.2
  have hl := h.len tb
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hl
  refine ⟨hl.2.symm.trans h4.2, e0, e1, fun c hc ↦ ?_⟩
  have w := h.ptrs tb c (by rw [e1]; exact hc)
  rw [e0] at w
  exact BitVec.eq_of_toNat_eq (w.2.symm.trans (hC c hc).2.2.1.2)

/-- **A table after the append is a `Rows` of its rows' number**, its old chunks still its first. -/
theorem tab_rowsAt (h : AppendCallPre rt S Sw Sd G m) (tb : Tbl) {hr : RowsHdr} {n : Nat}
    (hR : RowsAt m.dmem (G.sf + BitVec.ofNat 64 tb.H) hr n) {hc : VecHdr} {cp : Nat → BitVec 64} {d' : DataMem}
    (t : TabOut tb G m hc cp d') :
    RowsAt d' (G.sf + BitVec.ofNat 64 tb.H) (appHdr hc cp (rowsE G tb)) (rowsE G tb) ∧
      hr.chunks <+: (appHdr hc cp (rowsE G tb)).chunks := by
  obtain ⟨e1, e2, e3, e4⟩ := sfGeo h tb hR
  have hlen := hR.2.2.1
  have hC := hR.2.2.2
  have hsE : n ≤ rowsE G tb := by
    rw [← e1]
    exact Nat.le_add_right _ _
  have h1 := t.cnt
  have h2 := t.ptrs
  have h3 := t.caps
  have h4 := t.ents
  have h5 := t.len
  have h6 := t.lens
  have h7 := t.cap
  have h8 := t.old
  have hv := t.vec
  generalize rowsE G tb = E at *
  rw [e2] at h4
  rw [e3] at h3 h4 h8
  rw [e1] at h4 h6
  have hcl : (appHdr hc cp E).chunks.length = chunksOf E := by
    show ((List.range (chunksOf E)).map _).length = _
    rw [List.length_map, List.length_range]
  have hck : ∀ c (hc' : c < (appHdr hc cp E).chunks.length), (appHdr hc cp E).chunks[c] = ⟨16384#64, cp c⟩ :=
    fun c hc' ↦ by
      simp only [appHdr, List.getElem_map, List.getElem_range]
  have hold : hr.chunks.length ≤ chunksOf E := by
    rw [hlen]
    unfold chunksOf chunkRows
    omega
  refine ⟨⟨⟨hv.1, hv.2, by rw [hcl]; exact h1, by rw [hcl]; exact h7⟩, h5, ?_, fun c hc' ↦ ?_⟩, ?_⟩
  · rw [hcl]
    unfold chunksOf chunkRows
    omega
  · rw [hck c hc']
    rw [hcl] at hc'
    refine ⟨rfl, ?_, h2 c hc', ?_, Nat.min_le_left _ _⟩
    · by_cases hc0 : c < hr.chunks.length
      · refine WalkMem.WordAt.of_shift ((hC c hc0).1 ▸ (hC c hc0).2.1) fun i hi ↦ ?_
        exact h4 c hc0 i (by omega) (.inl (by omega))
      · exact h3 c (by omega) hc'
    · by_cases hcs : n / 16384 ≤ c
      · have := h6 c hcs hc'
        exact this
      · have hc0 : c < hr.chunks.length := by
          rw [hlen]
          unfold chunkRows
          omega
        have hw := (hC c hc0).2.2.2.1
        have em : min chunkRows (n - chunkRows * c) = min chunkRows (E - chunkRows * c) := by
          unfold chunkRows
          omega
        rw [em] at hw
        refine WalkMem.WordAt.of_shift hw fun i hi ↦ ?_
        have e : ∀ a : BitVec 64, a + 16#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (16 + i) := fun a ↦ by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        rw [e, e]
        exact h4 c hc0 (16 + i) (by omega) (.inr (by omega))
  · refine List.prefix_iff_getElem.2 ⟨by rw [hcl]; exact hold, fun c hc0 ↦ ?_⟩
    rw [hck c (by rw [hcl]; omega), h8 c hc0, e4 c hc0]
    have a := (hC c hc0).1
    generalize hr.chunks[c] = x at a
    obtain ⟨xc, xp⟩ := x
    dsimp only at a ⊢
    rw [show xc = 16384#64 from BitVec.eq_of_toNat_eq a]

/-- **`RowSet::append`'s end is steps' rows appended.** `Fp tb p` is part `p`'s rows on table `tb` as fields,
made serial: a field off the bytecode count is the part's, the count the part's plus its offset. -/
theorem rowsAppended_of (h : AppendCallPre rt S Sw Sd G m) {rh : List RowsHdr}
    (hrs : RowSetAt m.dmem G.sf rh) {hr : Tbl → Nat → RowsHdr} {Fp : Tbl → Nat → List (List (Nat × Nat × Nat))}
    (hR : ∀ tb, ∀ p < G.P, RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr tb p) (Fp tb p).length)
    (hF : ∀ (tb : Tbl), ∀ p < G.P, ∀ (i : Nat) (fs : List (Nat × Nat × Nat)), (Fp tb p)[i]? = some fs → ∀ f ∈ fs,
      (f.1 + f.2.1 ≤ tb.kind.size ∧ (f.1 + f.2.1 ≤ tb.kind.brOff ∨ tb.kind.brOff + 4 ≤ f.1) ∧
        WordAt m.dmem (WalkMem.rowAddr (hr tb p) tb.kind.size i + BitVec.ofNat 64 f.1) f.2.1 f.2.2) ∨
      ∃ pc br off, f = (tb.kind.brOff, 4, (br + off) % 2 ^ 32) ∧
        WordAt m.dmem (WalkMem.rowAddr (hr tb p) tb.kind.size i + BitVec.ofNat 64 tb.kind.pcOff) 4 pc ∧
        WordAt m.dmem (WalkMem.rowAddr (hr tb p) tb.kind.size i + BitVec.ofNat 64 tb.kind.brOff) 4 br ∧
        WordAt m.dmem (G.op p + BitVec.ofNat 64 (4 * pc)) 4 off)
    {es es' : List ProverAsm.Model.Trace.Emit}
    (hE : ∀ tb : Tbl, stepRows tb.idx es es' = (List.range G.P).flatMap (Fp tb))
    {hc : Tbl → VecHdr} {cp : Tbl → Nat → BitVec 64} {d' : DataMem}
    (hA : ∀ tb : Tbl, TabOut tb G m (hc tb) (cp tb) d') :
    RowsAppended m.dmem d' G.sf rh (appHdrs hc cp fun tb ↦ rowsE G tb) es es' := by
  have hl := hrs.1
  have hS : ∀ tb : Tbl, ∃ n, RowsAt m.dmem (G.sf + BitVec.ofNat 64 tb.H) (tableHdr rh tb.idx) n := fun tb ↦ by
    obtain ⟨n, hn⟩ := hrs.2 tb.idx (by rw [hl]; exact tbl_idx_lt tb)
    rw [← tbl_H] at hn
    refine ⟨n, ?_⟩
    rw [WalkMem.tableHdr_eq hl (tbl_idx_lt tb)]
    exact hn
  choose n hn using hS
  have hst : ∀ tb, G.start tb = n tb := fun tb ↦ (sfGeo h tb (hn tb)).1
  have hcount : ∀ tb : Tbl, (stepRows tb.idx es es').length = (G.Q tb).rowsBefore G.P 0 := fun tb ↦ by
    rw [hE, flat_length]
    exact ((partRows_eq h (hR tb)).1 _ (Nat.le_refl _)).symm
  have hEn : ∀ tb : Tbl, rowsE G tb = n tb + (stepRows tb.idx es es').length := fun tb ↦ by
    rw [hcount, ← hst]
    rfl
  have hT := fun tb ↦ tab_rowsAt h tb (hn tb) (hA tb)
  have hidx : ∀ tb t : Tbl, tb.idx = t.idx → tb = t := fun tb t e ↦ by
    by_contra hne
    exact tbl_idx_inj hne e
  -- the tables' rows' numbers by index
  let N : Nat → Nat := fun j ↦ if hj : j < 6 then n (tbl_of_idx hj).choose else 0
  have hN : ∀ tb : Tbl, N tb.idx = n tb := fun tb ↦ by
    show (if hj : tb.idx < 6 then n (tbl_of_idx hj).choose else 0) = _
    rw [dite_eq_left (tbl_idx_lt tb)]
    exact congrArg n (hidx _ _ (tbl_of_idx (tbl_idx_lt tb)).choose_spec)
  have hl' : (appHdrs hc cp fun tb ↦ rowsE G tb).length = 6 := rfl
  refine ⟨N, hrs, ⟨hl', fun j hj ↦ ?_⟩, fun j hj ↦ ?_, fun q hq hoff ↦ ?_⟩
  · obtain ⟨tb, rfl⟩ := tbl_of_idx (hl' ▸ hj)
    refine ⟨rowsE G tb, ?_⟩
    rw [← WalkMem.tableHdr_eq hl' (tbl_idx_lt tb), tableHdr_app, ← tbl_H]
    exact (hT tb).1
  · obtain ⟨tb, rfl⟩ := tbl_of_idx hj
    rw [hN, tableHdr_app, ← tbl_H, ← hEn, rowBytes_tbl]
    refine ⟨hn tb, (hT tb).1, (hT tb).2, fun i fs hi f hf ↦ ?_⟩
    have hil : i < (stepRows tb.idx es es').length := (List.getElem?_eq_some_iff.1 hi).1
    rw [rowAddr_app tb (by rw [hEn]; omega)]
    rw [hE] at hi
    obtain ⟨p, hp, k, hk, rfl⟩ := flat_get _ _ _ _ hi
    have hkl := (List.getElem?_eq_some_iff.1 hk).1
    rw [← hst]
    rcases hF tb p hp k fs hk f hf with ⟨h1, h2, h3⟩ | ⟨pc, br, off, rfl, h1, h2, h3⟩
    · exact app_field h (hR tb) (hA tb) hp hkl h1 h2 h3
    · exact app_count h (hR tb) (hA tb) hp hkl h1 h2 h3
  · -- an old block's byte, off the chunks' `Vec`s and the new rows
    obtain ⟨b, hb, hin⟩ := hq
    obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.1 hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj6 : j < 6 := by
      have : (rh.zip rowBytes).length = 6 := by simp [hl, rowBytes]
      omega
    obtain ⟨tb, rfl⟩ := tbl_of_idx hj6
    have eh : ((rh.zip rowBytes)[tb.idx]).1 = tableHdr rh tb.idx := by
      rw [List.getElem_zip, WalkMem.tableHdr_eq hl (tbl_idx_lt tb)]
    have es : ((rh.zip rowBytes)[tb.idx]).2 = tb.kind.size := by rw [List.getElem_zip, rowBytes_get]
    rw [eh, es] at hbx
    obtain ⟨h1, h2⟩ := hoff tb.idx (tbl_idx_lt tb)
    rcases List.mem_append.1 hbx with hbx | hbx
    · exact absurd ⟨b, hbx, hin⟩ h1
    · obtain ⟨ch, hch, hbc⟩ := List.mem_flatMap.1 hbx
      obtain ⟨c, hcl, rfl⟩ := List.getElem_of_mem hch
      obtain ⟨-, -, e3, e4⟩ := sfGeo h tb (hn tb)
      have hcap := ((hn tb).2.2.2 c hcl).1
      have hbe : b = (((tableHdr rh tb.idx).chunks[c]).ptr, tb.kind.size * 16384) := by
        unfold VecHdr.block at hbc
        split at hbc
        · cases hbc
        · rw [List.mem_singleton.1 hbc, hcap]
      have hc0 : c < G.c0 tb := by
        rw [e3]
        exact hcl
      refine (hA tb).kept c hc0 q ?_ fun i hi1 hi2 hr' ↦ ?_
      · rw [(hA tb).old c hc0, e4 c hcl]
        rw [hbe, Nat.mul_comm] at hin
        exact hin
      · have hi1 : n tb ≤ i := by rw [← hst]; exact hi1
        have hi2' := hi2
        rw [hEn] at hi2'
        refine h2 (i - n tb) (by omega) ?_
        rw [hN, tableHdr_app, rowBytes_tbl, Nat.add_sub_cancel' hi1, rowAddr_app tb hi2]
        exact hr'

end

/-- **The blocks of the `RowSet`'s shape after the append** are the tables' (`outBlk`), in their order. -/
theorem appHdrs_blocks (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64) (G : CallG) :
    rowSetBlocks (appHdrs hc cp fun tb ↦ rowsE G tb) = Tbl.all.flatMap fun tb ↦ outBlk tb G (hc tb) (cp tb) := by
  have key : ∀ tb : Tbl, (appHdr (hc tb) (cp tb) (rowsE G tb)).blocks tb.kind.size = outBlk tb G (hc tb) (cp tb) := fun tb ↦ by
    unfold WalkMem.RowsHdr.blocks appHdr outBlk
    dsimp only
    rw [List.flatMap_map, ← List.flatMap_singleton' ((List.range _).map _), List.flatMap_map]
    refine congrArg _ (List.flatMap_congr fun c _ ↦ ?_)
    unfold VecHdr.block Tbl.cb
    simp [Nat.mul_comm]
  rw [show (fun tb : Tbl ↦ outBlk tb G (hc tb) (cp tb)) = fun tb ↦ (appHdr (hc tb) (cp tb) (rowsE G tb)).blocks tb.kind.size from
    funext fun tb ↦ (key tb).symm]
  rfl

end

#guard_axioms appHdrs_blocks
#guard_axioms rowsAppended_of

end ProverX64V3Clmul.Execute.SegRun.Top
