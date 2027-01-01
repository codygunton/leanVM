module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.FinAppend
public import ProverX64V3Clmul.Pool.FinishCall.FixPre
public import ProverX64V3Clmul.Trace.Common
import ProverAsm.Runtime.FixupsUnique
import ProverAsm.Heavy

/-!
# The counts that one output's fixups change are apart (x86-64)

`AtFin.fix_apart`: at `finish`'s start (3625) no count is named by two fixups of one output, and no count plus its delta reaches `2 ^ 32`. So the first pass adds
each delta once, and no word wraps around. Both come from the rows: a segment's fixups are its rows' reads of other segments' cells, one for each place of a row
(`segWalk_fixups`), and a row's count made serial is below the run's counts (`dispatch_rows`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan PassRow WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (readCountsN rowCounts rowCounts_length)
open ProverX64V3Clmul.Execute.SegRun (mergedSeg mergeMems OutRows passRows slot)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetHolds FixPlace InsMatch rowSetBlocks rowBytes tableOf fixup_row fixup_off fixPlace_of)
open ProverX64V3Clmul.Pool.FinishCall (FinG)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- **The fixups of a segment's rows are of counts that are apart**, and no count plus its delta reaches `2 ^ 32`. `hb`: the counts made serial do not. -/
theorem fixups_apart {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} (hM : InsMatch plan prog) {rs : List PassRow}
    (hcells : ∀ r ∈ rs, ∃ (i : Nat) (hi : i < plan.prog.size), r.emit.ins = ProverAsm.Model.Trace.insAt prog i ∧ r.emit.cells.length ≤ opCounts plan.prog[i])
    {d : DataMem} {rw : BitVec 64} {rh : List RowsHdr} (H : RowSetHolds d rw rh fun j ↦ passRows j rs) (hd : Disjoint (rowSetBlocks rh)) (own : Nat → Bool)
    {D : Nat → Nat} (hb : ∀ r ∈ rs, ∀ v ∈ (fixRow D (fun _ ↦ 0) r).reads, v < 2 ^ 32) {l : List (BitVec 64 × Nat)}
    (hl : l = ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1.map
      fun f ↦ (FixPlace.addr rh ⟨f.table, f.row, countOff f.table f.field⟩, D f.cell % 2 ^ 32)) :
    (l.Pairwise fun f g ↦ Apart f.1 4 g.1 4) ∧ ∀ f ∈ l, wordOf d f.1 4 + f.2 < 2 ^ 32 := by
  subst hl
  have key := fixup_row hM hcells (own := own)
  have off := fixup_off hM hcells (own := own)
  generalize ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1 = X at key off ⊢
  have inRow : ∀ f ∈ X, f.table < 6 ∧ f.row < (passRows f.table rs).length ∧ countOff f.table f.field + 4 ≤ rowBytes.getD f.table 0 := fun f hf ↦ by
    obtain ⟨r, -, ht, h1, -, -, h2⟩ := key f hf
    refine ⟨ht ▸ WalkMem.tableOf_lt _, ?_, ht ▸ WalkMem.countOff_le h2⟩
    unfold passRows
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.1 h1).1
  constructor
  · rw [List.pairwise_map]
    refine off.imp_of_mem fun {f f'} hf hf' ho ↦ ?_
    obtain ⟨a1, a2, a3⟩ := inRow f hf
    obtain ⟨b1, b2, b3⟩ := inRow f' hf'
    exact Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      WalkMem.field_off H hd a1 a2 a3 (x := ⟨f'.table, f'.row, countOff f'.table f'.field⟩) b1 b2 b3 ho hin (inRange_ofLt hi)
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, hr, ht, h1, h2, -, h4⟩ := key f hf
    -- the count is a field of the row
    have hw := (H.2 f.table (inRow f hf).1).2 f.row _ (by unfold passRows; rw [List.getElem?_map, h1]; rfl) _
      (WalkMem.rowFields_count (br := r.bc r.emit.pc.toNat) (rowCounts_length r.emit r.mc) h4)
    rw [ht] at hw
    have hkl : f.field < (readCountsN r.emit.cells r.mc).length := by
      rw [WalkMem.reads_length]
      exact (List.getElem?_eq_some_iff.1 h2).1
    have ev : (rowCounts r.emit r.mc).getD f.field 0 = (readCountsN r.emit.cells r.mc)[f.field] := by
      unfold rowCounts
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h4]
      show (readCountsN r.emit.cells r.mc).getD f.field 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
      rfl
    -- made serial it is a read of the row
    have hm : (readCountsN r.emit.cells r.mc)[f.field] + D f.cell ∈ (fixRow D (fun _ ↦ 0) r).reads := by
      refine List.mem_of_getElem? (i := f.field) ?_
      show (List.zipWith (· + ·) (readCountsN r.emit.cells r.mc) (r.emit.cells.map D))[f.field]? = _
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem hkl, List.getElem?_map, h2]
      rfl
    have hlt := hb r hr _ hm
    have e : wordOf d (FixPlace.addr rh ⟨f.table, f.row, countOff f.table f.field⟩) 4 = _ := hw.2
    dsimp only
    rw [e, ev]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mod_le _ _) _) hlt

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **At `finish`'s start the counts of one output's fixups are apart, and no count plus its delta reaches `2 ^ 32`.** `F`: `finish`'s values, of the cut's memory and frame. -/
theorem AtFin.fix_apart (h : AtFin c s t yp p n es' bl own σ tb st) {F : FinG} {sb : BitVec 64 → Prop} (hd : F.d = st.data.dmem) (hR : F.R = c.R)
    (hs : F.FinStack) (hx : F.FixPre sb) :
    ∀ k < F.L, ((F.fx k).Pairwise fun f g ↦ Apart f.1 4 g.1 4) ∧ ∀ f ∈ F.fx k, wordOf F.d f.1 4 + f.2 < 2 ^ 32 := by
  intro k hk
  obtain ⟨vv, hPass, hyp⟩ := h.pass
  obtain ⟨hGo, -⟩ := h.passE
  have hM := h.ins
  have hpos := h.nonempty
  obtain ⟨ph, hsh, -⟩ := h.env.1.shared
  have hszK := c.K.shared_size _ _ _ _ _ hsh
  have hsz : c.plan.prog.size ≤ ProverAsm.Model.Execute.maxIndex := by
    unfold ProverAsm.Model.Hints.maxIndex at hszK
    unfold ProverAsm.Model.Execute.maxIndex
    omega
  have h32 : c.plan.prog.size ≤ 2 ^ 32 := by
    unfold ProverAsm.Model.Execute.maxIndex at hsz
    omega
  have hq := hPass.prep
  have hcnt := hGo.cnts.1
  have hbc := hGo.cnts.2
  have hv : WalkMem.CountsOk vv.1 vv.2.1 := by
    have := hGo.counts
    rw [hyp] at this
    exact this
  obtain ⟨s', gs, w, ob, obl, hrun, hlen, hL0, hm, -, hout, -, hobl, h24, -, h16, -⟩ := h.model
  have hyp : yp = dispatchStart c.plan vv p n := hyp
  subst hyp
  have wL := hs.wL
  have wBase := hs.wBase
  have hS0 := hx.segs k hk
  rw [hd, hR] at wL wBase
  rw [hd] at hS0 ⊢
  clear hGo hsh hPass h
  generalize st.data.dmem = d at *
  have eL : F.L = gs.length := wL.2.symm.trans h16.2
  have eb : F.base = ob := BitVec.eq_of_toNat_eq (wBase.2.symm.trans h24.2)
  have hk0 : k < gs.length := eL ▸ hk
  have hbl : (Pass.bs n c.threads).length - 1 = segmentCount n c.threads := by
    unfold Pass.bs
    rw [bounds_length]
    omega
  rw [hbl] at hm
  -- the outputs' rows
  have hex : ∀ k, ∃ (rs : List PassRow) (rk : List RowsHdr), k < gs.length →
      SegRows c.plan c.prog (p.stop ((Pass.bs n c.threads).getD (k + 1) 0)) (segInit (dispatchStart c.plan vv p n) p (Pass.bs n c.threads) k) rs ∧
      OutRows d (slot ob k + 48#64) rk rs ∧ Disjoint (rowSetBlocks rk) := fun k ↦ by
    by_cases hk' : k < gs.length
    · obtain ⟨rs, rk, h1, h2, h3, -⟩ := hobl.rows k hk' c.prog hM
      refine ⟨rs, rk, fun _ ↦ ⟨h1, h2, fun b hb ↦ hobl.apart.1 b (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk', h3.subset hb⟩), ?_⟩⟩
      exact ((List.pairwise_flatMap.1 hobl.apart.2).1 k (List.mem_range.2 hk')).sublist h3
    · exact ⟨[], [], fun h ↦ absurd h hk'⟩
  choose Rk rk hRk using hex
  obtain ⟨-, -, -, hlt⟩ := dispatch_rows (prog := c.prog) (R := Rk) hsz h32 hq hv hcnt hbc hL0 hrun hm fun j hj ↦ (hRk j (by omega)).1
  obtain ⟨hSeg, hO, hDk⟩ := hRk k hk0
  have hg : gs[k]? = some gs[k] := List.getElem?_eq_getElem hk0
  -- the output's fixups are its segment's
  obtain ⟨-, -, fx', fp, ctrl, tt, cpp, nch, addr, hSF⟩ := hout k _ hg
  obtain ⟨_, _, _, _, _, _, _, hS0, -⟩ := hS0
  rw [eb] at hS0
  have efx : F.fx k = fx' := hS0.list_unique hSF
  rw [hbl, hlen] at hSF
  rw [efx]
  obtain ⟨si, si', hwi, -, -, -, -, -, -, hat2⟩ := runSegs_getAt hrun k _ hg
  have hSi : SegRows c.plan c.prog (p.stop ((Pass.bs n c.threads).getD (k + 1) 0)) (segInit si p (Pass.bs n c.threads) k) (Rk k) :=
    runSegs_rows (ready_of_prep hq) hsz hrun (by omega) hat2 hSeg
  rw [Nat.zero_add] at hwi
  have hfx := congrArg Prod.fst (segWalk_fixups (tab := tableOf) hpos (fun i hi ↦ opTable_ins (hM i hi)) hwi hSi
    (trail_init si p (Pass.bs n c.threads) k))
  refine fixups_apart hM (segRows_cells hpos hSeg) hO hDk _ (D := finD c.plan p (Pass.bs n c.threads) (segmentCount n c.threads) s' gs k)
    (fun r hr' ↦ (hlt k hk0 r hr').1) (fixups_places hSF hfx (fun j hj ↦ ⟨_, (hO.2 j hj).1⟩) fun cc ↦ ?_)
  -- the deltas are the merged overlay's
  have hoi : gs[k].2.1.ownIn cc = ownIn (ProverAsm.Model.Segments.segOwn p (Pass.bs n c.threads) k) cc := by
    have h0 : gs[k].2.1.own = ProverAsm.Model.Segments.segOwn p (Pass.bs n c.threads) k := (segWalk_frame hwi).1.trans (segInit_own si p _ k)
    unfold Segment.ownIn ownIn
    rw [h0]
  unfold finD
  rw [hg]
  dsimp only
  unfold Leave.outFix
  rw [hoi]

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.fix_apart
