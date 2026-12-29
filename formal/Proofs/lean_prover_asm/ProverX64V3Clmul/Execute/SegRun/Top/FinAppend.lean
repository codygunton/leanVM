module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinRan
public import ProverX64V3Clmul.Execute.SegRun.Top.FinModel
public import ProverX64V3Clmul.Execute.SegRun.Top.OutFixed
public import ProverX64V3Clmul.Execute.SegRun.Launch.Indep
public import ProverAsm.Model.Segments.PassFixups
public import ProverX64V3Clmul.Pool.FinishCall.LeftBytes
public import ProverX64V3Clmul.Pool.FinishCall.FinHole
import ProverAsm.Heavy

/-!
# `finish` appends the dispatch's rows (x86-64)

`FinEndAt`: what `finish_to_drops_hole` says at the end of the outputs' drops, with what `finish` starts from. `AtFin.appended`: from the outputs at
`finish`'s start, which hold their walks' rows (`RanAt`), to that end: the dispatch has rows (`SegsCountRows`), and they are appended to the run's `RowSet`
(`RowsAppended`, from the memory at `RowSet::append`'s call).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState Plan PassRow)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow esCnt esBc)
open ProverX64V3Clmul.Execute.SegRun (mergedSeg mergeMems OutRows passRows slot)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt RowsAppended CountsOk tableHdr tableOf rowBytes rowSetBlocks rowsAt_unique row_block)
open ProverX64V3Clmul.Pool.FinishCall (FinG outA)
open ProverX64V3Clmul.Pool.FinishCall.FinG (chunk_passes)
open ProverX64V3Clmul.Trace.Append (Tbl)
open ProverX64V3Clmul.Trace.Append.Body (TabFin rowsE outBlk)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The end of the outputs' drops**, for `finish`'s values `F`, each output `j` owning the blocks `obl j`: the premises of the way there, the passes'
posts, `RowSet::append`'s call `m` and what is left at the end, memory `d'` with the runtime at `σE`, all of them for the runtime that also owns the hole's
unmapped bytes (`finish_to_drops_hole`). -/
structure FinEndAt [Host] (c : Ctx) (F : FinG) (sb : BitVec 64 → Prop) (obl : Nat → List Region) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat)
    (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64) (σ' : RtState) (pp : BitVec 64) (m : MachineData)
    (d1 dS : DataMem) (hh : VecHdr) (σE : RtState) (l : Nat → BitVec 64 × Nat) (d' : DataMem) : Prop where
  pre : F.FinPre c.rt
  fixP : F.FixPre sb
  cntP : F.CntPre c.ra
  ent : F.FinEntry
  heap : F.OutsHeap obl
  pcs : F.SrcPcs
  fix : (F.holed F.d).FixOut (holeRt c.rt F.d) σ1 l1 m1
  cnt : (F.holed F.d).CntOut (holeRt c.rt F.d) σ1 l1 m1 σ2 l2 m2 b
  lines : (F.holed F.d).SameLines l2
  here : (F.holed F.d).Here (holeRt c.rt F.d) σ2 l2 m2 d1 dS σ' hh pp m
  stepsAl : ((F.holed F.d).C σ2 m2).StepsAl hh
  left : (F.holed F.d).LeftOff (holeRt c.rt F.d) l2 m2 σ' pp m ((F.holed F.d).dropped obl pp b (F.holed F.d).L) (F.holed F.d).cntW
    (withHole σE F.d) l d'
  rt : RtAt c.rt σE d'
  hole : ∀ p, InHole p → (F.d.get? p).isNone → (d'.get? p).isNone

end

public section

theorem mergeAll_bc {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ (gs : List SegOut) {c : Nat} {m w : WalkState GPow}, mergeAll (segMachine plan) p bs segs c m gs = some w →
      w.2.1.bytecodeCount = m.2.1.bytecodeCount
  | [], _, _, _, h => by cases h; rfl
  | g :: gs, c, m, w, h => by
    unfold mergeAll at h
    obtain ⟨m', hm', h⟩ := Option.bind_eq_some_iff.1 h
    have hm1 : segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m' := hm'
    obtain ⟨_, -, -, -, -, -, -, e⟩ := segMerge_some hm1
    rw [mergeAll_bc gs h, e]
    rfl

/-- An instruction's table by the plan's op or the program's. -/
theorem opTable_ins {op : ProverAsm.Model.Execute.Op} {ins : LeanVM.Semantics.LeanIsaInstruction} (h : WalkMem.OpIns op ins) :
    opTable op = tableOf ins := by
  cases op <;> cases ins <;> first | rfl | exact absurd h id

section
variable [Host] {c : Ctx} {F : FinG} {sb : BitVec 64 → Prop} {obl : Nat → List Region} {σ1 σ2 σ' σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d' : DataMem} {b pp : BitVec 64} {m : MachineData} {hh : VecHdr}

/-- **The state after `finish` against its start.** -/
theorem FinEndAt.finLeft (E : FinEndAt c F sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l d') : F.FinLeft σE d' :=
  FinG.FinLeft.unhole (FinG.LeftOff.finLeft E.here E.fix E.cnt E.heap.hole E.ent.hole E.left E.lines)

end

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {d : DataMem} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {nn : Nat → Nat} {hd : Nat → List Region}
  {σ1 σ2 σ' σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat} {m1 m2 d1 dS d' : DataMem} {b pp : BitVec 64} {m : MachineData} {hh : VecHdr}
  {s' w : WalkState GPow} {gs : List SegOut}

section
variable (K : FinCut c P σ l0 d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd)
  (E : FinEndAt c (finG c P σ l0 d obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l d')
include K E

omit K in
/-- The run's `RowSet`'s words at `RowSet::append`'s call. -/
theorem FinEndAt.rows_byte {q : BitVec 64} (hq : InRange (c.ra + 48#64) 192 q) : m.dmem.get? q = d.get? q :=
  E.here.firm0 (E.here.pre.rows_firm hq)

/-- The run's `RowSet`'s blocks at the call. -/
theorem FinEndAt.run_byte {q : BitVec 64} (hq : InRegions (rowSetBlocks rh) q) : m.dmem.get? q = d.get? q := by
  obtain ⟨b, hb, hq⟩ := hq
  have hbl := K.lay.blMem b (List.mem_append_left _ hb)
  exact E.here.firm0 ⟨FinG.Firm.hole (K.firm_blk (List.mem_append_left _ hbl) (fun hs ↦ (List.nodup_append.1 K.lay.blNodup).2.2 _ hb _ hs rfl) hq),
    K.not_pass (K.lay.live_bl hbl) (K.kind_run (List.mem_append_left _ hb)) hq⟩

/-- **The run's `RowSet` at the call.** -/
theorem FinEndAt.runSet : RowSetAt m.dmem (c.ra + 48#64) rh := by
  have hrs := K.parts.rows
  refine hrs.agree (fun i hi ↦ E.rows_byte (inRange_ofLt hi)) fun j hj i hi k hk' ↦ ?_
  obtain ⟨_, hn⟩ := hrs.2 j hj
  have hjz : j < (rh.zip rowBytes).length := by
    rw [List.length_zip, hrs.1]
    have := hrs.1 ▸ hj
    simpa [rowBytes] using this
  obtain ⟨bb, hbb, hin⟩ := WalkMem.VecHdr.inBlock (Nat.lt_of_lt_of_le hi hn.1.2.2.2) hk'
  refine E.run_byte K ⟨bb, List.mem_flatMap.2 ⟨_, List.getElem_mem hjz, ?_⟩, hin⟩
  rw [List.getElem_zip]
  exact List.mem_append_left _ hbb

/-- **An output's tables' headers at the call.** -/
theorem FinEndAt.outRows {k : Nat} (hk' : k < wordOf d (c.R + 16#64) 8) (t : Tbl) :
    RowsAt m.dmem (outA (ptrAt d (c.R + 24#64)) k + 48#64 + BitVec.ofNat 64 t.H) (X k t) (N k t) := by
  have hT := (K.lay.out k hk').tabs t
  refine hT.agree (fun i hi ↦ ?_) fun i hi j hj ↦ ?_
  · have hH := t.H_le
    have h1 : InRange (ptrAt d (c.R + 24#64)) (584 * wordOf d (c.R + 16#64) 8)
        (outA (ptrAt d (c.R + 24#64)) k + BitVec.ofNat 64 (48 + t.H) + BitVec.ofNat 64 i) :=
      E.here.pre.out_in hk' (show 48 + t.H + i < 584 by omega)
    rw [ad_add] at h1
    exact E.here.firm0 (E.here.pre.out h1)
  · obtain ⟨bb, hbb, hin⟩ := WalkMem.VecHdr.inBlock (Nat.lt_of_lt_of_le hi hT.1.2.2.2) hj
    have hb := (K.lay.out k hk').outer t bb hbb
    have ho := K.lay.obl_own hk' ((K.lay.kinds hk').1 bb (.inr (.inr (.inr hb))))
    exact E.here.firm0 ⟨FinG.Firm.hole (K.firm_blk (List.mem_append_right _ ho) (K.own_steps ho) hin),
      K.not_pass (K.lay.live_own ho) (K.kind_out hk' (.inr hb)) hin⟩

/-- **A byte of an output's rows at the call** is as the output's own fixups leave it. -/
theorem FinEndAt.row_byte {k : Nat} (hk' : k < wordOf d (c.R + 16#64) 8) {t : Tbl} {q : BitVec 64}
    (hq : InRegions ((X k t).chunks.flatMap (·.block t.kind.size)) q) : m.dmem.get? q = (segFix fx k d).get? q := by
  obtain ⟨bb, hbb, hin⟩ := hq
  have hT := (K.lay.out k hk').tabs t
  have V := K.lay.vals
  rw [chunks_map hT t] at hbb
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hbb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hnc : i < (finG c P σ l0 d obl fx z).A.nc t k := Nat.lt_of_lt_of_eq hi (V.nc t k hk').symm
  have hin' : InRange ((finG c P σ l0 d obl fx z).A.src t k i) t.cb q := by
    have e : (finG c P σ l0 d obl fx z).A.src t k i = (X k t).chunks[i].ptr := V.src t k hk' i hi
    rw [e]
    exact hin
  obtain ⟨h1, h2⟩ := chunk_passes E.heap.hole E.ent.hole E.here.pre (FinG.FixPre.hole E.fixP) (FinG.CntPre.hole E.cntP) E.fix E.cnt hk' hnc hin'
  exact (E.here.firm2 h1).trans h2

variable (R : RanAt c yp p n (c.es0 ++ es') bl own σ tb d (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl fx s' gs w)
include R

omit E in
/-- **The counts that `finish` starts from**: the run's, and each output's. -/
theorem FinCut.cnt_words {i : Nat} (hi : i < pcs) :
    wordOf d ((finG c P σ l0 d obl fx z).tot + BitVec.ofNat 64 (4 * i)) 4 = w.2.1.bytecodeCount i ∧
      ∀ k < gs.length, wordOf d ((finG c P σ l0 d obl fx z).A.op k + BitVec.ofNat 64 (4 * i)) 4 = (gs.map (·.1.bytecodeCount i)).getD k 0 := by
  constructor
  · obtain ⟨_, _, _, hc1, pc1, _, _, -, hrun, -⟩ := R.objs
    have h1 := hrun.counts.2.1
    rw [show c.ra + 24#64 + 8#64 = c.ra + 32#64 by rw [BitVec.add_assoc]; rfl] at h1
    have h2 := hrun.counts.2.2.1
    rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at h2
    have e : (finG c P σ l0 d obl fx z).tot = hc1.ptr := ptrAt_eq h1
    rw [e]
    exact (hrun.count i (by rw [← h2.2, K.psize]; exact hi)).2
  · intro k hk'
    obtain ⟨⟨x, hx⟩, -⟩ := R.fixed k _ (List.getElem?_eq_getElem hk')
    have hkL : k < wordOf d (c.R + 16#64) 8 := R.len' ▸ hk'
    obtain ⟨e1, e2⟩ := WalkMem.vecHdrAt_unique hx.run.counts (K.lay.out k hkL).counts
    have e : (finG c P σ l0 d obl fx z).A.op k = (hc k).ptr := K.lay.vals.op k hkL
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk', ← e1]
    exact (hx.run.count i (by rw [e2]; exact hi)).2

omit E in
/-- The run's counts are as many as the program's instructions. -/
theorem FinCut.pcs_size : pcs = c.plan.prog.size := by
  obtain ⟨_, _, hO, -⟩ := R.held
  rw [← K.psize]
  exact hO.len.2

end

/-- **`finish` appends the dispatch's rows.** -/
theorem AtFin.appended (h : AtFin c s t yp p n es' bl own σ tb st)
    (K : FinCut c P σ l0 st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd)
    (E : FinEndAt c (finG c P σ l0 st.data.dmem obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l d')
    (R : RanAt c yp p n (c.es0 ++ es') bl own σ tb st.data.dmem (ptrAt st.data.dmem (c.R + 24#64)) (wordOf st.data.dmem (c.R + 16#64) 8) obl fx s' gs w)
    {hcA : Tbl → VecHdr} {cp : Tbl → Nat → BitVec 64}
    (f : ∀ t, TabFin t 6 (((finG c P σ l0 st.data.dmem obl fx z).holed st.data.dmem).callG m2 l2 σ' pp) m (withHole σE st.data.dmem) d' (hcA t) (cp t)) :
    ∃ rows : List CountRow,
      SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s' (fun _ ↦ 0) rows ∧
      RowsAppended m.dmem d' (c.ra + 48#64) rh
        (appHdrs hcA cp fun t ↦ rowsE (((finG c P σ l0 st.data.dmem obl fx z).holed st.data.dmem).callG m2 l2 σ' pp) t) (c.es0 ++ es')
        (rows.map (·.emit)) := by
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
  have hv : CountsOk vv.1 vv.2.1 := by
    have := hGo.counts
    rw [hyp] at this
    exact this
  clear hGo hsh hPass h
  generalize st.data.dmem = d at *
  have hyp : yp = dispatchStart c.plan vv p n := hyp
  subst hyp
  have hrun := R.run
  have hm := R.merged
  have hlen := R.len
  have hL := R.len'
  have hL0 := R.pos
  have hbl : (Pass.bs n c.threads).length - 1 = segmentCount n c.threads := by
    unfold Pass.bs
    rw [bounds_length]
    omega
  rw [hbl] at hm
  -- the outputs' rows
  have hex : ∀ k, ∃ (rs : List PassRow) (rk : List RowsHdr), k < gs.length →
      SegRows c.plan c.prog (p.stop ((Pass.bs n c.threads).getD (k + 1) 0))
        (segInit (dispatchStart c.plan vv p n) p (Pass.bs n c.threads) k) rs ∧
      OutRows d (slot (ptrAt d (c.R + 24#64)) k + 48#64) rk rs ∧ Disjoint (rowSetBlocks rk) := fun k ↦ by
    by_cases hk' : k < gs.length
    · obtain ⟨bs, hD, hr⟩ := R.rows k (hL ▸ hk')
      obtain ⟨rs, rk, h1, h2, h3, -⟩ := hr c.prog hM
      exact ⟨rs, rk, fun _ ↦ ⟨h1, h2, fun b hb ↦ hD.1 b (h3.subset hb), hD.2.sublist h3⟩⟩
    · exact ⟨[], [], fun h ↦ absurd h hk'⟩
  choose Rk rk hRk using hex
  obtain ⟨rows, hrowsS, hE, hlt⟩ := dispatch_rows (prog := c.prog) (R := Rk) hsz h32 hq hv hcnt hbc hL0 hrun hm
    fun j hj ↦ (hRk j (by omega)).1
  refine ⟨rows, hrowsS, ?_⟩
  -- the layout's headers are the rows'
  have hhdr : ∀ k (_ : k < gs.length) (t : Tbl), tableHdr (rk k) t.idx = X k t ∧ (passRows t.idx (Rk k)).length = N k t := fun k hk' t ↦ by
    have h1 := ((hRk k hk').2.1.2 t.idx (tbl_idx_lt t)).1
    rw [← tbl_H] at h1
    exact rowsAt_unique h1 ((K.lay.out k (hL ▸ hk')).tabs t)
  have hS := (E.here.callSite E.pcs).toAppendCallPre
  rw [hL] at hE
  refine rows_call hS (E.runSet K) (D := finD c.plan p (Pass.bs n c.threads) (segmentCount n c.threads) s' gs)
    (off := finOff s' gs) (hr := fun t k ↦ X k t) (R := Rk) (fun t k hk' ↦ ?_)
    (fun t k hk' i fs hfs f hf ↦ ?_) (fun k hk' r hr' ↦ ?_) (fun t ↦ hE t.idx) fun t ↦ (f t).out
  · -- the headers
    have hk0 : k < gs.length := hL ▸ hk'
    rw [(hhdr k hk0 t).2]
    exact E.outRows K hk' t
  · -- a row's field, its fixups done
    have hk0 : k < gs.length := hL ▸ hk'
    obtain ⟨hSeg, hO, hDk⟩ := hRk k hk0
    have hg : gs[k]? = some gs[k] := List.getElem?_eq_getElem hk0
    obtain ⟨-, -, fp, ctrl, tt, cpp, nch, addr, hSF⟩ := R.fixed k _ hg
    have eO : outSeg c p n s' gs k gs[k] = mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads) (segmentCount n c.threads) 0 s' gs).getD k s'.1)
        gs[k] (Nat.beq (k + 1) (segmentCount n c.threads)) := by
      unfold outSeg
      rw [hbl, hlen]
    rw [eO] at hSF
    obtain ⟨si, si', hwi, -, -, -, -, -, -, hat2⟩ := runSegs_getAt hrun k _ hg
    have hil : i < (passRows t.idx (Rk k)).length := by
      rw [← fixedRows_length t.idx _ (fun _ ↦ 0)]
      exact (List.getElem?_eq_some_iff.1 hfs).1
    have hSi : SegRows c.plan c.prog (p.stop ((Pass.bs n c.threads).getD (k + 1) 0)) (segInit si p (Pass.bs n c.threads) k) (Rk k) :=
      runSegs_rows (ProverAsm.Model.Execute.arms GPow) hq hsz hrun (by omega) hat2 hSeg
    rw [Nat.zero_add] at hwi
    have hfx := congrArg Prod.fst (segWalk_fixups (tab := tableOf) hpos (fun i hi ↦ opTable_ins (hM i hi)) hwi hSi
      (trail_init si p (Pass.bs n c.threads) k))
    have hw := outRows_fixed hM (segRows_cells hpos hSeg) hSF hfx (rh := rk k) hO hDk
      (D := finD c.plan p (Pass.bs n c.threads) (segmentCount n c.threads) s' gs k)
      (fun cc ↦ ?_) (fun r hr' ↦ (hlt k hk0 r hr').1) (tbl_idx_lt t) hfs hf
    · rw [(hhdr k hk0 t).1, rowBytes_tbl] at hw
      have hfl : f.1 + f.2.1 ≤ t.kind.size := by
        rw [fixedRows_eq, List.getElem?_map] at hfs
        obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.1 hfs
        have ht := of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? hr')).2
        rcases (rowFields_br (e := r.emit) ht (by rw [List.length_map, List.length_range]; rfl) _).2 f hf with
          rfl | ⟨h1, -⟩
        · show t.kind.brOff + 4 ≤ t.kind.size
          cases t <;> decide
        · exact h1
      exact hw.of_agree fun b hb ↦ E.row_byte K hk'
        (row_block ((K.lay.out k hk').tabs t) ((hhdr k hk0 t).2 ▸ hil) (WalkMem.field_in hfl hb))
    · -- the deltas are the merged overlay's
      have hoi : gs[k].2.1.ownIn cc = ownIn (ProverAsm.Model.Segments.segOwn p (Pass.bs n c.threads) k) cc := by
        have h0 : gs[k].2.1.own = ProverAsm.Model.Segments.segOwn p (Pass.bs n c.threads) k :=
          (segWalk_frame hwi).1.trans (segInit_own si p _ k)
        unfold Segment.ownIn ownIn
        rw [h0]
      unfold finD
      rw [hg]
      dsimp only
      unfold Leave.outFix
      rw [hoi]
  · -- the offsets
    have hk0 : k < gs.length := hL ▸ hk'
    have hbd := (hlt k hk0 r hr').2
    refine ⟨hbd, ?_⟩
    have hpc : r.emit.pc.toNat < pcs := by
      rw [K.pcs_size R]
      exact segRows_pc hpos (hRk k hk0).1 r hr'
    obtain ⟨w0, wk⟩ := K.cnt_words R hpc
    have hw : WordAt m.dmem ((finG c P σ l0 d obl fx z).A.op k + BitVec.ofNat 64 (4 * r.emit.pc.toNat)) 4
        ((wordOf d ((finG c P σ l0 d obl fx z).tot + BitVec.ofNat 64 (4 * r.emit.pc.toNat)) 4 +
          ((List.range k).map fun j ↦ wordOf d ((finG c P σ l0 d obl fx z).A.op j + BitVec.ofNat 64 (4 * r.emit.pc.toNat)) 4).sum) % 2 ^ 32) :=
      E.here.off_at E.heap.hole E.ent.hole (FinG.FixPre.hole E.fixP) (FinG.CntPre.hole E.cntP) E.fix E.cnt hk'
        (Nat.lt_of_lt_of_eq hpc K.psize.symm)
    have e : (List.range k).map (fun j ↦ wordOf d ((finG c P σ l0 d obl fx z).A.op j + BitVec.ofNat 64 (4 * r.emit.pc.toNat)) 4) =
        (List.range k).map fun j ↦ (gs.map (·.1.bytecodeCount r.emit.pc.toNat)).getD j 0 :=
      List.map_congr_left fun j hj ↦ wk j (Nat.lt_trans (List.mem_range.1 hj) hk0)
    rw [w0, e, congrFun (mergeAll_bc gs hm) _] at hw
    have hw : WordAt m.dmem ((finG c P σ l0 d obl fx z).A.op k + BitVec.ofNat 64 (4 * r.emit.pc.toNat)) 4
        (finOff s' gs k r.emit.pc.toNat % 2 ^ 32) := hw
    rw [Nat.mod_eq_of_lt (by omega)] at hw
    exact hw

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinEndAt.finLeft
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinEndAt.row_byte
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.appended
