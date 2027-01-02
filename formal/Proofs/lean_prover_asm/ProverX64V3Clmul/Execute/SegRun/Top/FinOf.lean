module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinIn
public import ProverX64V3Clmul.Execute.SegRun.Top.SrcPcs
public import ProverX64V3Clmul.Pool.FinishCall.TraceForm
import ProverAsm.Heavy

/-!
# `finish`'s premises from `AtFin` and the pool (x86-64)

`AtFin.finIn`: the cut `AtFin` of `segments::run`, the call's read-only objects at its entry (`EntryHeld`), the pool there (`AtSite`) and the stacks'
sizes give all that `finish_to_drops` asks of `finish`'s values, and the form of the run's rows that the build reads (`RowSetForm`).

- `Parts.perm`: the passes' facts do not depend on the order of an output's blocks, so the order may be that of the outputs' drops;
- `AtFin.finCut`: `FinCut` from `AtFin`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.ExecOnce (AppendRoAt)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks tableHdr memBytes)
open ProverX64V3Clmul.Pool.FinishCall (FinG outA)
open ProverX64V3Clmul.Trace.Append (Tbl centry)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {m : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **The order of an output's blocks is free.** -/
theorem Parts.perm {d : DataMem} {ob : BitVec 64} {obl obl' : Nat → List Region} {L : Nat} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    {tot : BitVec 64} {P : Nat} {rh : List RowsHdr} (h : Parts c d bl own ob obl L fx sb tot P rh) (hp : ∀ i < L, (obl' i).Perm (obl i)) :
    Parts c d bl own ob obl' L fx sb tot P rh where
  outs := h.outs
  segIn q hq := (h.segIn q hq).imp_right fun ⟨i, hi, b, hb, hin⟩ ↦ ⟨i, hi, b, (hp i hi).mem_iff.2 hb, hin⟩
  arr := h.arr
  sub i hi _ hb := h.sub i hi ((hp i hi).mem_iff.1 hb)
  ne i hi j hj hne a ha hb := h.ne i hi j hj hne a ((hp i hi).mem_iff.1 ha) ((hp j hj).mem_iff.1 hb)
  fix k hk q hq := (h.fix k hk q hq).imp fun _ hb ↦ ⟨(hp k hk).mem_iff.2 hb.1, hb.2⟩
  cnt j hj h0 := (h.cnt j hj h0).imp fun _ ⟨m, h1, h2, h3⟩ ↦ ⟨m, h1, (hp j hj).mem_iff.2 h2, h3⟩
  totW := h.totW
  tot := h.tot
  rows := h.rows
  wBase := h.wBase
  wL := h.wL

omit [Host] in
/-- Blocks that are apart, none empty, are distinct. -/
theorem nodup_of_disjoint {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hp : ∀ b ∈ l, 0 < b.2) : l.Nodup :=
  h.imp_of_mem fun ha _ h1 ↦ ne_of_apart h1 (hp _ ha)

/-- **`RowSet::append`'s read-only objects at the cut**: as they were at the entry (`Sofar.image`). -/
theorem AtFin.appendRo (h : AtFin c s t yp p m es' bl own σ tb st)
    (h0 : EntryHeld c) : AppendRoAt st.data.dmem := by
  have same : ∀ {a : BitVec 64} {k v : Nat}, (∀ i < k, RoByte c (a + BitVec.ofNat 64 i)) → WordAt c.m0.dmem a k v →
      WordAt st.data.dmem a k v := fun hq hw ↦ hw.of_agree fun i hi ↦ (h.base.sofar.image _ (hq i hi)).2.2
  obtain ⟨h1, h2, h3⟩ := h0.ro.2.2.2.2.2.1
  refine ⟨fun v hv ↦ ⟨same (fun i hi ↦ roByte_of (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨v, hv, rfl⟩)))) (inRange_ofLt hi)) (h1 v hv).1, (h1 v hv).2⟩, h2, same (fun i hi ↦ roByte_of tls_ro ?_) h3⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← ad_add]
  exact inRange_ofLt (by omega)

/-- **The layout of each output**, its blocks in the order of its drop. -/
theorem PartsHeap.outLay {d : DataMem} {ob : BitVec 64} {obl : Nat → List Region} {L : Nat} {tot : BitVec 64} {P : Nat} {rh : List RowsHdr}
    (h : PartsHeap c d bl ob obl L tot P rh) :
    ∃ (obl' : Nat → List Region) (hc hl : Nat → VecHdr) (X : Nat → Tbl → RowsHdr) (N : Nat → Tbl → Nat) (n : Nat → Nat) (hd : Nat → List Region),
      ∀ i < L, (obl' i).Perm (obl i) ∧ OutLay d (outA ob i) (obl' i) (hc i) (hl i) (X i) (N i) P (n i) (hd i) := by
  have key : ∀ i, ∃ (b : List Region) (hc hl : VecHdr) (X : Tbl → RowsHdr) (N : Tbl → Nat) (n : Nat) (hd : List Region),
      i < L → b.Perm (obl i) ∧ OutLay d (outA ob i) b hc hl X N P n hd := fun i ↦ by
    by_cases hi : i < L
    · obtain ⟨_, _, _, ks, H⟩ := h.heap i hi
      obtain ⟨b, hc, hl, X, N, pcs, hd, hp, hO⟩ := outLay_of_heap H
      have e := hO.counts.2.2.1
      rw [show outA ob i + 24#64 + 16#64 = outA ob i + 40#64 from (ad_add _ 24 16).symm] at e
      obtain rfl : pcs = P := e.2.symm.trans (h.pcs i hi).2
      exact ⟨b, hc, hl, X, N, ks.size, hd, fun _ ↦ ⟨hp, hO⟩⟩
    · exact ⟨[], ⟨0, 0⟩, ⟨0, 0⟩, fun _ ↦ ⟨⟨0, 0⟩, []⟩, fun _ ↦ 0, 0, [], fun h ↦ absurd h hi⟩
  choose b hc hl X N n hd hh using key
  exact ⟨b, hc, hl, X, N, n, hd, hh⟩

/-- **`FinCut` from `AtFin`**, for the pool at the cut. -/
theorem AtFin.finCut (h : AtFin c s t yp p m es' bl own σ tb st)
    (h0 : EntryHeld c) {P : PoolPlace} {l : Nat → BitVec 64 × Nat}
    (S : AtSite c P σ l tb (bl ++ own) st.data.dmem) {z : StackParts} (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd) :
    ∃ obl fx sb rh Nr hk nk hc hl X N pcs n hd,
      FinCut c P σ l st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd ∧ RowsAligned st.data.dmem (c.ra + 48#64) := by
  obtain ⟨ob, obl, L, fx, sb, tot, pcs, rh, hP, hH⟩ := h.parts
  obtain ⟨obl', hc, hl, X, N, n, hd, hO⟩ := hH.outLay
  have so := h.base.sofar
  have la := so.apart
  have hro := h.appendRo h0
  have hslots := h.slots
  have hdis := h.disj.2
  have hobjs := h.objs.1
  have hpos := fun {b} ↦ h.pos (b := b)
  have hne := h.nonempty
  generalize st.data.dmem = d at *
  have hQ := hP.perm fun i hi ↦ (hO i hi).1
  obtain ⟨pre, hk, nk, hkv, hbl, htot⟩ := hH.steps
  obtain rfl := ptrAt_eq hP.wBase
  obtain rfl := ptrAt_eq hP.totW.1
  obtain rfl : wordOf d (c.R + 16#64) 8 = L := hP.wL.2
  obtain rfl : wordOf d (c.ra + 40#64) 8 = pcs := hP.totW.2.2
  have hp0 : 0 < wordOf d (c.ra + 40#64) 8 := by rw [hH.size]; exact hne
  have tabs : ∀ tb : Tbl, ∃ N, RowsAt d (c.ra + 48#64 + BitVec.ofNat 64 tb.H) (tableHdr rh tb.idx) N := fun tb ↦ by
    have ht : tb.idx < rh.length := by rw [hP.rows.1]; exact Nat.lt_succ_of_le tb.idx_le
    obtain ⟨N, hN⟩ := hP.rows.2 tb.idx ht
    refine ⟨N, ?_⟩
    unfold WalkMem.tableHdr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    exact hN
  choose Nr hNr using tabs
  have hblD := (List.pairwise_append.1 hdis).1
  have hblN : bl.Nodup := nodup_of_disjoint hblD fun b hb ↦ hpos (List.mem_append_left _ hb)
  rw [hbl, List.append_assoc] at hblN
  have hobN : ((List.range (wordOf d (c.R + 16#64) 8)).flatMap obl).Nodup := nodup_of_disjoint hH.apart.2 fun b hb ↦ by
    obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
    exact hpos (List.mem_append_right _ (hP.sub i (List.mem_range.1 hi) hb))
  have hobN' : ((List.range (wordOf d (c.R + 16#64) 8)).flatMap obl').Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i hi ↦ (hO i (List.mem_range.1 hi)).1.nodup_iff.2 ((List.nodup_flatMap.1 hobN).1 i hi), ?_⟩
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hne ↦ ?_) (List.nodup_range (n := wordOf d (c.R + 16#64) 8))
    exact fun b h1 h2 ↦ hQ.ne i (List.mem_range.1 hi) j (List.mem_range.1 hj) hne b h1 h2
  have lay : FinLay c σ d bl own obl' (wordOf d (c.R + 16#64) 8) (ptrAt d (c.R + 24#64)) rh Nr hk nk hc hl X N (wordOf d (c.ra + 40#64) 8) n hd :=
    { la := la
      live := fun b hb ↦ so.live_of_lv hb
      disj := fun b hb ↦ not_mem_of_pairwise hdis hb (hpos (List.mem_append_left _ hb))
      out := fun j hj ↦ (hO j hj).2
      nodup := List.nodup_cons.2 ⟨fun hb ↦ by
        obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
        have hi := List.mem_range.1 hi
        exact hH.fresh i hi _ ((hO i hi).1.mem_iff.1 hb) rfl, hobN'⟩
      own := fun b hb ↦ by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hP.arr
        · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
          exact hQ.sub i (List.mem_range.1 hi) hb
      rhLen := hP.rows.1
      tabs := hNr
      steps := hkv
      blNodup := (List.nodup_append.1 hblN).2.1
      blMem := fun b hb ↦ by
        rw [hbl, List.append_assoc]
        exact List.mem_append_right _ hb
      raNw := hobjs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (FinCut.ra_obj c))))
      al := hH.outAl
      pos := hH.pos
      pcs0 := hp0 }
  refine ⟨obl', fx, sb, rh, Nr, hk, nk, hc, hl, X, N, _, n, hd,
    { so := so
      site := S
      lay := lay
      parts := hQ
      objs := hobjs
      tot := ?_
      psize := rfl
      wEnd := hH.wEnd
      wCap := hH.wCap
      slots := hslots
      append := hro
      pre := h0
      fit := hz }, hH.runAl⟩
  obtain ⟨k, h1, h2⟩ := htot (Nat.ne_of_gt hp0)
  have hd1 := (List.nodup_append.1 hblN).2.2 _ h1
  exact ⟨k, by rw [hbl, List.append_assoc]; exact List.mem_append_left _ h1, h2, fun hb ↦ hd1 _ (List.mem_append_left _ hb) rfl,
    fun hb ↦ hd1 _ (List.mem_append_right _ hb) rfl⟩

/-- **The form of the run's rows that the build reads**: the addresses are not `0` and aligned, a chunk has `2 ^ 14` rows' room. -/
theorem FinCut.form {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {d : DataMem} {obl : Nat → List Region} {fx : Nat → List (BitVec 64 × Nat)}
    {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr}
    {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {n : Nat → Nat} {hd : Nat → List Region}
    (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) (al : RowsAligned d (c.ra + 48#64)) :
    (finG c P σ l d obl fx z).RowSetForm d := fun tb ↦ by
  have V := K.lay.vals
  have hT := K.lay.tabs tb
  obtain ⟨a1, a2⟩ := al tb.idx (Nat.lt_succ_of_le tb.idx_le) _ _ hT
  show Trace.Append.Body.ChunksForm d ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).hc0 tb)
    ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).cp0 tb)
    ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).c0 tb)
    ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).start tb)
  rw [V.hc0, V.c0, V.start]
  refine ⟨a1, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ⟨_, Nat.min_le_left _ _, (hT.2.2.2 i hi).2.2.2.1⟩⟩
  · rw [V.cp0 tb i hi]
    have hb := FinLay.outer_run (F := finG c P σ l d obl fx z) K.lay tb (List.mem_append_right _ (chunk_mem hT tb hi))
    exact ⟨(K.lay.la.2.2 _ (K.lay.live_bl (K.lay.blMem _ (List.mem_append_left _ hb)))).2.2.1, a2 _ (List.getElem_mem hi)⟩
  · have e : (tableHdr rh tb.idx).chunks.length = (Nr tb + 16384 - 1) / 16384 := hT.2.2.1
    omega
  · have h1 := (hT.2.2.2 i hi).2.1
    rw [(hT.2.2.2 i hi).1] at h1
    exact h1

/-- **`finIn` with the cut's memory** (`FinCut`), for the same choices. -/
theorem AtFin.finInCut (h : AtFin c s t yp p m es' bl own σ tb st)
    (h0 : EntryHeld c) {P : PoolPlace} {l : Nat → BitVec 64 × Nat}
    (S : AtSite c P σ l tb (bl ++ own) st.data.dmem) {z : StackParts} (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd) :
    ∃ obl fx sb, ((finG c P σ l st.data.dmem obl fx z).FinPre c.rt ∧ (finG c P σ l st.data.dmem obl fx z).FixPre sb ∧
      (finG c P σ l st.data.dmem obl fx z).CntPre c.ra ∧ (finG c P σ l st.data.dmem obl fx z).SrcPcs ∧
      (finG c P σ l st.data.dmem obl fx z).FinEntry ∧ (finG c P σ l st.data.dmem obl fx z).OutsHeap obl ∧
      (finG c P σ l st.data.dmem obl fx z).RowSetForm st.data.dmem ∧ PassOff (finG c P σ l st.data.dmem obl fx z) c.ra) ∧
      ∃ rh Nr hk nk hc hl X N pcs n hd, FinCut c P σ l st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd := by
  obtain ⟨obl, fx, sb, rh, Nr, hk, nk, hc, hl, X, N, pcs, n, hd, K, al⟩ := h.finCut h0 S hz
  have hF := K.finPre
  obtain ⟨e, hx, hC⟩ := h.passPre h0 K.parts (F := finG c P σ l st.data.dmem obl fx z) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, rfl⟩ hF
    K.passOff
  exact ⟨obl, fx, sb, ⟨hF, hx, hC, h.srcPcs rfl rfl hF.stack hF.rows, e, K.outsHeap, K.form al, K.passOff⟩, rh, Nr, hk, nk, hc, hl, X, N, pcs, n, hd, K⟩

/-- **All that `finish` asks, from `AtFin`**: the outputs' blocks `obl`, the fixups' counts `fx` and the bytes `sb` that the fixups read are chosen; the
values are memory's (`finG`). `S` is the pool at the cut, `hz` the callees' stacks. -/
theorem AtFin.finIn (h : AtFin c s t yp p m es' bl own σ tb st)
    (h0 : EntryHeld c) {P : PoolPlace} {l : Nat → BitVec 64 × Nat}
    (S : AtSite c P σ l tb (bl ++ own) st.data.dmem) {z : StackParts} (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd) :
    ∃ obl fx sb, (finG c P σ l st.data.dmem obl fx z).FinPre c.rt ∧ (finG c P σ l st.data.dmem obl fx z).FixPre sb ∧
      (finG c P σ l st.data.dmem obl fx z).CntPre c.ra ∧ (finG c P σ l st.data.dmem obl fx z).SrcPcs ∧
      (finG c P σ l st.data.dmem obl fx z).FinEntry ∧ (finG c P σ l st.data.dmem obl fx z).OutsHeap obl ∧
      (finG c P σ l st.data.dmem obl fx z).RowSetForm st.data.dmem ∧ PassOff (finG c P σ l st.data.dmem obl fx z) c.ra :=
  let ⟨obl, fx, sb, e, _⟩ := h.finInCut h0 S hz
  ⟨obl, fx, sb, e⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finIn
