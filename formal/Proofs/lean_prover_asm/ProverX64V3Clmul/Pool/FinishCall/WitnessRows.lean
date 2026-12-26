module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.Seg
public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.Passed
import ProverAsm.Heavy

/-!
# `FinishPre` can hold where `RowSet::append` reads what the two passes wrote

`finishPre_rows`: one memory meets `FinishPre` with two threads and their pool, one output, one pc, a
segment with one fixup, and one row of `XOR`:

| what | value |
|---|---|
| threads `T` | `2`, the pool's two workers not started |
| outputs `L` | `1` |
| pcs `P` | `1`: the run's count `5`, the output's `2` |
| rows | one chunk of one `XOR` row, `bytecode_read` `1`, its first count `4` |
| fixups | `1`, of delta `3`, on that count |
| live blocks | `6`: the outputs, its counts, its chunks' `Vec`, its rows, the `Pool`, the workers |

So the bytes `RowSet::append` reads hold the fixup's word (`fix_read`) and the count pass's word
(`slot_read`), and `srcRows` describes the row as the two passes leave it: its count `7`, its
`bytecode_read` `1 + 5`. `Witness.finishPre_inhabited` has no output, so it reaches neither.

The call site's parts hold at the same memory: `poolSite_rows` (`PoolSite`), `fixRest_rows` (`FixRest`),
`cntRest_rows` (`CntRest`), `finRest_rows` (`FinRest`, so `AppRest`).

The labels and the statics' addresses are `Witness`'s; `steps` is empty, the `RowSet` is empty, the
runtime owns nothing.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessRows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.FinishCall.Witness (witLabels a_topo a_pool a_panic a_jt a_arm a_fixVt a_cntVt a_tlsld
  a_dtpoff a_tbl l_fixTr l_cntTr l_tblTr l_syms got_labels gotAddr_add gotApart gotApart1 wR wIt wCell wRs wSv
  wRows wrt not_stk stk_iff not_it statics_iff)
open ProverX64V3Clmul.Trace.Append (Tbl xorIt InLive Parts)
open ProverAsm.Model.Segments (Segment Over RawTable foldHash h2)

@[expose] public section

attribute [local instance] witLabels

/-- A word of the low bytes at a literal address. -/
local macro "w_at" : tactic => `(tactic| exact word (by decide) (by decide) (by decide) (by decide))

/-- **`FinishPre` holds** of the witness: `T = 2`, `L = 1`, `P = 1`, one row, one fixup. -/
theorem finishPre_rows :
    FinishPre wrt 368 0 0 0 0 0 128 0 wR wIt wCell 0x11000#64 wRs 0x10E00#64 seg 1 1 2 0 σ tbs 0 lines fx sb wSv
      ⟨0#64, 0#64⟩ 0 [] (fun _ ↦ 0#64) (fun _ ↦ 0) wIt wRows mem := by
  have blk0 : (⟨0#64, 0#64⟩ : VecHdr).block 200 = [] := rfl
  have noReg : ∀ q, ¬ InRegions ((⟨0#64, 0#64⟩ : VecHdr).block 200) q := fun q ⟨b, hb, _⟩ ↦ by
    rw [blk0] at hb; cases hb
  have hbase : ∀ {q}, InRange 0x11000#64 (584 * 1) q → 0x11000 ≤ q.toNat ∧ q.toNat < 0x11248 := fun h ↦ by
    unfold InRange at h; bv_omega
  -- The runtime.
  have hgot : GotSlots σ mem := by
    refine ⟨fun l hl ↦ ?_, fun b hb ↦ ?_, gotPairwise_of (base := 0x10D00) fun l hl ↦ ?_⟩
    · have hj := (got_labels l hl).2
      have e0 := gotAddr_add hl 0 (by decide)
      rw [BitVec.add_zero] at e0
      rw [l_syms l hl]
      refine ⟨word (by omega) (by omega) (by decide) fun i hi ↦ ?_, ?_, fun i _ h ↦ h⟩
      · rw [e0, show 0x10D00 + 8 * runtimeSyms.idxOf l + 0 - 0x10000 + i =
          0xD00 + (8 * runtimeSyms.idxOf l + i) by omega]
        have hlt : 8 * runtimeSyms.idxOf l + i < 104 := by omega
        generalize 8 * runtimeSyms.idxOf l + i = k at hlt
        have : ∀ k < 104, lowByte (0xD00 + k) = 0 := by decide
        rw [this k hlt]
        simp
      · unfold NoWrap; omega
    · simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gotApart (by decide) (by decide)
    · have := gotAddr_add hl 0 (by decide)
      rwa [BitVec.add_zero] at this
  have hla : LiveApart σ mem := by
    refine ⟨fun b _ i _ h ↦ h, by unfold LiveDisjoint σ Apart; decide, fun b hb ↦ ?_⟩
    simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun i hi ↦ ?_, by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩ <;>
      simp only [poolBytes, workerBytes] at hi <;> exact m_low (by bv_omega) (by bv_omega)
  have hrt : RtAt wrt σ mem := ⟨trivial, hla, hgot⟩
  -- The threads' scratches.
  have htls : TlsScratch σ 2 tbs 0 lines mem := by
    intro i hi
    refine ⟨?_, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij p hp hp' ↦ ?_,
      fun p _ ↦ ⟨fun h ↦ h, by simp [lineBlock, InRange]⟩⟩
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · show ScratchAt mem 0x10300#64 (0#64, 0)
        exact ⟨by w_at, by w_at, by w_at, ⟨0, by w_at, le_rfl⟩, ⟨0, by w_at, .inl rfl⟩, rfl,
          by unfold NoWrap; decide, fun i hi ↦ absurd hi (by simp),
          fun i hi ↦ by simp only [scratchCellBytes] at hi; exact m_low (by bv_omega) (by bv_omega),
          by unfold NoWrap scratchCellBytes; decide⟩
      · show ScratchAt mem 0x10340#64 (0#64, 0)
        exact ⟨by w_at, by w_at, by w_at, ⟨0, by w_at, le_rfl⟩, ⟨0, by w_at, .inl rfl⟩, rfl,
          by unfold NoWrap; decide, fun i hi ↦ absurd hi (by simp),
          fun i hi ↦ by simp only [scratchCellBytes] at hi; exact m_low (by bv_omega) (by bv_omega),
          by unfold NoWrap scratchCellBytes; decide⟩
    · have hn : ∀ {k}, ¬ InRange (lineBlock (lines k)).1 (lineBlock (lines k)).2 p := by simp [lineBlock, InRange]
      have h1 := hp.resolve_right hn
      have h2 := hp'.resolve_right hn
      have ei : i = 0 ∨ i = 1 := by omega
      have ej : j = 0 ∨ j = 1 := by omega
      rcases ei with rfl | rfl <;> rcases ej with rfl | rfl
      · exact hij rfl
      · replace h1 : InRange 0x10300#64 40 p := h1
        replace h2 : InRange 0x10340#64 40 p := h2
        unfold InRange at h1 h2; bv_omega
      · replace h1 : InRange 0x10340#64 40 p := h1
        replace h2 : InRange 0x10300#64 40 p := h2
        unfold InRange at h1 h2; bv_omega
      · exact hij rfl
  -- `TOPOLOGY`: two threads.
  have htopo : TopologyAt 2 mem := by
    unfold TopologyAt
    rw [a_topo]
    exact ⟨2, 0, by w_at, by w_at, by w_at, rfl, by decide⟩
  have hpub : PubPre 2 wIt wCell 0 σ mem :=
    { topo := htopo, inTask := by w_at, cellW := by w_at, w0 := by decide
      topoNw := by rw [a_topo]; unfold NoWrap; decide, poolNw := by rw [a_pool]; unfold NoWrap; decide
      panicNw := by rw [a_panic]; unfold NoWrap; decide
      itStatics := fun h ↦ by have := statics_iff h; simp at this
      itCell := by unfold InRange; decide, itOwn := fun h ↦ h, itGot := gotApart1 (by decide) }
  have hmStk : ∀ q, stk wR 368 q → (mem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    ⟨m_stk (stk_iff hq).1 (stk_iff hq).2, fun h ↦ h⟩
  have hfgot : GotApart (wR - BitVec.ofNat 64 (368 + 8)) (368 + 2456) := gotApart (by decide) (by decide)
  have hcntVt : ∀ i < 8, (cntVtSlot + BitVec.ofNat 64 i).toNat = 0x10928 + i := fun i hi ↦ by
    simp only [cntVtSlot, a_cntVt, vtableCall]; bv_omega
  have hfixVt : ∀ i < 8, (fixVtA + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i).toNat = 0x10828 + i :=
    fun i hi ↦ by rw [a_fixVt]; simp only [vtableCall]; bv_omega
  have hstat : ∀ q, Statics q → (mem.get? q).isSome ∧ OffRt σ 2 tbs 0 lines q ∧ ¬ stk wR 368 q := by
    intro q hq
    have := statics_iff hq
    exact ⟨m_low (by omega) (by omega), offRt (by omega) (by omega), not_stk (by omega)⟩
  have hjt : ∀ q, InRange (addrOf fixupsJT) 24 q → 0x10700 ≤ q.toNat ∧ q.toNat < 0x10718 := by
    intro q h; rw [a_jt] at h; unfold InRange at h; bv_omega
  have hfar : ∀ q, FixFar fx 0x11000#64 1 sb q →
      (0x10700 ≤ q.toNat ∧ q.toNat < 0x10718) ∨ (0x11000 ≤ q.toNat ∧ q.toNat < 0x12000) := by
    rintro q (h | h | h | ⟨k, -, h⟩)
    · have := sb_iff h; omega
    · have := hbase h; omega
    · exact .inl (hjt q h)
    · have := segReg_iff h; omega
  have hcfar : ∀ q, CntFar 0x11000#64 wRs 0x10E00#64 seg 1 1 q →
      (0x10220 ≤ q.toNat ∧ q.toNat < 0x10230) ∨ (0x10E00 ≤ q.toNat ∧ q.toNat < 0x12000) := by
    rintro q (h | h | ⟨j, hj, h⟩)
    · have := hbase h; omega
    · unfold InRange at h; bv_omega
    · have := slotReg_iff hj h; omega
  have hstkOff : ∀ q, stk wR 368 q → OffRt σ 2 tbs 0 lines q := fun q hq ↦ by
    have := stk_iff hq; exact offRt (by omega) (by omega)
  have hitOff : ∀ q, InRange wIt 1 q → OffRt σ 2 tbs 0 lines q := fun q hq ↦ by
    unfold InRange at hq; exact offRt (by bv_omega) (by bv_omega)
  -- The pool.
  have hpre : PoolPre 0x12000#64 0x12300#64 2 wIt wCell σ mem :=
    { pool := poolAt
      workers := by unfold Apart; decide
      statics := fun q hq ↦ by
        have hp := poolMem_iff hq
        unfold InPool at hp
        refine ⟨fun hs ↦ ?_, fun hs ↦ by have := statics_iff (.inr (.inr hs)); omega⟩
        rcases hs with hs | hs | hs
        · have := statics_iff (.inl hs); omega
        · have := statics_iff (.inr (.inl hs)); omega
        · unfold InRange at hs; bv_omega
      itApart := fun h ↦ by have := poolMem_iff h; unfold InPool at this; simp at this
      cellApart := fun i hi h ↦ by have := poolMem_iff h; unfold InPool at this; bv_omega
      own := fun _ _ h ↦ h
      got := fun l hl i hi h ↦ by
        have := poolMem_iff h
        unfold InPool at this
        rw [gotAddr_add hl i hi] at this
        have := (got_labels l hl).2
        omega
      parker := fun i hi h ↦ absurd (h.2.symm.trans (once hi).2) (by decide) }
  have hpoolOff : ∀ q, PoolMem 0x12000#64 0x12300#64 2 mem q →
      0x12000 ≤ q.toNat ∧ q.toNat < 0x12330 := fun q hq ↦ by
    have := poolMem_iff hq; unfold InPool at this; omega
  have hfix : FixSite wrt 368 0 0 wR wIt wCell 0x11000#64 1 2 0 σ tbs 0 lines fx sb mem :=
    { head :=
        { frame := fun i hi ↦ m_stk (by bv_omega) (by bv_omega)
          frameNw := by unfold NoWrap; decide
          frameTopo := by rw [a_topo]; unfold Apart; decide
          frameIt := by unfold Apart; decide
          topo := htopo, topoNw := by rw [a_topo]; unfold NoWrap; decide
          T32 := by decide, itW := by w_at, itNw := by unfold NoWrap; decide
          itTopo := by rw [a_topo]; unfold Apart; decide
          wL := wordFrame (o := 16) (by decide) (by decide) rfl (by decide)
          wBase := wordFrame (o := 24) (by decide) (by decide) rfl (by decide)
          wIt := wordFrame (o := 64) (by decide) (by decide) rfl (by decide)
          L63 := by decide }
      pub := hpub, frame := ⟨by decide, by decide⟩, align := by decide
      sw := by decide, sd := by decide, lowOk := hmStk, got := hfgot, rt := hrt
      statLow := fun q hq ↦ (hstat q hq).2.2
      cellLow := fun i hi ↦ not_stk (by bv_omega)
      itLow := not_stk (by decide)
      vt := by
        rw [l_fixTr, a_fixVt]; show WordAt mem 0x10828#64 8 0; w_at
      vtNw := by rw [a_fixVt]; unfold NoWrap; decide
      vtOff := fun i hi ↦ ⟨not_stk (by rw [hfixVt i hi]; omega), not_it (by rw [hfixVt i hi]; omega)⟩
      outs :=
        { segs := fun k hk ↦ by
            obtain rfl : k = 0 := by omega
            exact ⟨segment, _, _, table, cp, nch, _, segFixups, fun p hp ↦ hp⟩
          mapped := fun k _ x hx i hi ↦ by
            rw [List.mem_singleton] at hx
            subst hx
            exact m_low (by bv_omega) (by bv_omega)
          apart := fun p hp k _ hs ↦ by
            have := segReg_iff hs
            rcases hp with hp | hp
            · have := sb_iff hp; omega
            · have := hbase hp; omega
          outs := fun i hi ↦ m_low (by bv_omega) (by bv_omega)
          outLow := by decide
          low := fun p h ↦ by
            rcases h with h | ⟨k, -, h⟩
            · have := sb_iff h; omega
            · have := segReg_iff h; omega }
      jt := fun i hi ↦ ⟨0, by
        rw [a_jt]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> w_at, by
        rw [a_jt, a_arm i hi]; decide⟩
      jtNw := by rw [a_jt]; unfold NoWrap; decide
      jtSeg := fun q hq k _ hs ↦ by have := hjt q hq; have := segReg_iff hs; omega
      frameSeg := fun q hq k _ hs ↦ by have := stk_iff hq; have := segReg_iff hs; omega
      far := fun q hq ↦ by have := hfar q hq; exact ⟨not_stk (by omega), not_it (by omega)⟩
      tls := htls
      rtOff := fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact hstkOff q hq
        · exact hitOff q hq
        · have := hfar q hq; exact offRt (by omega) (by omega)
      statOff := fun q hq ↦ (hstat q hq).2.1
      statSeg := fun q hq k _ hs ↦ by have := statics_iff hq; have := segReg_iff hs; omega
      pool := fun _ ↦ ⟨_, _, ⟨hpre, fun q hq ↦ not_stk (by have := hpoolOff q hq; omega), fun i hi hq ↦ by
          have := hpoolOff _ hq
          have e : (vtA fixVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i).toNat = 0x10828 + i := hfixVt i hi
          omega⟩,
        fun q hq ↦ by have := hpoolOff q hq; exact offRt (by omega) (by omega),
        fun q hq hm ↦ by have := hpoolOff q hm; have := hfar q hq; omega⟩ }
  have hcnt : CntSite wrt 368 0 0 0 wR wIt wCell 0x11000#64 wRs 0x10E00#64 seg 1 1 2 0 σ tbs 0 lines mem :=
    { frame := ⟨by decide, by decide⟩, align := by decide, sw := by decide, sd := by decide
      sa := by decide, lowOk := hmStk, got := hfgot, rt := hrt, topo := htopo
      topoNw := hpub.topoNw, poolNw := hpub.poolNw
      panicNw := hpub.panicNw, tlt := by decide, cellW := by w_at, w0 := by decide
      itm := fun i hi ↦ m_low (by bv_omega) (by bv_omega), itNw := BitVec.isLt _
      itStatics := hpub.itStatics, itCell := hpub.itCell, itOwn := fun h ↦ h
      itGot := gotApart1 (by decide)
      statLow := fun q hq ↦ (hstat q hq).2.2
      cellLow := fun i hi ↦ not_stk (by bv_omega)
      cellOwn := fun _ _ h ↦ h, itLow := not_stk (by decide)
      vt := by
        rw [l_cntTr]; show WordAt mem (vtA cntVt + BitVec.ofNat 64 vtableCall) 8 0
        rw [a_cntVt]; show WordAt mem 0x10928#64 8 0; w_at
      vtNw := by rw [a_cntVt]; unfold NoWrap; decide
      vtOff := fun i hi ↦ ⟨not_stk (by rw [hcntVt i hi]; omega), not_it (by rw [hcntVt i hi]; omega),
        fun h ↦ h⟩
      wL := wordFrame (o := 16) (by decide) (by decide) rfl (by decide)
      wBase := wordFrame (o := 24) (by decide) (by decide) rfl (by decide)
      wEnd := wordFrame (o := 104) (by decide) (by decide) rfl (by decide)
      wIt := wordFrame (o := 64) (by decide) (by decide) rfl (by decide)
      wRs := wordFrame (o := 120) (by decide) (by decide) rfl (by decide)
      rsTot := by w_at, rsP := by w_at, rsNw := by unfold NoWrap; decide
      outs := fun i hi ↦ m_low (by bv_omega) (by bv_omega), outNw := by decide, o64 := by decide
      segW := fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        show WordAt mem 0x11020#64 8 0x11300; w_at
      cnt := by
        refine ⟨fun j j' q q' hj hj' hq hq' hne p h h' ↦ ?_, fun j hj q hq i hi h ↦ ?_⟩
        · obtain rfl : j = 0 := by omega
          obtain rfl : j' = 0 := by omega
          have e : q = 0 ∨ q = 1 := by omega
          have e' : q' = 0 ∨ q' = 1 := by omega
          rcases e with rfl | rfl <;> rcases e' with rfl | rfl
          · exact hne rfl
          · rw [addr0] at h; rw [addr1] at h'; unfold InRange at h h'; bv_omega
          · rw [addr1] at h; rw [addr0] at h'; unfold InRange at h h'; bv_omega
          · exact hne rfl
        · have := slotReg_iff hj ⟨q, Nat.zero_le _, by omega, hq, h⟩
          bv_omega
      cntM := fun j hj q hq i hi ↦ by
        obtain rfl : j = 0 := by omega
        have e : q = 0 ∨ q = 1 := by omega
        rcases e with rfl | rfl
        · rw [addr0]; exact m_low (by bv_omega) (by bv_omega)
        · rw [addr1]; exact m_low (by bv_omega) (by bv_omega)
      cntNw := fun j hj q hq ↦ by
        obtain rfl : j = 0 := by omega
        have e : q = 0 ∨ q = 1 := by omega
        rcases e with rfl | rfl
        · rw [addr0]; decide
        · rw [addr1]; decide
      totNw := by decide
      far := fun q hq ↦ by
        have := hcfar q hq
        exact ⟨not_stk (by omega), not_it (by omega), fun hs ↦ by have := statics_iff hs; omega⟩
      frameCnt := fun q hq j hj hs ↦ by have := stk_iff hq; have := slotReg_iff hj hs; omega
      farCnt := fun q hq j hj hs ↦ by
        have := slotReg_iff hj hs
        rcases hq with hq | hq
        · have := hbase hq; omega
        · unfold InRange at hq; bv_omega
      tls := htls
      rtOff := fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact hstkOff q hq
        · exact hitOff q hq
        · have := hcfar q hq; exact offRt (by omega) (by omega)
      statOff := fun q hq ↦ (hstat q hq).2.1
      statCnt := fun q hq j hj hs ↦ by have := statics_iff hq; have := slotReg_iff hj hs; omega
      pool := fun _ ↦ ⟨_, _, ⟨hpre, fun q hq ↦ not_stk (by have := hpoolOff q hq; omega), fun i hi hq ↦ by
          have := hpoolOff _ hq
          have e : (vtA cntVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i).toNat = 0x10928 + i := hcntVt i hi
          omega⟩,
        fun q hq ↦ by have := hpoolOff q hq; exact offRt (by omega) (by omega),
        fun q hq hm ↦ by have := hpoolOff q hm; have := hcfar q hq; omega⟩ }
  -- `RowSet::append`'s precondition.
  have hsf : A.sfBlks = [] := by simp [ASrc.sfBlks, ASrc.sfBlk, A, VecHdr.block, Trace.Append.Tbl.all]
  have hrows : ∀ tb : Tbl, WordAt mem (wRows + BitVec.ofNat 64 tb.H) 8 0 ∧
      WordAt mem (wRows + BitVec.ofNat 64 tb.H + 8#64) 8 0 ∧ WordAt mem (wRows + BitVec.ofNat 64 tb.H + 16#64) 8 0 ∧
      WordAt mem (wRows + BitVec.ofNat 64 (tb.H + 24)) 8 0 := by
    intro tb
    cases tb <;> exact ⟨by w_at, by w_at, by w_at, by w_at⟩
  have hBs : ∀ b ∈ A.sfBlks ++ A.Bs, b ∈ σ.live ∧ 0 < b.2 := by
    rw [hsf, List.nil_append]
    intro b hb
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact ⟨by simp [σ], by decide⟩
  have happ : AppSite A wR 368 wIt wCell 0x11000#64 2 σ tbs 0 lines fx 1 0x10E00#64 seg 1 mem wSv ⟨0#64, 0#64⟩
      wRows wIt 128 0 0 :=
    { itTbk := by rw [xorIt, a_dtpoff, BitVec.add_zero]
      sw := by decide, sd := by decide, sfNw := by unfold NoWrap; decide
      vec := fun tb ↦ ⟨(hrows tb).1, (hrows tb).2.1⟩
      clen := fun tb ↦ (hrows tb).2.2.1
      len := fun tb ↦ (hrows tb).2.2.2
      c0cap := fun _ ↦ le_rfl, cap63 := fun _ ↦ by simp [A], c0le := fun _ ↦ Nat.zero_le _
      ptrs := fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      op := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        show WordAt mem 0x11020#64 8 0x11300; w_at
      ol := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        show WordAt mem 0x11028#64 8 1; w_at
      cp := fun tb j hj ↦ by
        obtain rfl : j = 0 := by omega
        cases tb <;> exact word (by decide) (by decide) (by decide) (by decide)
      nc := fun tb j hj ↦ by
        obtain rfl : j = 0 := by omega
        cases tb <;> exact word (by decide) (by decide) (by decide) (by decide)
      cl := fun tb j hj c hc ↦ by
        obtain ⟨rfl, rfl⟩ := nc_iff hc
        rw [vec_eq]; show WordAt mem 0x11410#64 8 1; w_at
      rsNw := fun tb j hj ↦ by
        obtain rfl : j = 0 := by omega
        cases tb <;> unfold NoWrap <;> decide
      vecNw := fun tb j hj hn ↦ by
        obtain ⟨rfl, -⟩ := nc_iff hn
        show (0x11400#64).toNat + 24 * 1 < 2 ^ 64; decide
      tasks := fun tb ↦ by cases tb <;> decide
      rowsLt := fun tb ↦ by cases tb <;> decide
      srcW := fun tb j hj c hc ↦ by
        obtain ⟨rfl, rfl⟩ := nc_iff hc
        rw [vec_eq]; show WordAt mem 0x11408#64 8 0x11500; w_at
      srcRows := fun m2 hm tb j hj c hc i hi ↦ by
        obtain ⟨rfl, rfl⟩ := nc_iff hc
        obtain rfl : j = 0 := by omega
        obtain rfl : i = 0 := by have : i < 1 := hi; omega
        obtain ⟨hb, ho⟩ := passed_row hm
        have hw : ∀ {o v : Nat}, o + 4 ≤ 24 → v < 256 ^ 4 →
            (∀ i < 4, (if o + i = 8 then (7 : UInt8) else if o + i = 20 then 1 else 0) = UInt8.ofNat (v / 256 ^ i)) →
            WordAt m2 (0x11500#64 + BitVec.ofNat 64 o) 4 v := fun {o v} hon hv h ↦ wordAt_of_digits hv fun i hi ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb (o + i) (by omega), h i hi]
        refine ⟨0, 1, 5, hw (o := 0) (by decide) (by decide) (by decide),
          hw (o := 20) (by decide) (by decide) (by decide), by decide, ho, fun b hb' ↦ ?_⟩
        have hb24 : b < 24 := hb'
        show (if b = 8 then (7 : UInt8) else if b = 20 then 6 else 0) = if 20 ≤ b ∧ b < 20 + 4 then
          u32Byte ((1 + 5) % 2 ^ 32) (b - 20) else (m2.get? (0x11500#64 + BitVec.ofNat 64 b)).getD 0
        rw [hb b hb24, Option.getD_some]
        clear hb'
        revert b
        decide
      srcStill := fun q hq ↦ by
        have := src_iff hq
        refine ⟨still (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InPool; omega), noReg q,
          fun h ↦ ?_⟩
        unfold InRange at h; bv_omega
      live := hBs
      blkSteps := fun b _ h ↦ by rw [blk0] at h; cases h
      blkLines := fun _ _ _ _ _ _ h ↦ by simp [lineBlock, InRange] at h
      sfApart := fun tb _ _ b hb ↦ by simp [ASrc.sfBlk, A, VecHdr.block] at hb
      chunkNe := fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      chunkInj := fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
      bsOther := fun b _ h ↦ by rw [hsf] at h; cases h
      rsB := fun tb j hj ↦ by
        obtain rfl : j = 0 := by omega
        refine ⟨(0x11000#64, 584), by simp [A], ?_⟩
        cases tb <;> exact ⟨by decide, by decide⟩
      vecB := fun tb j hj c hc ↦ by
        obtain ⟨rfl, rfl⟩ := nc_iff hc
        rw [vec_eq]
        exact ⟨(0x11400#64, 24), by simp [A], by decide, by decide⟩
      srcB := fun tb j hj c hc ↦ by
        obtain ⟨rfl, rfl⟩ := nc_iff hc
        obtain rfl : j = 0 := by omega
        exact ⟨(0x11500#64, 24), by simp [A], by decide, by decide⟩
      offsB := fun tb j hj c hc ↦ by
        obtain rfl : j = 0 := by omega
        exact ⟨(0x11300#64, 4), by simp [A], by decide, by decide⟩
      calm := fun q hq ↦ by
        have := reads_iff hq
        exact ⟨quiet (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InPool; omega) (by omega)
          (by omega) (by omega), noReg q, fun h ↦ by unfold InRange at h; bv_omega⟩
      noLive := fun q hq hl ↦ by
        have hl := live_iff hl
        unfold InPool at hl
        rcases hq with ⟨tb, h | h⟩ | h | h | h | h | ⟨i, -, h⟩
        · have := Trace.Append.Tbl.idx_le tb
          rw [Trace.Append.Tbl.H_eq] at h
          unfold InRange at h; bv_omega
        · have := vt_at tb h; omega
        · have := statics_iff h; omega
        · unfold InRange at h; bv_omega
        · unfold InRange at h; bv_omega
        · rw [a_tlsld] at h; unfold InRange at h; bv_omega
        · have := cell_iff h; omega
      poolBlk := fun _ p wp hp q hq ↦ by
        obtain ⟨rfl, rfl⟩ := poolAt_unique hp poolAt
        have := poolMem_iff hq
        rw [hsf, List.nil_append]
        rcases this with h | h
        · exact ⟨(0x12000#64, poolBytes), by simp [σ], by unfold InRange poolBytes; bv_omega, by simp [A]⟩
        · exact ⟨(0x12300#64, workerBytes * 2), by simp [σ], by unfold InRange workerBytes; bv_omega, by simp [A]⟩
      cellGot := fun i _ q hq ↦ gotApart1 (by have := cell_iff hq; omega)
      hdrApart := fun tb q hq ↦ by
        have := Trace.Append.Tbl.idx_le tb
        rw [Trace.Append.Tbl.H_eq] at hq
        unfold InRange at hq
        have hq' : 0x10500 ≤ q.toNat ∧ q.toNat < 0x105C0 := by bv_omega
        refine ⟨fun ⟨t, ht⟩ ↦ by have := vt_at t ht; omega, fun hs ↦ by have := statics_iff hs; omega,
          fun h ↦ ?_, fun h ↦ ?_⟩
        · unfold InRange at h; bv_omega
        · rw [a_tlsld] at h; unfold InRange at h; bv_omega
      vt := fun tb ↦ by
        rw [l_tblTr, a_tbl]
        cases tb <;> exact word (by decide) (by decide) (by decide) (by decide)
      vtNw := fun tb ↦ by
        rw [a_tbl]; cases tb <;> unfold NoWrap <;> decide
      xtlsNw := by rw [a_tlsld]; unfold NoWrap; decide
      xtlsOff := by rw [a_tlsld]; w_at }
  exact
    { fix := hfix, cnt := hcnt
      apart := ⟨fun k k' hk hk' h ↦ absurd (by omega) h, fun k _ i hi h ↦ by have := segReg_iff h; bv_omega⟩
      cntSeg := fun q hq k _ hs ↦ by
        have := segReg_iff hs
        rcases hq with hq | hq | hq | hq | hq
        · have := hbase hq; omega
        · unfold InRange at hq; bv_omega
        · have := statics_iff hq; omega
        · unfold InRange at hq; bv_omega
        · simp only [cntVtSlot, a_cntVt, vtableCall] at hq; unfold InRange at hq; bv_omega
      cellOff := fun i hi ↦ offRt (by bv_omega) (by bv_omega)
      vtOff := fun i hi ↦ offRt (by rw [hcntVt i hi]; omega) (by rw [hcntVt i hi]; omega)
      statM := fun q hq ↦ (hstat q hq).1
      sr := by decide, sm := by decide, sap := by decide, sf := by decide, L55 := by decide
      wSv := wordFrame (o := 272) (by decide) (by decide) rfl (by decide)
      wMask := wordFrame (o := 984) (by decide) (by decide) rfl (by decide)
      wRows := wordFrame (o := 992) (by decide) (by decide) rfl (by decide)
      hdr := ⟨by w_at, by w_at, by w_at, le_rfl⟩
      cap63 := by decide, bytes := fun i hi ↦ absurd hi (Nat.not_lt_zero _), B0len := rfl
      blk := fun b hb ↦ by rw [blk0] at hb; cases hb
      blkLine := fun b hb ↦ by rw [blk0] at hb; cases hb
      outLn := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        show WordAt mem 0x11238#64 8 0; w_at
      outNl := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        show WordAt mem 0x11240#64 8 0; w_at
      srcNw := fun _ _ ↦ by unfold NoWrap; decide
      quiet := fun q hq ↦ by
        rcases hq with hq | hq | ⟨j, -, hq⟩
        · unfold InRange at hq
          exact quiet (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
            (by unfold InPool; bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
        · exact absurd hq (noReg q)
        · exact absurd hq (by simp [InRange])
      svNw := by unfold NoWrap; decide, svGot := gotApart (by decide) (by decide)
      svBlk := fun q _ ↦ noReg q
      outSteps := fun q hq ↦ ⟨fun h ↦ by have := hbase hq; unfold InRange at h; bv_omega, noReg q⟩
      srcSteps := fun _ _ q hq ↦ absurd hq (by simp [InRange])
      stkLive := fun q hq hl ↦ by have := stk_iff hq; have hl := live_iff hl; unfold InPool at hl; omega
      app := ⟨A, happ⟩ }

/-! ## The call site's parts -/

/-- **`PoolSite` holds** of the witness. -/
theorem poolSite_rows : PoolSite 2 wIt wCell 0 σ tbs 0 lines mem :=
  let h := finishPre_rows
  { pub := h.fix.pub, tls := h.fix.tls, statM := h.statM, statOff := h.fix.statOff
    itOff := h.fix.rtOff _ (.inr (.inl (by unfold InRange; decide))), cellOff := h.cellOff
    pool := fun hT ↦ let ⟨p, wp, hp, ho, _⟩ := h.fix.pool hT; ⟨p, wp, hp.pre, ho⟩
    poolLive := fun _ ↦ ⟨_, _, poolAt, by simp [σ], by simp [σ], fun i hi h ↦
      absurd (h.2.symm.trans (once hi).2) (by decide)⟩ }

/-- **`FixRest` holds** of the witness: one fixup. -/
theorem fixRest_rows : FixRest 368 0 0 wR wIt wCell 0x11000#64 1 2 σ tbs 0 lines fx sb mem :=
  let h := finishPre_rows.fix
  { sw := h.sw, sd := h.sd, statLow := h.statLow, cellLow := h.cellLow, itLow := h.itLow, jtSeg := h.jtSeg
    frameSeg := h.frameSeg, far := h.far, rtOff := h.rtOff, statSeg := h.statSeg
    poolSep := fun hT p wp hpp ↦ by
      obtain ⟨p', wp', hp, -, hf⟩ := h.pool hT
      obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pool hp.pre.pool
      exact ⟨hp.lowPool, hp.vtPool, hf⟩ }

/-- **`CntRest` holds** of the witness: one pc, one output. -/
theorem cntRest_rows : CntRest 368 0 wR wIt 0x11000#64 wRs 0x10E00#64 seg 1 1 2 σ tbs 0 lines wCell mem :=
  let h := finishPre_rows.cnt
  { sa := h.sa, rsNw := h.rsNw, segW := h.segW, cnt := h.cnt, cntM := h.cntM, cntNw := h.cntNw, totNw := h.totNw
    far := h.far, frameCnt := h.frameCnt, farCnt := h.farCnt, rtOff := h.rtOff, statCnt := h.statCnt
    poolSep := fun hT p wp hpp ↦ by
      obtain ⟨p', wp', hp, -, hf⟩ := h.pool hT
      obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pool hp.pre.pool
      exact ⟨hp.lowPool, hp.vtPool, hf⟩ }

/-- **`FinRest` holds** of the witness, so `AppRest` for a caller's values: an output with a row has an
offset. -/
theorem finRest_rows : ∃ Bs0, FinRest 368 0 0 0 0 128 0 wR wIt wCell 0x11000#64 wRs 0x10E00#64 seg 1 1 2 σ tbs 0
    lines fx wSv ⟨0#64, 0#64⟩ 0 (fun _ ↦ 0#64) (fun _ ↦ 0) wIt wRows Bs0 mem := by
  have h := finishPre_rows
  obtain ⟨A', ha⟩ := h.app
  have hol : ∀ j < 1, A'.ol j = 1 := fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact (ha.ol 0 (by decide)).2.symm.trans (show WordAt mem 0x11028#64 8 1 by w_at).2
  exact ⟨A'.Bs, h.apart, h.cntSeg, h.sr, h.sm, h.sap, h.sf,
    fun q hq ↦ let k := h.quiet q hq; ⟨fun i hi hc ↦ k.off.2.2 i hi (.inl hc), k.it, k.pool, k.segs, k.slots⟩, A', rfl,
    { words := ⟨ha.vec, ha.clen, ha.len, ha.ptrs⟩, itTbk := ha.itTbk, sw := ha.sw, sd := ha.sd, op := ha.op, ol := ha.ol
      owords := ⟨ha.cp, ha.nc, ha.cl, ha.srcW⟩, tasks := ha.tasks, rowsLt := ha.rowsLt
      olPos := fun _ j hj _ ↦ by rw [hol j hj]; decide
      srcRows := ha.srcRows, srcStill := ha.srcStill, calm := ha.calm }⟩

end

#guard_axioms finishPre_rows
#guard_axioms poolSite_rows
#guard_axioms fixRest_rows
#guard_axioms cntRest_rows
#guard_axioms finRest_rows
#guard_axioms fix_read
#guard_axioms slot_read

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
