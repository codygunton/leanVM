module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextHead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextSite
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsInv
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Run1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Sources

/-!
# The dispatch that folds the rows (x86-64)

Each claim folds its chunks of the old rows at the round's challenge into the new rows, and adds the next message's two sums to its worker's slot.

- `nextE`, `nextSrc`: the job's addresses and its row closure, `interp` of two old rows;
- `NextHead.inv`, `NextHead.at`: the job's invariant and the site's conditions at the head;
- `NextHead.dispatch`: the dispatch, to the state `NextEnd` (directive `1539`). Its claims allocate nothing, so it has no other end.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (decNat nat64)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The dispatch's addresses, the new rows at `rwN` and the slots at `sl`. -/
def nextE (c : OCall) (rwN sl : BitVec 64) : RsEnv := ⟨c.of 400, c.of 256, c.of 176, c.of 424, c.of 616, c.of 496, rwN, sl⟩

/-- Element `k` of old row `j`. -/
def oldRow (x : StepState) (N : Nat) (j : ℕ) : Row := fun k ↦ lE ((x.rows N).getD (4 * j + k.val) 0)

/-- **The closure that folds two old rows** at the challenge `ch`; `N` old rows, `h` new ones. -/
def nextSrc (c : OCall) (P : StepPtrs) (x : StepState) (ch : E) (N h : Nat) : RowSrc := C1.srcOf ⟨c.of 624, c.of 88, P.rwP, c.of 144, N, oldRow x N, lE ch⟩ h

/-- **After the dispatch that folds the rows** (directive 1539): the new rows and the slots' sums are the specification's. The old rows are not freed yet. -/
structure NextEnd [Kraken.Labels] (c : OCall) (r : Nat) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (x : StepState) (ch : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (rwN sl : BitVec 64) (pe ef : Nat) (m : MachineData) : Prop where
  lt : r < c.nv
  body : Body c lines (headBl c P r rwN sl) sp pf pv σc m
  rbx : reg m .rbx = BitVec.ofNat 64 c.X.T
  rbp : reg m .rbp = BitVec.ofNat 64 ef
  sum : pe + ef = c.X.T
  words : RoundWords c P x.gamma (r + 1) m
  slots : FW c m 64 sl.toNat ∧ FW c m 80 pe ∧ FW c m 600 c.X.T
  rows : FW c m 8 (2 ^ (c.nv - r)) ∧ FW c m 16 rwN.toNat ∧ FW c m 768 (2 ^ (c.nv - (r + 1)))
  old : FW c m 88 (2 ^ (c.nv - r)) ∧ FW c m 96 P.rwP.toNat
  done : RowsDone (nextE c rwN sl) (nextSrc c P x ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1)))) c.X.T (2 ^ (c.nv - (r + 1))) m.dmem
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  pointAt : EsAt m.dmem P.ptP (x.rs ++ [ch])
  held : HeldAs c c.tabs m
  shape : Shaped (2 ^ (c.nv - r)) x.st
  drive : drive (c.input.openSteps (r + 1)) c.sp c.pf = some (nextStep x ch, sp, pf)

end

public section

theorem next_tab : (C1.tabL, spillBytes) ∈ proveImageAll.tables ∧ (C1.tabL, 16) ∈ proveImageAll.aligns := by decide +kernel

theorem nextFit [Kraken.Labels] {c : OCall} {vt2 : Label} (F : RowsFile c nextK.vt vt2) : SiteFit nextK := ⟨by decide, by decide, by decide +kernel, F.vt1⟩

/-- Regions apart are not the same. -/
theorem ne_of_apart {a b : Region} (h : Apart a.1 a.2 b.1 b.2) (ha : 0 < a.2) (na : NoWrap a.1 a.2) : a ≠ b := by
  rintro rfl
  have h0 : InRange a.1 a.2 (a.1 + BitVec.ofNat 64 0) := inRange_of_lt _ ha
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart h na na h0 h0

/-- Two blocks of the run at different places of its list are not the same. -/
theorem ORun.blk_ne [Host] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} (he : OEntry c) (R : ORun c lines bl sp pf pv σ m) {a b : Region} (h : Apart a.1 a.2 b.1 b.2) (ha : a ∈ bl) : a ≠ b :=
  ne_of_apart h (R.block_reg he ha).1 (R.block_reg he ha).2.2.1

section
variable [Host] {k k1 S r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {P : StepPtrs} {x : StepState} {ch : E} {rwN sl : BitVec 64} {pe ef : Nat} {vt2 : Label}

omit [Host] in
/-- Half the rows. -/
theorem half_rows (h : r < c.nv) : 2 ^ (c.nv - r) = 2 * 2 ^ (c.nv - (r + 1)) := by rw [show c.nv - r = c.nv - (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- **The job's invariant at the head.** -/
theorem NextHead.inv (he : OEntry c) (F : RowsFile c nextK.vt vt2) (H : NextHead c r lines P x ch sp pf pv σ rwN sl pe ef st.data) :
    RsInv (nextE c rwN sl) (nextSrc c P x ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1)))) C1.tabL c.X.T (2 ^ (c.nv - (r + 1))) st.data.dmem ∧
      ∀ q, RsRd (nextE c rwN sl) (nextSrc c P x ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1)))) C1.tabL q → SiteG nextK c (headBl c P r rwN sl) q := by
  have R := H.body.run
  have hn := half_rows H.lt
  set h := 2 ^ (c.nv - (r + 1)) with hh
  set N := 2 ^ (c.nv - r) with hN
  have h0 : 0 < h := Nat.two_pow_pos _
  have hbl := R.blApart
  simp only [headBl, StepPtrs.blocks, List.pairwise_cons] at hbl
  have m1 : (sl, 128 * c.X.T) ∈ headBl c P r rwN sl := List.mem_cons_self ..
  have m2 : (rwN, 96 * h) ∈ headBl c P r rwN sl := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have m3 : (P.rwP, 96 * N) ∈ headBl c P r rwN sl := by simp [headBl, StepPtrs.blocks, hN]
  have n12 := R.blk_ne he (hbl.1 _ (List.mem_cons_self ..)) m1
  have n13 := R.blk_ne he (hbl.1 (P.rwP, 96 * N) (by simp [hN])) m1
  have n23 := R.blk_ne he (hbl.2.1 (P.rwP, 96 * N) (by simp [hN])) m2
  obtain ⟨-, -, p3, -⟩ := R.block_reg he m3
  have p3' : P.rwP.toNat + 96 * N ≤ 2 ^ 64 := p3
  have hxl : (x.rows N).length = 4 * N := by simp [StepState.rows, List.length_flatMap, Nat.mul_comm]
  have eN : N = (BitVec.ofNat 64 N).toNat := by rw [nat64 (by omega)]
  refine rows_inv (K := nextK) (bs := [(P.rwP, 96 * N)]) he F R (oe := 400) (ov := 256) (ou := 176) (om := 424) (of' := 616) (ow := 496) next_tab.1 next_tab.2 (by decide) ⟨H.view.2.2.2.1, H.view.2.2.2.2⟩ ⟨H.view.1, H.view.2.1, H.view.2.2.1⟩ H.wrap.1 H.wrap.2 H.caps.1 H.new ?_ ?_
    (fun b hb ↦ List.mem_singleton.mp hb ▸ m3) m2 m1 (fun hb ↦ n23 (List.mem_singleton.mp hb)) (fun hb ↦ n13 (List.mem_singleton.mp hb)) n12.symm
  · refine ⟨words2 H.caps.2.1 H.caps.2.2, ?_, fun j hj ↦ ?_, f192s_of H.chal (by simp) fun j hj ↦ ?_, by show 2 * h ≤ N; omega, of_noWrap he (by decide) (by decide), of_noWrap he (by decide) (by decide), p3, of_noWrap he (by decide) (by decide)⟩
    · show WordsAt st.data.dmem (c.of 88 + 8#64) 2 _
      rw [show c.of 88 + 8#64 = c.of 96 from of_add c 88 8]
      exact words2 H.old.2.1 (eN ▸ H.old.2.2)
    · have hj : j < N := hj
      have hr := f192s_of H.rowsAt (n := 4 * N) (f := fun i ↦ lE ((x.rows N).getD i 0)) (Nat.le_of_eq hxl.symm) fun _ _ ↦ rfl
      intro i hi t ht
      have := hr (4 * j + i) (by omega) t ht
      rw [show 24 * (4 * j + i) + t = 96 * j + (24 * i + t) by omega, ← Prove.add_add_ofNat] at this
      refine this.trans ?_
      simp only [hi, dite_true]
      rfl
    · obtain rfl : j = 0 := by omega
      rfl
  · rintro q (h1 | h1 | h1 | h1)
    · exact .inl ⟨624, 16, by decide, h1⟩
    · exact .inl ⟨96, 16, by decide, by rw [← of_add c 88 8]; exact h1⟩
    · exact .inr (.inl ⟨_, List.mem_singleton_self _, h1⟩)
    · exact .inl ⟨144, 24, by decide, h1⟩

/-- **The site's conditions at the head.** -/
theorem NextHead.at (he : OEntry c) (F : RowsFile c nextK.vt vt2) (H : NextHead c r lines P x ch sp pf pv σ rwN sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 1407)) :
    AtHeadK nextK k c.dc σ lines (tasks (2 ^ (c.nv - (r + 1)))) st := by
  have R := H.body.run
  have hn := half_rows H.lt
  have hnw : 96 * 2 ^ (c.nv - r) ≤ 2 ^ 64 := by
    have : NoWrap P.rwP (96 * 2 ^ (c.nv - r)) := (R.block_reg he (b := (P.rwP, 96 * 2 ^ (c.nv - r))) (by simp [headBl, StepPtrs.blocks])).2.2.1
    unfold NoWrap at this
    omega
  have l24 : (Sym.load 0 24 8).eval (nextK.headEnv c.dc st.data) = BitVec.ofNat 64 (2 ^ (c.nv - r)) := ProverX64V3Clmul.Trace.eval_load (env := nextK.headEnv c.dc st.data) (r := 0) (by have := H.kept.1; rw [FW, of_eq] at this; exact this)
  exact
    { pc := hpc
      rsp := H.body.rsp.trans (of_eq c 0)
      it := H.r15
      cnt := by
        show BinOp.apply .shr .W64 (reg st.data .r12 + BitVec.ofNat 64 1023) (BitVec.ofNat 64 10) = _
        rw [H.r12, ← BitVec.ofNat_add, ProverX64V3Clmul.Trace.shr_apply (by omega) 10 (by decide)]
        rfl
      nLt := by unfold tasks rowChunk; omega
      inv := R.headInv (nextFit F) he F.free
      df := H.body.df
      regs := fun p hp ↦ by rw [List.mem_singleton.mp hp]; exact H.rbx.trans H.r13.symm
      itW := .inr (.inr (.inl (by have := H.words.wordsB.inTask; rw [FW, of_eq] at this; exact this)))
      zt := .inl rfl
      nt := fun b hb ↦ by
        cases hb
        show CmpOp.apply .ult .W64 ((Sym.load 0 24 8).eval _) (BitVec.ofNat 64 2050) = _
        rw [l24, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide), decide_eq_decide]
        unfold tasks rowChunk
        omega }

/-- **The dispatch that folds the rows.** -/
theorem NextHead.dispatch (hp : Placed openCode k) (h1 : Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1.code k1) (he : OEntry c) (F : RowsFile c nextK.vt vt2) (L : SiteLib c S) (hS : c.rt.budget + C1.fsz ≤ S)
    (H : NextHead c r lines P x ch sp pf pv σ rwN sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 1407)) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 1539) ∧ ∃ lines' σ', NextEnd c r lines' P x ch sp pf pv σ' rwN sl pe ef s.data) st := by
  have R := H.body.run
  have hr := half_rows H.lt
  have hh : 0 < 2 ^ (c.nv - (r + 1)) := Nat.two_pow_pos _
  obtain ⟨hI, hRd⟩ := H.inv he F
  have m1 : (sl, 128 * c.X.T) ∈ headBl c P r rwN sl := List.mem_cons_self ..
  have m2 : (rwN, 96 * 2 ^ (c.nv - (r + 1))) ∈ headBl c P r rwN sl := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hrw : 0 < (nextE c rwN sl).rowsP.toNat := by
    by_contra h
    exact H.nz (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos h))
  have hloc : (nextSrc c P x ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1)))).Local := pairsSrc_local ..
  have hent : Kraken.label! nextK.tramp = Host.addrOf k1 := h1.label (j := 0) (by decide +kernel)
  have hrun : RowsRun c.rt S c.X.T c.X.tbs (Host.addrOf k1) C1.tabL (nextE c rwN sl) (nextSrc c P x ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1)))) (2 ^ (c.nv - (r + 1))) (addrOf nextK.vt) c.X.cell fun _ ↦ False := C1.rows_run h1 hS hloc hrw
  have J := rows_job (K := nextK) (bl := headBl c P r rwN sl) (d0 := st.data) hrun hloc hI hrw hh (by show (⟨_, _, _, _⟩ : Job) = ⟨_, _, _, _⟩; rw [hent]; exact congrArg (fun a ↦ (⟨a, _, _, _⟩ : Job)) (of_eq c 400).symm) hRd m2 m1
  refine (job_run nextKit hp he (nextFit F) L R (H.at he F hpc) J).mono fun s hs ↦ ?_
  obtain ⟨σ', lines', cs, D⟩ := hs.resolve_left fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  have hBf : ∀ q, rowsBf (nextE c rwN sl) c.X.T (2 ^ (c.nv - (r + 1))) q → Ours c (headBl c P r rwN sl) q := fun q hq ↦ .inr (hq.elim (fun h ↦ ⟨_, m2, h⟩) fun h ↦ ⟨_, m1, h⟩)
  obtain ⟨R', K⟩ := D.run he (nextFit F) F.free R (H.body.rsp.trans (of_eq c 0)) H.body.df hBf fun w _ ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
  have hsl : slotsB (rowsW (nextE c rwN sl) (nextSrc c P x ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1)))) c.X.T (2 ^ (c.nv - (r + 1))) st.data.dmem) c.X.T s.data.dmem = [] := List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
  rw [hsl, List.nil_append] at R'
  have hsh : ∀ q, LineB c lines q ∨ c.X.W lines st.data.dmem q → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl hq
  have hbl := R.blApart
  simp only [headBl, List.pairwise_cons] at hbl
  have inB : ∀ b ∈ P.blocks c (2 ^ (c.nv - r)), b ∈ headBl c P r rwN sl := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have Y : Stay c (P.blocks c (2 ^ (c.nv - r))) (siteDr nextK) st.data.dmem s.data.dmem := stay_of he R K (fun _ h ↦ h) inB fun b hb q hq ↦ by
    have ho := (R.blOff b (inB b hb) q hq).1
    have hw := (R.block_reg he (inB b hb)).2.2.1
    refine ⟨fun h ↦ ho (hsh q (.inl h)), fun h ↦ h.elim (fun h ↦ ho (hsh q (.inr h))) fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_⟩
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hbl.2.1 b hb) (R.block_reg he m2).2.2.1 hw hq h
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hbl.1 b (List.mem_cons_of_mem _ hb)) (R.block_reg he m1).2.2.1 hw hq h
  have hsv := saved_keep he R H.body.saved K fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact fun h ↦ R.stackX q (.inl h) (hsh q (.inl hq))
    · exact fun h ↦ R.stackX q (.inl h) (hsh q (.inr hq))
    · exact ours_stk he R (hBf q hq)
  have w1 := D.words (80, 8, .kept .rdi) (by simp [nextK]) rfl
  have w2 := D.words (784, 8, .kept .r12) (by simp [nextK]) rfl
  have hrl : (x.rs ++ [ch]).length = r + 1 := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  have hz : c.inputsT.toList.length = 4096 := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
  refine ⟨D.pc, lines', σ', ?_⟩
  exact
    { lt := H.lt
      body := ⟨D.site.rsp.trans (of_eq c 0).symm, D.site.df, hsv, R'⟩
      rbx := (D.regs (.rbx, .kept .r13) (by simp [nextK])).trans H.r13
      rbp := (D.regs (.rbp, .kept .rbp) (by simp [nextK])).trans H.rbp
      sum := H.sum
      words := H.words.keep Y (by decide)
      slots := ⟨by
        rw [FW, of_eq]
        have e : (DVal.kept .rdi).eval c.dc st.data = sl := H.rdi
        rw [e] at w1; exact w1, Y.fw (by decide) H.kept.2.2.1, Y.fw (by decide) H.kept.2.2.2⟩
      rows := ⟨Y.fw (by decide) H.kept.1, Y.fw (by decide) H.kept.2.1, by
        rw [FW, of_eq]
        have e : (DVal.kept .r12).eval c.dc st.data = BitVec.ofNat 64 (2 ^ (c.nv - (r + 1))) := H.r12
        have hnw : NoWrap rwN (96 * 2 ^ (c.nv - (r + 1))) := (R.block_reg he m2).2.2.1
        unfold NoWrap at hnw
        rw [e, nat64 (by omega)] at w2; exact w2⟩
      old := ⟨Y.fw (by decide) H.old.1, Y.fw (by decide) H.old.2.1⟩
      done := rows_done hI hrw (fun w hw ↦ H.zero w hw) D
      inputs := Y.blk (b := (P.inP, 98304)) (by simp [StepPtrs.blocks]) (by rw [hz]) H.inputs
      pointAt := Y.blk (b := (P.ptP, 24 * c.nv)) (by simp [StepPtrs.blocks]) (by rw [hrl]; have := H.lt; show 24 * (r + 1) ≤ 24 * c.nv; omega) H.pointAt
      held := Y.held tabs_blocks H.held
      shape := H.shape
      drive := H.drive }

end

end

#guard_axioms NextHead.dispatch

end ProverX64V3Clmul.KeccakGkr.OpenFn
