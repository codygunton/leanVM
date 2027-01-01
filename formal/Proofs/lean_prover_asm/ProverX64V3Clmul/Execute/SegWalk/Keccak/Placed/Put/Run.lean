module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Loop
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop
import ProverAsm.Heavy
import ProverAsm.Runtime.LibcWitness.Pool

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: `PutSpec`

- `paged`: the own cells lie in the pages (`Side.ownPaged`), so the page table's bounds checks
  (`.LBB520_1690`) are dead;
- `iter`: an iteration, from the head after `j` words: `put` (`head_run`), `bump` (`to_tag`), the
  tag walk (`tag_cont`), the bounds panic of `r[17 + j]` (`.LBB520_1358`, `j = 13`) dead;
- `start_head`: from 7929 (`AtPlaced`) to the head with `j = 0`, `n = 0` dead;
- `put_spec`: `PutSpec`, the `n` iterations (`PutEach.loop`), the model's put `putRun_placed`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 tagOf)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun wstep wrun_succ Paged)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} {m : MachineData}
  {cc : Fin 8} {base : Nat} {ws : List (K × K)} {cp pp : BitVec 64} {hv : VecHdr}
  {w : List Nat × UInt64} {pl : Vector UInt64 4}

omit [Host] in
/-- **The own cells lie in the pages**, for a machine with the entry's own ranges. -/
theorem paged (sd : Side c) {s : SegMem GPow} (hown : s.seg.own = c.s.seg.own) {t : Nat}
    (ht : s.own t = true) : t / pageCells < c.n := by
  have h := sd.ownPaged t (by
    rw [own_iff, hown] at ht
    simp only [segOwn, ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.blt_eq]
    exact ht)
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
  exact h

omit [Host] in
/-- `Paged` of a piece over the head's machine. -/
theorem paged_X (sd : Side c) {X : PCtx} (hn : X.d.n = c.n) (hown : X.d.s.seg.own = c.s.seg.own) :
    Paged X := fun h ↦ by
  have := paged sd hown (s := X.d.s) (t := X.t) ((own_iff _ _).2 h)
  rw [hn]; exact this

/-- **An iteration**: from the head after `j` words, the head after `j + 1` or, all done, 8125. -/
theorem iter (hp : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P0 : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) {s0 : SegMem GPow}
    (hfit : CountsFit 1 s0) (hnb : s0.seg.nbump + 13 < 2 ^ 8) (hrm : SegWalk.Room ρ s0 1 4) {j : Nat}
    (W : HeadW c la hk ks lanes cc base ws (putV w base s0 pl j) (wrun base (wv ws) s0 j) j σ1 h1
      tb1 hk' cp pp hv m) (hwl : w.1.length = 17) :
    Eventually ρ.tr (IterGoal ρ k c la hk ks lanes cc base ws w pl s0 j hk' cp pp hv)
      ⟨m, Host.addrOf (k + 7965)⟩ := by
  set sj := wrun base (wv ws) s0 j with hsj
  have M := W.pat
  have hlt := W.lt
  have hlen := W.len
  have hn23 := placedCells_le cc
  have hroom := W.room
  have ht28 : base + j < 2 ^ 28 := by unfold maxCells at hroom; omega
  have hrj : SegWalk.Room ρ sj 1 1 :=
    (hrm.mono le_rfl (by omega : 1 + j ≤ 4)).uses (n := 1) (k := 0) (r := 1) (j := j) (wrun_uses s0 _ (by omega))
  refine (head_run (M.under hp P0.readsOff hrj) Cl W (paged_X sd rfl M.own)).bindR fun st1 h ↦ ?_
  rcases h with ⟨g, hE⟩ | h
  swap
  · exact .done _ (Or.inr (Or.inr h))
  obtain ⟨σ2, h2, tb2, M1, kept1, BW1, r13, rbp, r12, hrow1⟩ := exit_facts W hE
  have hst1 : st1 = ⟨st1.data, Host.addrOf (k + 8064)⟩ := by
    obtain ⟨d1, pc1⟩ := st1
    have := hE.pc
    simp only at this ⊢
    rw [this]; rfl
  rw [hst1]
  set r := rc c (sj.put (base + j) (wv ws j)) st1.data σ2 h2 tb2 with hr
  have hU : Under ρ k r.ctx := M1.under hp P0.readsOff
    ((hrm.mono le_rfl (by omega : 1 + j ≤ 4)).uses (n := 1) (k := 0) (r := 1) (j := j) (wput_uses s0 _ (by omega) _))
  have Loc : r.Loc := loc_of P0.toOpPre P0.frameW M1
  have B : r.BLoc (base + j) :=
    ⟨Loc, by unfold maxCells at hroom ⊢; omega, Unplaced.fit_next hfit j (wv ws j), by
      show (sj.put (base + j) (wv ws j)).seg.nbump + 1 < 2 ^ 8
      rw [ProverAsm.Model.Segments.SegMem.put_nbump, hsj, Unplaced.wrun_nbump]
      omega⟩
  have hA := bump_at (k := k) Loc rfl hlt BW1 r13 rbp r12
  have hpagedB : r.s.own (base + j) = true → (base + j) / pageCells < r.c.n := fun h ↦
    paged sd ((ProverAsm.Model.Segments.SegMem.put_own _ _ _).trans M.own) h
  have hr15m := M1.r15
  have kx : ∀ {g' : Nat → BitVec 64}, KeepL (r.gE (xL (base + j) j (placedCells cc) cp pp hv)) g' →
      g' 50 = BitVec.ofNat 64 j ∧ g' 51 = BitVec.ofNat 64 (4 * placedCells cc) ∧
      g' 54 = hv.ptr + BitVec.ofNat 64 (16 * j) ∧
      g' 56 = BitVec.ofNat 64 (16 * (placedCells cc - j)) := fun hK ↦
    ⟨hK 50 (by decide), hK 51 (by decide), hK 54 (by decide), hK 56 (by decide)⟩
  have hcells := cellsW_agree W.cells (kept1 _ (List.mem_append_left _ List.mem_cons_self))
  have hcap2 : 2 ≤ hv.cap.toNat := by have := W.cap; omega
  have hwT : (hv.ptr, 16 * hv.cap.toNat) ∈ tBlocks cc cp pp hv :=
    List.mem_append_right _ (by rw [block_eq hcap2]; exact List.mem_singleton_self _)
  have hwords := limbsAt_agree W.words (by rw [hlen]; have := W.cap; omega) (kept1 _ hwT)
  -- the cell's count before the bump
  have hfitj := Unplaced.fit_next (base := base) (v := wv ws) hfit j (wv ws j)
  have hcntE : segCnt r.s (base + j) = segCnt sj (base + j) :=
    ProverAsm.Model.Segments.SegMem.put_count _ _ _ _
  have hcnt : segCnt sj (base + j) < 2 ^ 32 := by
    rw [← hcntE]
    exact Nat.lt_of_succ_lt hfitj
  -- after a tag cut, its walk with R13 the literal `4 j`
  have fin : ∀ {T0 : Cut2} {g' : Nat → BitVec 64} {st2 : MachineState},
      T0 = tagOf bDirty T0.i (loopRegs ++ [(.rbx, .ptr 1 0), (.r14, .var 90)]) bWords →
      tagChk j (run code jt [head.i, 8125, 10687] T0.i (tagJ T0 j)) = true →
      r.At k T0 (r.qTag (base + j)) g' st2 →
      KeepL (r.gE (xL (base + j) j (placedCells cc) cp pp hv)) g' →
      Eventually ρ.tr (IterGoal ρ k c la hk ks lanes cc base ws w pl s0 j hk' cp pp hv)
        st2 := by
    intro T0 g' st2 hT0 hx hT hK
    obtain ⟨h50, h51, h54, h56⟩ := kx hK
    have hrs : T0.rs = RowKit.rs0 ++ [] := by rw [hT0]; rfl
    obtain ⟨σ3, h3, tb3, M2, kept2, BW2, hHi⟩ := tag_facts P0.toOpPre M1 (T0 := T0) hrs
      (by rw [hT0]; rfl) (by rw [hT0]; rfl) (by rw [hT0]; rfl)
      (fun w hw ↦ by rw [hT0]; exact hw) hT hK ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ P0.frameW
    have hc2 := cellsW_agree hcells (kept2 _ (List.mem_append_left _ List.mem_cons_self))
    have hw2 := limbsAt_agree hwords (by rw [hlen]; have := W.cap; omega) (kept2 _ hwT)
    have hrow2 := hrow1.agree hHi
    have h90 : g' 90 = BitVec.ofNat 64 (segCnt sj (base + j)) := by
      rw [← hcntE]
      exact hT.p.2.2.1.2
    have hr13T : st2.data.regs.get64 .r13 = r13S.eval (T0.envAt k g' st2.data) :=
      hT.m.regs .r13 r13S (by rw [hT0]; rfl)
    have hm0 : Match (T0.envAt k g' st2.data) (tagJ T0 j) st2.data :=
      Reads.Match.setReg_same hT.m .r13 (u := .lit (4 * j)) (by
        rw [hr13T, r13_eval (show (T0.envAt k g' st2.data).vars 50 = BitVec.ofNat 64 j from h50)]
        rfl)
    generalize hrun : run code jt [head.i, 8125, 10687] T0.i (tagJ T0 j) = res at hx
    obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, res = some [l0, l1] := by
      match res, hx with
      | some [l0, l1], _ => exact ⟨l0, l1, rfl⟩
      | none, hx => exact absurd hx (by simp [tagChk])
      | some [], hx => exact absurd hx (by simp [tagChk])
      | some [_], hx => exact absurd hx (by simp [tagChk])
      | some (_ :: _ :: _ :: _), hx => exact absurd hx (by simp [tagChk])
    simp only [tagChk, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨⟨⟨⟨hc0, hstop0⟩, hok0⟩, hc1⟩, hstop1⟩, hok1⟩ := hx
    have eL : (lastB j).eval (T0.envAt k g' st2.data) = decide (placedCells cc = j + 1) := by
      show CmpOp.apply .eq .W64 (g' 51) (BitVec.ofNat 64 (4 * (j + 1))) = _
      rw [h51, ProverX64V3Clmul.Execute.SegWalk.Arith.Put.eq64 (by omega) (by omega)]
      simp only [decide_eq_decide]
      omega
    have hr2 : reg r.m .r15 = reg st2.data .r15 := M1.r15.trans M2.r15.symm
    refine hU.walk_then hrun hT.wf (hT.cut0 hU.ok hU.hin hrs (by rw [hT0]; exact RowKit.ro2_mkCut)) ⟨by show Stop.RetOk _ k l0.stop; rw [hstop0]; trivial,
      by show Stop.RetOk _ k l1.stop; rw [hstop1]; trivial, trivial⟩ hT.pc hm0
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, hcd, hpc⟩ := hl
      rw [hstop0] at hpc
      change CondsOk _ l0.conds at hcd
      rw [hc0] at hcd
      have hN : placedCells cc = j + 1 := of_decide_eq_true (eL.symm.trans hcd.1)
      exact .done _ (tag_cont rfl hrs hT M2 BW2 hc2 hw2 hlen W.cap hroom hT.p.1 hm hok0 hwl hrow2
        h90 hcnt h51 h54 h56 hlt hr2 (.inr ⟨hN.symm, hpc⟩))
    · obtain ⟨hm, hcd, hpc⟩ := hl
      rw [hstop1] at hpc
      change CondsOk _ l1.conds at hcd
      rw [hc1] at hcd
      have hN : ¬ placedCells cc = j + 1 := of_decide_eq_false (eL.symm.trans hcd.1)
      exact .done _ (tag_cont rfl hrs hT M2 BW2 hc2 hw2 hlen W.cap hroom hT.p.1 hm hok1 hwl hrow2
        h90 hcnt h51 h54 h56 hlt hr2 (.inl ⟨by omega, hpc⟩))
  have hG := List.all_eq_true.1 ok_G j (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true] at hG
  refine (to_tag B hU Cl.over Cl.pend hpagedB hA).bindR fun st2 h ↦ ?_
  rcases h with ⟨g', hT, hK⟩ | ⟨g', hT, hK⟩ | h
  · exact fin rfl hG.1 hT hK
  · exact fin rfl hG.2 hT hK
  · exact .done _ (Or.inr (Or.inr h))

/-! ## The start -/

omit [Host] in
/-- **A shift left by a literal** of a small `n`, as `n · 2^s`. -/
theorem shl_ofNat [Kraken.Labels] {env : Env} {i n s : Nat} (h : env.vars i = BitVec.ofNat 64 n)
    (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    (Sym.bin .shl .W64 (.var i) (.lit s)).eval env = BitVec.ofNat 64 (n * 2 ^ s) := by
  show BinOp.apply .shl .W64 (env.vars i) (BitVec.ofNat 64 s) = _
  rw [h]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- **From 7929 to the loop's head with `j = 0`**: `place_value`'s capacity and pointer copied to
`512` and `160`; `n = 0` to 8125 is dead (`n ≥ 2`). -/
theorem start_head (hp : KOn ρ k c la) (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block WalkMem.lanesBytes)) (H : OpPre c) (Fr : Frame c la) {s : SegMem GPow}
    (hrm : SegWalk.Room ρ s 1 1)
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' (tBlocks cc cp pp hv) m)
    (hdrs : Hdrs c cc cp pp m.dmem) (hcells : CellsW cc base cp m.dmem)
    (hrbp : (reg m .rbp).toNat = placedCells cc) (hrbx : reg m .rbx = c.sa)
    (hvec : VecHdrAt m.dmem (c.R + 528#64) hv (placedCells cc))
    (hwords : LimbsAt m.dmem hv.ptr ws) (hlen : ws.length = placedCells cc)
    (hroom : base + placedCells cc ≤ maxCells) (hrw : RowW c m.dmem w)
    (hpl : ∀ i (hi : i < 4), WordAt m.dmem (c.R + BitVec.ofNat 64 (552 + 8 * i)) 8 pl[i].toNat) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 7965) ∧
        HeadW c la hk ks lanes cc base ws (putV w base s pl 0) s 0 σ1 h1 tb1 hk' cp pp hv st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 7929)⟩ := by
  set r := rc c s m σ1 h1 tb1 with hr
  have P : r.Loc := loc_of H Fr M
  have hn23 := placedCells_le cc
  set x := xL 0 0 (placedCells cc) cp pp hv with hx
  have hg := RowKit.RC.gE_gh P x
  obtain ⟨b0, b1, -⟩ := RowKit.RC.base_gh (k := k) (B := startR) (more := []) rfl hg (d := m)
  have e52 : r.gE x 52 = cp := rfl
  have e57 : r.gE x 57 = hv.ptr := rfl
  have e58 : r.gE x 58 = hv.cap := rfl
  have e59 : r.gE x 59 = pp := rfl
  have e61 : r.gE x 61 = BitVec.ofNat 64 (placedCells cc) := rfl
  have hn64 : (BitVec.ofNat 64 (placedCells cc)).toNat = placedCells cc := toNat_ofNat_lt (by omega)
  obtain ⟨vcap, vptr, vlen, vle⟩ := hvec
  have vptr' : WordAt m.dmem (c.R + BitVec.ofNat 64 536) 8 hv.ptr.toNat := by
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at vptr
  have vlen' : WordAt m.dmem (c.R + BitVec.ofNat 64 544) 8 (placedCells cc) := by
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at vlen
  have hA : r.At k startR (fun _ _ ↦ True) (r.gE x) ⟨m, Host.addrOf (k + 7929)⟩ := by
    refine RowKit.RC.entry_at P (D := []) (i := 7929) (ret := 0) x (fun p hp ↦ ?_)
      (fun w hw i hi ↦ ?_) trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show reg m .rbp = r.gE x 61
        rw [e61]
        exact BitVec.eq_of_toNat_eq (by rw [hrbp, hn64])
      · show reg m .rbx = (startR.envAt k (r.gE x) m).base 1 + BitVec.ofInt 64 0
        rw [b1, hrbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · change m.dmem.get? ((startR.envAt k (r.gE x) m).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (startR.envAt k (r.gE x) m)) i)
      simp only [startWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
      · exact known_of_wordAt (FrameAddress.frameW vcap)
          (by show (r.gE x 58).toNat = _; rw [e58]) i hi
      · exact known_of_wordAt (FrameAddress.frameW vptr')
          (by show (r.gE x 57).toNat = _; rw [e57]) i hi
      · exact known_of_wordAt (FrameAddress.frameW vlen')
          (by show (r.gE x 61).toNat = _; rw [e61, hn64]) i hi
      · exact known_of_wordAt (FrameAddress.frameW hdrs.cellsCap) rfl i hi
      · exact known_of_wordAt (FrameAddress.frameW hdrs.priorP)
          (by show (r.gE x 59).toNat = _; rw [e59]) i hi
      · exact known_of_wordAt (FrameAddress.frameW hdrs.priorCap)
          (by show (r.gE x 61).toNat = _; rw [e61, hn64]) i hi
      · exact known_of_wordAt (FrameAddress.frameW hdrs.cellsP)
          (by show (r.gE x 52).toNat = _; rw [e52]) i hi
  set E := startR.envAt k (r.gE x) m with hE
  obtain ⟨hwl, hrax, hrcx, hrbp', hr13, hrbx', hrsp, hr15, h168, h520, h2088⟩ := ok_S
  have hU : Under ρ k r.ctx := M.under hp hR hrm
  refine hU.walk hA (hA.cut0 hU.ok hU.hin rfl RowKit.ro2_mkCut) wSt ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- `n = 0`: dead
    obtain ⟨-, hcd, -⟩ := hl
    change CondsOk E _ at hcd
    have e61E : E.vars 61 = BitVec.ofNat 64 (placedCells cc) := e61
    have hne : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 61) (.var 61)) (.lit 0)).eval E =
        false := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 61) (E.vars 61))
        (BitVec.ofNat 64 0) = _
      rw [e61E]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
      rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Put.eq64 (by omega) (by decide)]
      simp only [decide_eq_false_iff_not]
      omega
    simp [CondsOk, AllOf, hne] at hcd
  · obtain ⟨hm, -, hpc⟩ := hl
    obtain ⟨h0, -⟩ := RowKit.RC.env_gh (r := r) (k := k) (B := startR) (more := []) rfl hg
      (d := m)
    have hN := frame_nums M.hframe
    have hso := hm.sameOutside_within hA.wf hwl
    have hkd := hm.kept_ro hA.wf
    have hX : ∀ p, InLim E limS p → OwnW c (tBlocks cc cp pp hv) p := fun p hp ↦
      .inl (Unplaced.lim_fw h0 hN (by decide) hp)
    have hrsp' : rspOf st'.data = c.R := by
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp]
      show E.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq h0]; exact BitVec.sub_add_cancel _ _
    have keepW : ∀ {o n v : Nat}, o + n ≤ 2800 →
        (limS.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1))) =
          true) →
        WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
        WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) n v := fun hon hoff h ↦
      word_off_lim h0 hN hso hon hoff h
    have hsegW : WordAt st'.data.dmem c.R 8 c.sa.toNat := by
      have := keepW (o := 0) (n := 8) (v := c.sa.toNat) (by decide) (by decide)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have kept : ∀ b ∈ tBlocks cc cp pp hv, ∀ p, InRange b.1 b.2 p →
        st'.data.dmem.get? p = m.dmem.get? p := fun b hb p hp ↦ hso p fun h ↦
      M.T_not_frame ⟨b, hb, hp⟩ (Unplaced.lim_fw h0 hN (by decide) h).1
    have hu : ∀ {y : BitVec 64}, y.toNat % 256 ^ 8 = y.toNat := fun {y} ↦
      Nat.mod_eq_of_lt (lt_of_lt_of_eq y.isLt (by norm_num))
    have hcapW : WordAt st'.data.dmem (c.R + 512#64) 8 hv.cap.toNat := by
      have := ProverAsm.Runtime.LibcWitness.wordAt_of_write hm h0 (o := 512 + 8) (n := 8)
        (by decide) (fun i hi ↦ h520 i hi) (x := hv.cap.toNat)
        (by show (r.gE x 58).toNat % 256 ^ 8 = _; rw [e58]; exact hu)
      rwa [unframe] at this
    have hptrW : WordAt st'.data.dmem (c.R + 160#64) 8 hv.ptr.toNat := by
      have := ProverAsm.Runtime.LibcWitness.wordAt_of_write hm h0 (o := 160 + 8) (n := 8)
        (by decide) (fun i hi ↦ h168 i hi) (x := hv.ptr.toNat)
        (by show (r.gE x 57).toNat % 256 ^ 8 = _; rw [e57]; exact hu)
      rwa [unframe] at this
    have hcap2 : 2 ≤ hv.cap.toNat := by omega
    have hcpT : (cp, 16) ∈ tBlocks cc cp pp hv := List.mem_append_left _ List.mem_cons_self
    have hwT : (hv.ptr, 16 * hv.cap.toNat) ∈ tBlocks cc cp pp hv :=
      List.mem_append_right _ (by rw [block_eq hcap2]; exact List.mem_singleton_self _)
    have e61' : E.vars 61 = BitVec.ofNat 64 (placedCells cc) := e61
    refine .done _ (.inl ⟨hpc, ?_⟩)
    exact {
      pat := M.of_writes hkd hso hX hrsp' (hm.df.trans M.df)
        ((hm.regs .r15 _ hr15).trans (hA.fixed.regs .r15)) hsegW
      hdrs := ⟨keepW (by decide) (by decide) hdrs.cellsP,
        keepW (by decide) (by decide) hdrs.cellsCap, keepW (by decide) (by decide) hdrs.priorP,
        keepW (by decide) (by decide) hdrs.priorCap⟩
      capW := hcapW
      ptrW := hptrW
      cells := cellsW_agree hcells (kept _ hcpT)
      words := limbsAt_agree hwords (by rw [hlen]; omega) (kept _ hwT)
      len := hlen
      cap := vle
      lt := by omega
      rax := by
        show st'.data.regs.get64 .rax = _
        rw [hm.regs .rax _ hrax]
        show r.gE x 57 = _
        rw [e57, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rcx := by
        show st'.data.regs.get64 .rcx = _
        rw [hm.regs .rcx _ hrcx, shl_ofNat e61' (by decide), Nat.sub_zero]
        congr 1
        ring
      r13 := by
        show st'.data.regs.get64 .r13 = _
        rw [hm.regs .r13 _ hr13]
        rfl
      rbp := by
        show st'.data.regs.get64 .rbp = _
        rw [hm.regs .rbp _ hrbp', shl_ofNat e61' (by decide)]
        congr 1
        ring
      rbx := by
        show st'.data.regs.get64 .rbx = _
        rw [hm.regs .rbx _ hrbx']
        show E.base 1 + BitVec.ofInt 64 0 = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      room := hroom
      rowP := by
        have kO : ∀ o, (1792 ≤ o ∧ o < 1800) ∨ (2112 ≤ o ∧ o < 2232) →
            st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
              m.dmem.get? (c.R + BitVec.ofNat 64 o) := fun o ho ↦
          hso _ (Unplaced.lim_miss h0 hN (by omega) fun q hq ↦ by
            simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩)
        refine ⟨?_, hrw.fill.of_agree fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · show CntsW c st'.data.dmem (w.1 ++ readCountsN [] _)
          rw [readCountsN, List.append_nil]
          exact hrw.cnts.agree fun o h1 h2 ↦ kO o (.inr ⟨h1, h2⟩)
        · rw [show (1792#64 : BitVec 64) = BitVec.ofNat 64 1792 from rfl, BitVec.add_assoc,
            ← BitVec.ofNat_add]
          exact kO _ (.inl ⟨by omega, by omega⟩)
        · have hw := hpl i hi
          have hld : (Sym.load 0 (560 + 8 * i) 8).eval E = BitVec.ofNat 64 pl[i].toNat :=
            ProverX64V3Clmul.Execute.SegWalk.Arith.Put.load_word (Env.base_eq h0) (by
              have := FrameAddress.frameW hw
              rwa [show 552 + 8 * i + 8 = 560 + 8 * i by omega] at this)
          exact Unplaced.leaf_word hm h0 (by omega) (v := .load 0 (560 + 8 * i) 8)
            (fun b hb ↦ by
              rw [show 2080 + 8 * i + 8 + b = 2088 + 8 * i + b by omega]
              exact h2088 i hi b hb)
            (by rw [hld]; exact FrameAddress.toNat_ofNat_of_wordAt hw le_rfl) (UInt64.toNat_lt _) }

/-! ## `PutSpec` -/

/-- **Before the first counted write** (7965): `place_value`'s words `ws` at RAX, the machine `s0` after the prior words' reads. -/
@[expose] def PutAt (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) (lanes : KeccakState) (cc : Fin 8) (base : Nat) (w : List Nat × UInt64)
    (s : SegMem GPow) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7965) ∧ ∃ σ h tb hk' cp pp hv,
    HeadW c la hk ks lanes cc base (placedWords lanes cc base s) (putV w base (getRun (outs cc base) s).2 (placedFills cc base s) j)
      (wrun base (wv (placedWords lanes cc base s)) (getRun (outs cc base) s).2 j) j σ h tb hk' cp pp hv st.data

/-- **The put's start** (7929 to 7965). -/
theorem put_start (hp : KOn ρ k c la) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {s : SegMem GPow}
    (P0 : Pre c mo tail b8 cap out x flags la hk ks) (hA : AtPlaced c la hk ks lanes cc base w s m) (hrm : SegWalk.Room ρ (getRun (outs cc base) s).2 1 4) :
    Eventually ρ.tr (fun st ↦ PutAt k c la hk ks lanes cc base w s 0 st ∨ ρ.Stp st) ⟨m, Host.addrOf (k + 7929)⟩ := by
  obtain ⟨σ1, h1, tb1, hk', cp, pp, hv, M, hdrs, hcells, hrbp, hrbx, hvec, hwords, room,
    hroom, hrw, hpl⟩ := hA
  exact (start_head hp P0.readsOff P0.toOpPre P0.frameW (hrm.mono le_rfl (by decide)) M hdrs hcells hrbp hrbx hvec hwords (placedWords_length lanes cc base s)
    hroom hrw hpl).monoR fun st h ↦ h.imp_left fun ⟨hpc, W⟩ ↦ ⟨hpc, σ1, h1, tb1, hk', cp, pp, hv, W⟩

/-- **The put from the loop's head** (7965 to 8125): the bounds panic of `r[17 + j]` and the page table's bound dead. -/
theorem put_loop (hp : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {s : SegMem GPow}
    (P0 : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (room : Placed.Room (getRun (outs cc base) s).2) (hwl : w.1.length = 17)
    (hrm : SegWalk.Room ρ (getRun (outs cc base) s).2 1 4) {st : MachineState} (hH : PutAt k c la hk ks lanes cc base w s 0 st) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 8125) ∧
          AtPut c la hk ks lanes cc
            (putV w base (getRun (outs cc base) s).2 (placedFills cc base s) (placedCells cc))
            (putRun ((outs cc base).zip (placedWords lanes cc base s)) (getRun (outs cc base) s).2)
            st.data) ∨ ρ.Stp st) st := by
  obtain ⟨hpc, σ1, h1, tb1, hk', cp, pp, hv, W⟩ := hH
  rw [putRun_placed]
  set s0 := (getRun (outs cc base) s).2 with hs0
  set ws := placedWords lanes cc base s with hws
  refine PutEach.loop (n := placedCells cc)
    (fun j st ↦ st.pc = Host.addrOf (k + 7965) ∧ ∃ σ h tb,
      HeadW c la hk ks lanes cc base ws (putV w base s0 (placedFills cc base s) j)
        (wrun base (wv ws) s0 j) j σ h tb hk' cp pp hv st.data)
    (fun j _ st hj ↦ ?_) (fun st ⟨_, _, _, _, W⟩ ↦ absurd W.lt (Nat.lt_irrefl _))
    ⟨hpc, σ1, h1, tb1, W⟩
  obtain ⟨hpc, σ, h, tb, W⟩ := hj
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine (iter hp Cl P0 sd room.fit room.nbump hrm W hwl).monoR fun st' h' ↦ ?_
  rcases h' with ⟨-, hpc', σ', h', tb', W'⟩ | ⟨heq, hpc', hput⟩ | hstop
  · exact .inl ⟨hpc', σ', h', tb', W'⟩
  · rw [heq] at hput
    exact .inr (.inl ⟨hpc', hput⟩)
  · exact .inr (.inr hstop)

/-- **The placed write's put** (7929 to 8125, K10): `put_counted` of each cell with
`place_value`'s word. -/
theorem put_spec (hp : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) :
    PutSpec ρ k c la hk ks := fun _ _ _ _ _ _ _ _ _ _ _ _ _ P0 sd _ hA hrm ↦ by
  have room := hA.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
  have hrw := hA.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1
  exact (put_start hp P0 hA hrm).bindR fun st h ↦ h.elim (put_loop hp Cl P0 sd room hrw.len hrm) fun h ↦ .done _ (.inr h)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.put_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
