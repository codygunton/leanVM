module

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
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun wstep wrun_succ Paged)

public section

variable [Host] {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} {m : MachineData}
  {cc : Fin 8} {base : Nat} {ws : List (K × K)} {cp pp : BitVec 64} {hv : VecHdr}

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
theorem iter (hp : Placed code k) (Cl : SegKeccakCallees c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P0 : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) {s0 : SegMem GPow}
    (hfit : CountsFit 1 s0) (hnb : s0.seg.nbump + 13 < 2 ^ 8) {j : Nat}
    (W : HeadW c la hk ks lanes cc base ws (wrun base (wv ws) s0 j) j σ1 h1 tb1 hk' cp pp hv m) :
    Eventually (step1 Host.exe) (IterGoal k c la hk ks lanes cc base ws s0 j hk' cp pp hv)
      ⟨m, Host.addrOf (k + 7965)⟩ := by
  set sj := wrun base (wv ws) s0 j with hsj
  have M := W.pat
  have hlt := W.lt
  have hlen := W.len
  have hn23 := placedCells_le cc
  have hroom := W.room
  have ht28 : base + j < 2 ^ 28 := by unfold maxCells at hroom; omega
  refine (head_run hp Cl W (paged_X sd rfl M.own)).bind fun st1 h ↦ ?_
  rcases h with ⟨g, hE⟩ | h
  swap
  · exact .done _ (Or.inr (Or.inr h))
  obtain ⟨σ2, h2, tb2, M1, kept1, BW1, r13, rbp, r12⟩ := exit_facts W hE
  have hst1 : st1 = ⟨st1.data, Host.addrOf (k + 8064)⟩ := by
    obtain ⟨d1, pc1⟩ := st1
    have := hE.pc
    simp only at this ⊢
    rw [this]; rfl
  rw [hst1]
  set r := rc c (sj.put (base + j) (wv ws j)) st1.data σ2 h2 tb2 with hr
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
  -- after a tag cut, the bounded copy's walk
  have after : ∀ {T0 TB : Cut2} {g' : Nat → BitVec 64} {st2 : MachineState},
      T0 = tagOf bDirty T0.i (loopRegs ++ [(.rbx, .ptr 1 0)]) bWords →
      TB = { T0 with bounds := [(.var 50, 3)] } → edgeOk2 [] T0 TB 3 T0.S [] = true →
      r.At k T0 (r.qTag (base + j)) g' st2 →
      KeepL (r.gE (xL (base + j) j (placedCells cc) cp pp hv)) g' →
      ∃ σ3 h3 tb3, At2 k r.m 8 r.O r.OutU TB (fun _ _ ↦ True) g' st2 ∧
        PAt c la hk ks lanes σ3 h3 (wrun base (wv ws) s0 (j + 1)) tb3 hk' (tBlocks cc cp pp hv)
          st2.data ∧ BumpW c cc cp pp hv j st2.data.dmem ∧ CellsW cc base cp st2.data.dmem ∧
        LimbsAt st2.data.dmem hv.ptr ws ∧ reg r.m .r15 = reg st2.data .r15 ∧ r.Gh g' := by
    intro T0 TB g' st2 hT0 hTB hok hT hK
    obtain ⟨h50, -⟩ := kx hK
    obtain ⟨σ3, h3, tb3, M2, kept2, BW2⟩ := tag_facts P0.toOpPre M1 (T0 := T0)
      (by rw [hT0]; rfl) (by rw [hT0]; rfl) (by rw [hT0]; rfl) (by rw [hT0]; rfl)
      (fun w hw ↦ by rw [hT0]; exact hw) hT hK ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ P0.frameW
    refine ⟨σ3, h3, tb3,
      tagB_at hTB hok (by rw [hT0]; exact Nat.le_refl 3) (by rw [hT0]; rfl) hT h50 (by omega),
      M2, BW2,
      cellsW_agree hcells (kept2 _ (List.mem_append_left _ List.mem_cons_self)),
      limbsAt_agree hwords (by rw [hlen]; have := W.cap; omega) (kept2 _ hwT),
      M1.r15.trans M2.r15.symm, hT.p.1⟩
  -- the tag walk's conditions
  have conds : ∀ {TB : Cut2} {g' : Nat → BitVec 64} {d : MachineData},
      g' 50 = BitVec.ofNat 64 j → g' 51 = BitVec.ofNat 64 (4 * placedCells cc) →
      (SBool.cmp .eq .W64 r13S (.lit 52)).eval (TB.envAt k g' d) = false ∧
      (SBool.cmp .eq .W64 (.var 51) r13N).eval (TB.envAt k g' d) =
        decide (placedCells cc = j + 1) := by
    intro TB g' d h50 h51
    have e13 := r13_eval (env := TB.envAt k g' d) h50
    refine ⟨?_, ?_⟩
    · show CmpOp.apply .eq .W64 (r13S.eval _) (BitVec.ofNat 64 52) = false
      rw [e13, ProverX64V3Clmul.Execute.SegWalk.Arith.Put.eq64 (by omega) (by decide)]
      simp only [decide_eq_false_iff_not]
      omega
    · show CmpOp.apply .eq .W64 (g' 51) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (r13S.eval _))
        = _
      rw [e13, h51]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add, ProverX64V3Clmul.Execute.SegWalk.Arith.Put.eq64 (by omega)
        (by omega)]
      simp only [decide_eq_decide]
      omega
  refine (to_tag B hp Cl.row.over Cl.row.pend hpagedB hA).bind fun st2 h ↦ ?_
  rcases h with ⟨g', hT, hK⟩ | ⟨g', hT, hK⟩ | h
  · obtain ⟨h50, h51, h54, h56⟩ := kx hK
    obtain ⟨σ3, h3, tb3, hB, M2, BW2, hc2, hw2, hr2, hg2⟩ := after rfl rfl ok_tagB.1 hT hK
    obtain ⟨e52, eN⟩ := conds (TB := { tagCut with bounds := [(.var 50, 3)] }) (d := st2.data)
      h50 h51
    refine hB.walk hp wG1 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · -- `j = 13`, the bounds panic: dead
      obtain ⟨-, hcd, -⟩ := hl
      exact absurd (hcd.1.symm.trans e52) (by decide)
    · obtain ⟨hm, hcd, hpc⟩ := hl
      have hN : placedCells cc = j + 1 := of_decide_eq_true (eN.symm.trans hcd.1)
      exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.1 h50 h51
        h54 h56 hlt hr2 (.inr ⟨hN.symm, hpc⟩))
    · obtain ⟨hm, hcd, hpc⟩ := hl
      have hN : ¬ placedCells cc = j + 1 := of_decide_eq_false (eN.symm.trans hcd.1)
      exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.1 h50 h51
        h54 h56 hlt hr2 (.inl ⟨by omega, hpc⟩))
  · obtain ⟨h50, h51, h54, h56⟩ := kx hK
    obtain ⟨σ3, h3, tb3, hB, M2, BW2, hc2, hw2, hr2, hg2⟩ := after rfl rfl ok_tagB.2 hT hK
    obtain ⟨e52, eN⟩ := conds (TB := { tagCut2 with bounds := [(.var 50, 3)] }) (d := st2.data)
      h50 h51
    refine hB.walk hp wG2 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, hcd, hpc⟩ := hl
      have hN : placedCells cc = j + 1 := of_decide_eq_true (eN.symm.trans hcd.1)
      exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.2 h50 h51
        h54 h56 hlt hr2 (.inr ⟨hN.symm, hpc⟩))
    · obtain ⟨hm, hcd, hpc⟩ := hl
      have hN : ¬ placedCells cc = j + 1 := of_decide_eq_false (eN.symm.trans hcd.1)
      exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.2 h50 h51
        h54 h56 hlt hr2 (.inl ⟨by omega, hpc⟩))
    · -- `j = 13`, the bounds panic: dead
      obtain ⟨-, hcd, -⟩ := hl
      exact absurd ((congrArg (fun b ↦ !b) e52).symm.trans ((snot_eval _).symm.trans hcd.1))
        (by decide)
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
theorem start_head (hp : Placed code k) (H : OpPre c) (Fr : Frame c la) {s : SegMem GPow}
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' (tBlocks cc cp pp hv) m)
    (hdrs : Hdrs c cc cp pp m.dmem) (hcells : CellsW cc base cp m.dmem)
    (hrbp : (reg m .rbp).toNat = placedCells cc) (hrbx : reg m .rbx = c.sa)
    (hvec : VecHdrAt m.dmem (c.R + 528#64) hv (placedCells cc))
    (hwords : LimbsAt m.dmem hv.ptr ws) (hlen : ws.length = placedCells cc)
    (hroom : base + placedCells cc ≤ maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7965) ∧
        HeadW c la hk ks lanes cc base ws s 0 σ1 h1 tb1 hk' cp pp hv st.data) ∨ AtStop st)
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
  obtain ⟨hwl, hrax, hrcx, hrbp', hr13, hrbx', hrsp, hr15, h168, h520⟩ := ok_S
  refine hA.walk hp wSt ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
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
      room := hroom }

/-! ## `PutSpec` -/

/-- **The placed write's put** (7929 to 8125, K10): `put_counted` of each cell with
`place_value`'s word, the bounds panic of `r[17 + j]` and the page table's bound dead. -/
theorem put_spec (hp : Placed code k) (Cl : SegKeccakCallees c.rt c.S) :
    PutSpec k c la hk ks := by
  intro mo tail b8 cap out x flags lanes cc base s m P0 sd _ hA
  obtain ⟨σ1, h1, tb1, hk', cp, pp, hv, M, hdrs, hcells, hrbp, hrbx, hvec, hwords, room,
    hroom⟩ := hA
  rw [putRun_placed]
  set s0 := (getRun (outs cc base) s).2 with hs0
  set ws := placedWords lanes cc base s with hws
  have hlen : ws.length = placedCells cc := placedWords_length lanes cc base s
  refine (start_head hp P0.toOpPre P0.frameW M hdrs hcells hrbp hrbx hvec hwords hlen
    hroom).bind fun st h ↦ ?_
  rcases h with ⟨hpc, W⟩ | h
  swap
  · exact .done _ (.inr h)
  refine PutEach.loop (n := placedCells cc)
    (fun j st ↦ st.pc = Host.addrOf (k + 7965) ∧ ∃ σ h tb,
      HeadW c la hk ks lanes cc base ws (wrun base (wv ws) s0 j) j σ h tb hk' cp pp hv st.data)
    (fun j _ st hj ↦ ?_) (fun st ⟨_, _, _, _, W⟩ ↦ absurd W.lt (Nat.lt_irrefl _))
    ⟨hpc, σ1, h1, tb1, W⟩
  obtain ⟨hpc, σ, h, tb, W⟩ := hj
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine (iter hp Cl P0 sd room.fit room.nbump W).mono fun st' h' ↦ ?_
  rcases h' with ⟨-, hpc', σ', h', tb', W'⟩ | ⟨heq, hpc', hput⟩ | hstop
  · exact .inl ⟨hpc', σ', h', tb', W'⟩
  · rw [heq] at hput
    exact .inr (.inl ⟨hpc', hput⟩)
  · exact .inr (.inr hstop)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.put_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
