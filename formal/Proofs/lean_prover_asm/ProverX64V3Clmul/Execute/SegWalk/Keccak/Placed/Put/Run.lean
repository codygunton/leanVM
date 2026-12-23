module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Loop
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop
import ProverAsm.Heavy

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
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0)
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
  · exact .done _ (.inr (.inr h))
  obtain ⟨σ2, h2, tb2, M1, kept1, BW1, r13, rbp, r12⟩ := exit_facts W hE
  set r := rc c (sj.put (base + j) (wv ws j)) st1.data σ2 h2 tb2 with hr
  have Loc : r.Loc := loc_of P0.toOpPre P0.frameW M1
  have B : r.BLoc (base + j) :=
    ⟨Loc, by unfold maxCells at hroom ⊢; omega, Unplaced.fit_next hfit j (wv ws j), by
      show (sj.put (base + j) (wv ws j)).seg.nbump + 1 < 2 ^ 8
      rw [ProverAsm.Model.Segments.SegMem.put_nbump, hsj, Unplaced.wrun_nbump]
      omega⟩
  have hA := bump_at (k := k) Loc rfl hlt (by omega) BW1 r13 rbp r12
  have hpagedB : r.s.own (base + j) = true → (base + j) / pageCells < r.c.n := fun h ↦
    paged sd ((ProverAsm.Model.Segments.SegMem.put_own _ _ _).trans M.own) h
  have hr15m := M1.r15
  have kx : ∀ {g' : Nat → BitVec 64}, KeepL (r.gE (xL (base + j) j (placedCells cc) cp pp hv)) g' →
      g' 50 = BitVec.ofNat 64 j ∧ g' 51 = BitVec.ofNat 64 (4 * placedCells cc) ∧
      g' 54 = hv.ptr + BitVec.ofNat 64 (16 * j) ∧
      g' 56 = BitVec.ofNat 64 (16 * (placedCells cc - j)) := fun hK ↦
    ⟨hK 50 (by decide), hK 51 (by decide), hK 54 (by decide), hK 56 (by decide)⟩
  have hcells := cellsW_agree W.cells
    (M.mapped _ (mem_L_of_T (la := la) (hk' := hk') (List.mem_append_left _ List.mem_cons_self))).2.1
    (kept1 _ (List.mem_append_left _ List.mem_cons_self))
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
    refine ⟨σ3, h3, tb3, tagB_at hTB hok (by rw [hT0]; decide) hT h50 (by omega), M2, BW2,
      cellsW_agree hcells
        (M1.mapped _ (mem_L_of_T (la := la) (hk' := hk')
          (List.mem_append_left _ List.mem_cons_self))).2.1
        (kept2 _ (List.mem_append_left _ List.mem_cons_self)),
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
    obtain ⟨e52, eN⟩ := conds (TB := tagB) (d := st2.data) h50 h51
    refine hB.walk hp wG1 ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩ <;>
      obtain ⟨hm, hcd, hpc⟩ := hl <;> change CondsOk _ _ at hcd <;>
      simp only [CondsOk, AllOf, e52, eN, decide_eq_true_eq, decide_eq_false_iff_not,
        and_true] at hcd
    · exact absurd hcd (by simp)
    · exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.1 h50 h51
        h54 h56 hlt hr2 (.inr ⟨hcd.1.symm, hpc⟩))
    · exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.1 h50 h51
        h54 h56 hlt hr2 (.inl ⟨by omega, hpc⟩))
  · obtain ⟨h50, h51, h54, h56⟩ := kx hK
    obtain ⟨σ3, h3, tb3, hB, M2, BW2, hc2, hw2, hr2, hg2⟩ := after rfl rfl ok_tagB.2 hT hK
    obtain ⟨e52, eN⟩ := conds (TB := tagB2) (d := st2.data) h50 h51
    refine hB.walk hp wG2 ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩ <;>
      obtain ⟨hm, hcd, hpc⟩ := hl <;> change CondsOk _ _ at hcd <;>
      simp only [CondsOk, AllOf, snot_eval, e52, eN, decide_eq_true_eq, decide_eq_false_iff_not,
        Bool.not_false, and_true] at hcd
    · exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.2 h50 h51
        h54 h56 hlt hr2 (.inr ⟨hcd.symm, hpc⟩))
    · exact .done _ (tag_cont rfl rfl hB M2 BW2 hc2 hw2 hlen W.cap hroom hg2 hm ok_G.2 h50 h51
        h54 h56 hlt hr2 (.inl ⟨by omega, hpc⟩))
    · exact absurd hcd (by simp)
  · exact .done _ (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
