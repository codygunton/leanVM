module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Iter
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Iter

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: the loop

- `tagB_at`: a tag cut is at its copy with `j`'s bound (`tagB`, `tagB2`), the edge without steps;
- `tag_leaf`: a tag walk's leaf to the head or 8125: the old count's store (`PAt.of_writes`), the
  next iteration's registers;
- `iter`: from the head after `j` words, the head after `j + 1` or, all `n` done, 8125 with
  `PAt` at `wrun … n`; the bounds panic (`.LBB520_1358`, `j = 13`) dead.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun wstep wrun_succ Paged)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

omit [Host] in
/-- **Sixteen less**, as the code adds `2^64 - 16`: no `2^64`-sized literal is evaluated. -/
theorem sub16_add (a : Nat) :
    BitVec.ofNat 64 (2 ^ 64 - 16) + BitVec.ofNat 64 (a + 16) = BitVec.ofNat 64 a := by
  have h16 : 16 ≤ 2 ^ 64 := Nat.le_of_ble_eq_true rfl
  have hz : BitVec.ofNat 64 (2 ^ 64) = 0#64 := BitVec.eq_of_toNat_eq (by simp)
  rw [BitVec.ofNat_add a 16, BitVec.add_comm (BitVec.ofNat 64 a), ← BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.sub_add_cancel h16, hz, BitVec.zero_add]

variable {cc : Fin 8} {base : Nat} {ws : List (K × K)} {j : Nat} {cp pp : BitVec 64}
  {hv : VecHdr} {w : List Nat × UInt64} {pl : Vector UInt64 4}

/-- **A tag walk's leaf to the head or 8125**: the old count stored at `2180 + 4 j`; `PAt`, the
temporary blocks' bytes and the loop's words kept; the next iteration's registers. -/
theorem tag_leaf {r : RC} (hrc : r.c = c) {TB : Cut2} (hrs : TB.rs = rs0 ++ [])
    {g : Nat → BitVec 64}
    {st st' : MachineState} {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k TB Q g st)
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T st.data) (BW : BumpW c cc cp pp hv j st.data.dmem)
    (hg : r.Gh g) {S : SState} (hm : Match (TB.envAt k g st.data) S st'.data)
    (hok : TagLeafOk j S = true) {cnt : Nat} (h90 : g 90 = BitVec.ofNat 64 cnt)
    (hcnt : cnt < 2 ^ 32)
    (h51 : g 51 = BitVec.ofNat 64 (4 * placedCells cc))
    (h54 : g 54 = hv.ptr + BitVec.ofNat 64 (16 * j))
    (h56 : g 56 = BitVec.ofNat 64 (16 * (placedCells cc - j))) (hjn : j < placedCells cc)
    (hr15m : reg r.m .r15 = reg st.data .r15) :
    PAt c la hk ks lanes σ1 h1 s tb1 hk' T st'.data ∧
      (∀ b ∈ T, ∀ p, InRange b.1 b.2 p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧
      BumpW c cc cp pp hv j st'.data.dmem ∧
      reg st'.data .rax = hv.ptr + BitVec.ofNat 64 (16 * (j + 1)) ∧
      reg st'.data .rcx = BitVec.ofNat 64 (16 * (placedCells cc - (j + 1))) ∧
      reg st'.data .r13 = BitVec.ofNat 64 (4 * (j + 1)) ∧
      reg st'.data .rbp = BitVec.ofNat 64 (4 * placedCells cc) ∧ reg st'.data .rbx = c.sa ∧
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 (2112 + 4 * (17 + j))) 4 cnt ∧
      ∀ o, 1792 ≤ o → o < 2800 → o < 2112 + 4 * (17 + j) ∨ 2116 + 4 * (17 + j) ≤ o →
        st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
          st.data.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  subst hrc
  simp only [TagLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwl, hrax⟩, hrcx⟩, hr13⟩, hrbp⟩, hrbx⟩, hrsp⟩, hr15⟩, hc4⟩ := hok
  obtain ⟨h0, h1', -, -, -⟩ := RC.env_gh (r := r) (k := k) (B := TB) (more := []) hrs hg
    (d := st.data)
  have hN := frame_nums M.hframe
  have hn3 := (placedCells_le cc).2
  have hsoJ := hm.sameOutside_within hA.wf hwl
  have hso := hsoJ.mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦
    show InLim (TB.envAt k g st.data) limG p by
      simp only [limJ, List.mem_singleton] at hq
      subst hq
      dsimp only at hb h1 h2
      exact ⟨(0, 2188, 2200), by simp [limG], b, sz, hb, by dsimp only; omega,
        by dsimp only; omega⟩
  have hk := hm.kept_ro hA.wf
  have hX : ∀ p, InLim (TB.envAt k g st.data) limG p → OwnW r.c T p := fun p hp ↦
    .inl (Unplaced.lim_fw h0 hN (by decide) hp)
  have hn23 := placedCells_le cc
  have hrsp' : rspOf st'.data = r.c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (TB.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]; exact BitVec.sub_add_cancel _ _
  have keepW : ∀ {o n v : Nat}, o + n ≤ 2800 →
      (limG.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1))) =
        true) →
      WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v →
      WordAt st'.data.dmem (r.c.R + BitVec.ofNat 64 o) n v := fun hon hoff h ↦
    word_off_lim h0 hN hso hon hoff h
  have hsegW : WordAt st'.data.dmem r.c.R 8 r.c.sa.toNat := by
    have := keepW (o := 0) (n := 8) (v := r.c.sa.toNat) (by decide) (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨M.of_writes hk hso hX hrsp' (hm.df.trans M.df) ?_ hsegW,
    fun b hb p hp ↦ hso p fun h ↦
      M.T_not_frame ⟨b, hb, hp⟩ (Unplaced.lim_fw h0 hN (by decide) h).1,
    ⟨⟨keepW (by decide) (by decide) BW.hdrs.cellsP, keepW (by decide) (by decide) BW.hdrs.cellsCap,
      keepW (by decide) (by decide) BW.hdrs.priorP, keepW (by decide) (by decide) BW.hdrs.priorCap⟩,
      keepW (by decide) (by decide) BW.capW, keepW (by decide) (by decide) BW.ptrW,
      keepW (by decide) (by decide) BW.addrW, keepW (by decide) (by decide) BW.leftW⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, fun o h1 h2 hoff ↦ hsoJ _ (Unplaced.lim_miss h0 hN h2 fun q hq ↦ ?_)⟩
  · exact ((hm.regs .r15 _ hr15).trans (hA.fixed.regs .r15)).trans hr15m
  · show st'.data.regs.get64 .rax = _
    rw [hm.regs .rax _ hrax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 54) = _
    rw [h54]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    ring
  · show st'.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 16)) (g 56) = _
    rw [h56]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    have e : 16 * (placedCells cc - j) = 16 * (placedCells cc - (j + 1)) + 16 := by omega
    rw [e, sub16_add]
  · show st'.data.regs.get64 .r13 = _
    rw [hm.regs .r13 _ hr13]
    rfl
  · show st'.data.regs.get64 .rbp = _
    rw [hm.regs .rbp _ hrbp]
    exact h51
  · show st'.data.regs.get64 .rbx = _
    rw [hm.regs .rbx _ hrbx]
    show (TB.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · refine Unplaced.leaf_word hm h0 (by omega) (fun b hb ↦ ?_) (v := .un .trunc .W32 (.var 90)) ?_
      (lt_of_lt_of_eq hcnt (by norm_num))
    · have := List.all_eq_true.1 hc4 b (List.mem_range.2 hb)
      rw [show 2112 + 4 * (17 + j) + 8 + b = 2188 + 4 * j + b by omega]
      exact beq_iff_eq.1 this
    · show (UnOp.apply .trunc .W32 (g 90)).toNat = _
      rw [h90, RowKit.trunc32 hcnt, toNat_ofNat_lt (by omega)]
  · simp only [limJ, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, by dsimp only; omega⟩

/-! ## An iteration -/

/-- **An iteration's end**: the head after `j + 1` words, or all `n` done at 8125 (`AtPut`), or a
stop entry. -/
@[expose] def IterGoal (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (cc : Fin 8) (base : Nat) (ws : List (K × K))
    (w : List Nat × UInt64) (pl : Vector UInt64 4) (s0 : SegMem GPow) (j : Nat) (hk' : VecHdr) (cp pp : BitVec 64) (hv : VecHdr) (st : MachineState) : Prop :=
  (j + 1 < placedCells cc ∧ st.pc = Host.addrOf (k + 7965) ∧ ∃ σ h tb,
      HeadW c la hk ks lanes cc base ws (putV w base s0 pl (j + 1)) (wrun base (wv ws) s0 (j + 1)) (j + 1) σ h tb hk' cp pp hv
        st.data) ∨
    (j + 1 = placedCells cc ∧ st.pc = Host.addrOf (k + 8125) ∧
      AtPut c la hk ks lanes cc (putV w base s0 pl (j + 1)) (wrun base (wv ws) s0 (j + 1)) st.data) ∨ ρ.Stp st

/-- **A tag walk's leaf to the head or 8125**, the iteration's end. -/
theorem tag_cont {s0 : SegMem GPow} {r : RC} (hrc : r.c = c) {TB : Cut2} (hrs : TB.rs = rs0 ++ [])
    {g : Nat → BitVec 64} {st st' : MachineState}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k TB Q g st)
    (M : PAt c la hk ks lanes σ1 h1 (wrun base (wv ws) s0 (j + 1)) tb1 hk' (tBlocks cc cp pp hv)
      st.data) (BW : BumpW c cc cp pp hv j st.data.dmem)
    (hcells : CellsW cc base cp st.data.dmem) (hwords : LimbsAt st.data.dmem hv.ptr ws)
    (hws : ws.length = placedCells cc) (hcap : placedCells cc ≤ hv.cap.toNat)
    (hroom : base + placedCells cc ≤ maxCells)
    (hg : r.Gh g) {S : SState} (hm : Match (TB.envAt k g st.data) S st'.data)
    (hok : TagLeafOk j S = true) (hwl : w.1.length = 17)
    (hrow : RowP c st.data.dmem (putV w base s0 pl j))
    (h90 : g 90 = BitVec.ofNat 64 (segCnt (wrun base (wv ws) s0 j) (base + j)))
    (hcnt : segCnt (wrun base (wv ws) s0 j) (base + j) < 2 ^ 32)
    (h51 : g 51 = BitVec.ofNat 64 (4 * placedCells cc))
    (h54 : g 54 = hv.ptr + BitVec.ofNat 64 (16 * j))
    (h56 : g 56 = BitVec.ofNat 64 (16 * (placedCells cc - j))) (hjn : j < placedCells cc)
    (hr15m : reg r.m .r15 = reg st.data .r15)
    (hpc : (j + 1 < placedCells cc ∧ st'.pc = Host.addrOf (k + 7965)) ∨
      (j + 1 = placedCells cc ∧ st'.pc = Host.addrOf (k + 8125))) :
    IterGoal ρ k c la hk ks lanes cc base ws w pl s0 j hk' cp pp hv st' := by
  have hn23 := placedCells_le cc
  obtain ⟨M3, kept, BW3, hrax, hrcx, hr13, hrbp, hrbx, hw3, hk3⟩ :=
    tag_leaf hrc hrs hA M BW hg hm hok h90 hcnt h51 h54 h56 hjn hr15m
  have hlen : (putV w base s0 pl j).cs.length = 17 + j := by
    show (w.1 ++ readCountsN _ _).length = _
    rw [List.length_append, Arith.readCountsN_length, List.length_map, List.length_range, hwl]
  have hrow3 : RowP c st'.data.dmem (putV w base s0 pl (j + 1)) := by
    refine ⟨?_, hrow.fillW.of_agree fun i hi ↦ ?_, fun i hi ↦
      (hrow.placedW i hi).of_agree fun t ht ↦ ?_⟩
    · show CntsW c st'.data.dmem (w.1 ++ readCountsN _ _)
      rw [Unplaced.writeCnts_succ (v := wv ws), ← List.append_assoc]
      exact hrow.cnts.snoc hlen hw3 fun o h1 h2 h3 ↦ hk3 o (by omega) (by omega) h3
    · rw [show (1792#64 : BitVec 64) = BitVec.ofNat 64 1792 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact hk3 _ (by omega) (by omega) (by omega)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk3 _ (by omega) (by omega) (by omega)
  have hcap2 : 2 ≤ hv.cap.toNat := by omega
  have hcpT : (cp, 16) ∈ tBlocks cc cp pp hv := List.mem_append_left _ List.mem_cons_self
  have hwT : (hv.ptr, 16 * hv.cap.toNat) ∈ tBlocks cc cp pp hv :=
    List.mem_append_right _ (by rw [block_eq hcap2]; exact List.mem_singleton_self _)
  have hcells' := cellsW_agree hcells (kept _ hcpT)
  have hwords' := limbsAt_agree hwords (by rw [hws]; omega) (kept _ hwT)
  rcases hpc with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
  · exact .inl ⟨hlt, hpc, σ1, h1, tb1, ⟨M3, BW3.hdrs, BW3.capW, BW3.ptrW, hcells', hwords', hws,
      hcap, hlt, hrax, hrcx, hr13, hrbp, hrbx, hroom, hrow3⟩⟩
  · exact .inr (.inl ⟨heq, hpc, σ1, h1, tb1, hk', cp, pp, hv, M3, BW3.hdrs, BW3.capW, BW3.ptrW,
      hrbx, hrow3⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
