module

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
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun wstep wrun_succ Paged)

public section

variable [Host] {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

omit [Host] in
theorem snot_eval [Kraken.Labels] {env : Env} (b : SBool) :
    (SBool.not b).eval env = !(b.eval env) := rfl

/-- **A tag cut is at its copy with `j`'s bound**: the edge without steps. -/
theorem tagB_at {r : RC} {T0 TB : Cut2} (hTB : TB = { T0 with bounds := [(.var 50, 3)] })
    (hok : edgeOk2 [] T0 TB 3 T0.S [] = true) (hlen : T0.rs.length ≤ 3) (hal : T0.aliases = [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k T0 Q g st) {j : Nat} (h50 : g 50 = BitVec.ofNat 64 j) (hj : j < 3) :
    At2 k r.m 8 r.O r.OutU TB (fun _ _ ↦ True) g st := by
  subst hTB
  have hg : gOf [] (T0.envAt k g st.data) = g := funext fun _ ↦ rfl
  have := hA.next (B := { T0 with bounds := [(.var 50, 3)] }) (σ := []) (p := 3) (lim := [])
    (P' := fun _ _ ↦ True) (H' := r.OutU) hA.m hA.pc hok (fresh2_none hlen) (by
      intro q hq
      exact absurd (show q ∈ T0.aliases from hq) (by rw [hal]; simp)) (by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hg]
      show (g 50).toNat < 3
      rw [h50, toNat_ofNat_lt (by omega)]
      exact hj) (fun a ha ↦ by
      rw [hg]
      rcases ha with ha | ha
      · exact .inl (by rw [List.append_nil] at ha; exact ha)
      · exact .inr ha) trivial
  rwa [hg] at this

omit [Host] in
/-- **Sixteen less**, as the code adds `2^64 - 16`: no `2^64`-sized literal is evaluated. -/
theorem sub16_add (a : Nat) :
    BitVec.ofNat 64 (2 ^ 64 - 16) + BitVec.ofNat 64 (a + 16) = BitVec.ofNat 64 a := by
  have h16 : 16 ≤ 2 ^ 64 := Nat.le_of_ble_eq_true rfl
  have hz : BitVec.ofNat 64 (2 ^ 64) = 0#64 := BitVec.eq_of_toNat_eq (by simp)
  rw [BitVec.ofNat_add a 16, BitVec.add_comm (BitVec.ofNat 64 a), ← BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.sub_add_cancel h16, hz, BitVec.zero_add]

variable {cc : Fin 8} {base : Nat} {ws : List (K × K)} {j : Nat} {cp pp : BitVec 64}
  {hv : VecHdr}

/-- **A tag walk's leaf to the head or 8125**: the old count stored at `2180 + 4 j`; `PAt`, the
temporary blocks' bytes and the loop's words kept; the next iteration's registers. -/
theorem tag_leaf {r : RC} (hrc : r.c = c) {TB : Cut2} (hrs : TB.rs = rs0 ++ [])
    {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k r.m 8 r.O r.OutU TB (fun _ _ ↦ True) g st)
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T st.data) (BW : BumpW c cc cp pp hv j st.data.dmem)
    (hg : r.Gh g) {S : SState} (hm : Match (TB.envAt k g st.data) S st'.data)
    (hok : TagLeafOk S = true) (h50 : g 50 = BitVec.ofNat 64 j)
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
      reg st'.data .rbp = BitVec.ofNat 64 (4 * placedCells cc) ∧ reg st'.data .rbx = c.sa := by
  subst hrc
  simp only [TagLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hwl, hrax⟩, hrcx⟩, hr13⟩, hrbp⟩, hrbx⟩, hrsp⟩, hr15⟩ := hok
  obtain ⟨h0, h1', -, -, -⟩ := RC.env_gh (r := r) (k := k) (B := TB) (more := []) hrs hg
    (d := st.data)
  have hN := frame_nums M.hframe
  have hso := hm.sameOutside_within hA.wf hwl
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
    ?_, ?_⟩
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
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (r13S.eval (TB.envAt k g st.data)) = _
    rw [r13_eval (show (TB.envAt k g st.data).vars 50 = BitVec.ofNat 64 j from h50)]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    ring
  · show st'.data.regs.get64 .rbp = _
    rw [hm.regs .rbp _ hrbp]
    exact h51
  · show st'.data.regs.get64 .rbx = _
    rw [hm.regs .rbx _ hrbx]
    show (TB.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]


/-! ## An iteration -/

/-- **An iteration's end**: the head after `j + 1` words, or all `n` done at 8125 (`AtPut`), or a
stop entry. -/
@[expose] def IterGoal (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (cc : Fin 8) (base : Nat) (ws : List (K × K)) (s0 : SegMem GPow)
    (j : Nat) (hk' : VecHdr) (cp pp : BitVec 64) (hv : VecHdr) (st : MachineState) : Prop :=
  (j + 1 < placedCells cc ∧ st.pc = Host.addrOf (k + 7965) ∧ ∃ σ h tb,
      HeadW c la hk ks lanes cc base ws (wrun base (wv ws) s0 (j + 1)) (j + 1) σ h tb hk' cp pp hv
        st.data) ∨
    (j + 1 = placedCells cc ∧ st.pc = Host.addrOf (k + 8125) ∧
      AtPut c la hk ks lanes cc (wrun base (wv ws) s0 (j + 1)) st.data) ∨ AtStop st

/-- **A tag walk's leaf to the head or 8125**, the iteration's end. -/
theorem tag_cont {s0 : SegMem GPow} {r : RC} (hrc : r.c = c) {TB : Cut2} (hrs : TB.rs = rs0 ++ [])
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k r.m 8 r.O r.OutU TB (fun _ _ ↦ True) g st)
    (M : PAt c la hk ks lanes σ1 h1 (wrun base (wv ws) s0 (j + 1)) tb1 hk' (tBlocks cc cp pp hv)
      st.data) (BW : BumpW c cc cp pp hv j st.data.dmem)
    (hcells : CellsW cc base cp st.data.dmem) (hwords : LimbsAt st.data.dmem hv.ptr ws)
    (hws : ws.length = placedCells cc) (hcap : placedCells cc ≤ hv.cap.toNat)
    (hroom : base + placedCells cc ≤ maxCells)
    (hg : r.Gh g) {S : SState} (hm : Match (TB.envAt k g st.data) S st'.data)
    (hok : TagLeafOk S = true) (h50 : g 50 = BitVec.ofNat 64 j)
    (h51 : g 51 = BitVec.ofNat 64 (4 * placedCells cc))
    (h54 : g 54 = hv.ptr + BitVec.ofNat 64 (16 * j))
    (h56 : g 56 = BitVec.ofNat 64 (16 * (placedCells cc - j))) (hjn : j < placedCells cc)
    (hr15m : reg r.m .r15 = reg st.data .r15)
    (hpc : (j + 1 < placedCells cc ∧ st'.pc = Host.addrOf (k + 7965)) ∨
      (j + 1 = placedCells cc ∧ st'.pc = Host.addrOf (k + 8125))) :
    IterGoal k c la hk ks lanes cc base ws s0 j hk' cp pp hv st' := by
  have hn23 := placedCells_le cc
  obtain ⟨M3, kept, BW3, hrax, hrcx, hr13, hrbp, hrbx⟩ :=
    tag_leaf hrc hrs hA M BW hg hm hok h50 h51 h54 h56 hjn hr15m
  have hcap2 : 2 ≤ hv.cap.toNat := by omega
  have hcpT : (cp, 16) ∈ tBlocks cc cp pp hv := List.mem_append_left _ List.mem_cons_self
  have hwT : (hv.ptr, 16 * hv.cap.toNat) ∈ tBlocks cc cp pp hv :=
    List.mem_append_right _ (by rw [block_eq hcap2]; exact List.mem_singleton_self _)
  have hcells' := cellsW_agree hcells (kept _ hcpT)
  have hwords' := limbsAt_agree hwords (by rw [hws]; omega) (kept _ hwT)
  rcases hpc with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
  · exact .inl ⟨hlt, hpc, σ1, h1, tb1, ⟨M3, BW3.hdrs, BW3.capW, BW3.ptrW, hcells', hwords', hws,
      hcap, hlt, hrax, hrcx, hr13, hrbp, hrbx, hroom⟩⟩
  · exact .inr (.inl ⟨heq, hpc, σ1, h1, tb1, hk', cp, pp, hv, M3, BW3.hdrs, BW3.capW, BW3.ptrW,
      hrbx⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
