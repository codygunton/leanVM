module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldLoop
public import ProverAsm.Runtime.X64.CallRule

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): its end

The arguments' map is freed (`2683` to `2695`, `end_free`; no block if it is hashbrown's static
    empty
table), then the cell the scan stopped at is compared with `held`'s end (`done_step`): short of it
    the
merge fails (`FailA`), else the deltas are next (`cDelta0`, `DeltaP`). `held_walk`: the whole check,
from `cHeld0`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Cell)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine segmentCount
  cellRange)

open ProverX64V3Clmul.Execute.SegRun (CellAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post)

open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame cellTableBlock)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

@[expose] public section

/-- At `cScanDone`: the map freed. -/
def DoneP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧ SeedsOk c p n j yp ∧
    WordAt m.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat ∧ HeldW c p n j yp m.dmem ∧
    StopQ c yp p n j g m.dmem

end

public section

/-! ## The block's size -/

/-- `x` rounded down to a multiple of `16`. -/
theorem and_neg16 (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551600).toNat = x.toNat / 16 * 16 := by
  have hc : ∀ i < 64, (BitVec.ofNat 64 18446744073709551600).getLsbD i = decide (4 ≤ i) := by decide
  have h : x &&& BitVec.ofNat 64 18446744073709551600 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hc i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h4 : i < 4
    · simp [h4, Nat.not_le.mpr h4]
    · simp [h4, hi, Nat.le_of_not_lt h4, Nat.add_sub_cancel' (Nat.le_of_not_lt h4)]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt
  omega

/-- The control bytes' offset less `48`: `40 (m + 1) - 48` for a table of `m + 1` buckets. -/
theorem eval_mapOff [Host] {E : Env} {m e : Nat} (h : E.vars 68 = BitVec.ofNat 64 m)
    (he : m + 1 = 2 ^ e) (h3 : 3 ≤ m) (hm : 40 * (m + 1) + m + 1 + 16 < 2 ^ 64) :
    (mapOffS.eval E).toNat = 40 * (m + 1) - 48 := by
  have hx : (Sym.bin .add .W64 (.bin .mul .W64 (.var 68) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.var 68) (.lit 8)) (.lit 4))).eval E =
      BitVec.ofNat 64 (40 * m) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have h1 : mapOffS.eval E =
      BitVec.ofNat 64 (40 * m) &&& BitVec.ofNat 64 18446744073709551600 := by
    rw [← hx]
    show BinOp.apply .and .W64 _ (BitVec.ofNat 64 18446744073709551600) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨r, hr⟩ : ∃ r, m + 1 = 2 * r := by
    cases e with
    | zero => omega
    | succ e => exact ⟨2 ^ e, by rw [he, Nat.pow_succ, Nat.mul_comm]⟩
  rw [h1, and_neg16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The block has bytes: the code's test for none (`K` is `-65`) fails. -/
theorem mapOff_sum {a : BitVec 64} {m K : Nat} (hK : K + 65 = 2 ^ 64)
    (ha : a.toNat = 40 * (m + 1) - 48) (h3 : 3 ≤ m) (hm : 40 * (m + 1) + m + 1 + 16 < 2 ^ 64) :
    a + BitVec.ofNat 64 m ≠ BitVec.ofNat 64 K := by
  have h2 : m < 2 ^ 64 := by omega
  have h4 : 40 * (m + 1) - 48 + m < K := by omega
  have h5 : K < 2 ^ 64 := by omega
  have hl : (a + BitVec.ofNat 64 m).toNat = 40 * (m + 1) - 48 + m := by
    rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt (Nat.lt_trans h4 h5)]
  intro h
  have h1 := hl.symm.trans (congrArg BitVec.toNat h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h5] at h1
  exact Nat.ne_of_lt h4 h1

/-- The block's address from the control bytes. -/
theorem mapOff_ptr {a : BitVec 64} {m : Nat} (ctrl : BitVec 64) (ha : a.toNat = 40 * (m + 1) - 48)
    (h3 : 3 ≤ m) (hm : 40 * (m + 1) + m + 1 + 16 < 2 ^ 64) :
    BitVec.ofNat 64 18446744073709551568 + (ctrl - a) = ctrl - BitVec.ofNat 64 (40 * (m + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, ha, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := ctrl.isLt
  omega

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-! ## Without a call -/

/-- `HeldW` where the frame's four words are the same. -/
theorem HeldW.agree {d d' : DataMem} (h : HeldW c p n j yp d)
    (hfr : ∀ u, (36 ≤ u ∧ u < 40) ∨ (160 ≤ u ∧ u < 164) ∨ (684 ≤ u ∧ u < 688) ∨ (944 ≤ u ∧ u < 948) →
      d'.get? (c.R + BitVec.ofNat 64 u) = d.get? (c.R + BitVec.ofNat 64 u)) :
    HeldW c p n j yp d' :=
  ⟨h.1.agree fun u hu ↦ hfr u (.inr (.inr hu)), fun s' gs g h1 h2 ↦
    ⟨WordAt.of_agree (h.2 s' gs g h1 h2).1 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfr (160 + i) (by omega),
      WordAt.of_agree (h.2 s' gs g h1 h2).2 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfr (36 + i) (by omega)⟩⟩

/-- **The map without a block**: nothing to free. -/
theorem EndP.done [ObPin] {m m' : MachineData} (h : EndP c s t yp p n j es' bl own tb lines g m)
    (h0 : g 68 = 0#64) (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df) :
    DoneP c s t yp p n j es' bl own tb lines g m' := by
  obtain ⟨⟨h50, hdf0, hok, hsd, h176, h936, hW, σ, ab, mb, ctrl, T, hH, hAE, hlo, hoff, hseed, hmb,
    -, g68, -⟩, hst⟩ := h
  have hT : T.mask = 0 := by
    rw [h0] at g68
    exact (ofNat64_inj (by norm_num) (wordAt8_lt hseed.1.mask) g68).symm
  obtain rfl : mb = [] := by
    rcases hmb with ⟨-, -, -, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  rw [List.append_nil] at hH hoff
  unfold DoneP SeedsP
  rw [hd, hdf]
  exact ⟨⟨h50, hdf0, hok, h176, σ, ab, hH, hAE, hlo, hW.1, hoff⟩, hsd, h936, hW, hst⟩

/-- A leaf of `cEndScan` without a call. -/
private theorem end_plain [ObPin] (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEndScan (EndP c s t yp p n j es' bl own tb
        lines)
      g st c.rel) (h0 : g 68 = 0#64) {S : SState} {st' : MachineState}
    (hm : Match (cEndScan.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + cScanDone.i))
    (hok : edgeOk2 [] cEndScan cScanDone 14 S Serial.writable = true) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cScanDone (DoneP c s t yp p n j es' bl own tb lines)
      g st' c.rel := by
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have h := win_next (B := cScanDone) (P' := DoneP c s t yp p n j es' bl own tb lines) hL hg hA hm
    (rest := []) (ro := []) (al := []) (bd := []) rfl rfl rfl rfl
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hpc
    (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) hok wEndScan_cov.1
    (by rw [hd]; exact hA.p.1.2.2.2.2.1) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (by rw [gOf_nil]; exact EndP.done hA.p h0 hd hm.df)
  rw [gOf_nil] at h
  exact h

/-! ## The free -/

/-- **A map with a block** at `cEndScan`: the block's size, as the code computes it. -/
private theorem end_blk [ObPin] {ctrl : BitVec 64} {T : RawTable Nat Cell} {σ : RtState}
    {ab mb : List Region} {d : DataMem} (hH : HeadB c s t yp p n j es' bl own (ab ++ mb) σ tb d)
    {mp : Nat → Option Cell} (hr : T.Rep ProverAsm.Model.Segments.foldHash mp)
    (hmb : (T.mask = 0 ∧ T.items = 0 ∧ ctrl = addrOf Args.emptyGroupLabel ∧ mb = []) ∨
      (3 ≤ T.mask ∧ mb = [cellTableBlock ctrl T.mask]))
    (g68 : g 68 = BitVec.ofNat 64 T.mask) (h0 : g 68 ≠ 0#64) (m : MachineData) :
    mb = [cellTableBlock ctrl T.mask] ∧
      (mapOffS.eval (cEndScan.envAt c.k g m)).toNat = 40 * (T.mask + 1) - 48 ∧ 3 ≤ T.mask ∧
        40 * (T.mask + 1) + T.mask + 1 + 16 < 2 ^ 64 := by
  rcases hmb with ⟨h1, -⟩ | ⟨h3, rfl⟩
  · exact absurd (by rw [g68, h1]) h0
  · have hb : cellTableBlock ctrl T.mask ∈ ab ++ [cellTableBlock ctrl T.mask] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨-, hnw, hb0, -⟩ := hH.sofar.apart.2.2 _
      (hH.sofar.live_of_lv (List.mem_append_left (bl ++ own) hb))
    have hsz : 40 * (T.mask + 1) + T.mask + 1 + 16 < 2 ^ 64 := by
      have h1 : (cellTableBlock ctrl T.mask).1.toNat ≠ 0 := fun h ↦
        hb0 (BitVec.eq_of_toNat_eq (h.trans rfl))
      have h2 : (cellTableBlock ctrl T.mask).1.toNat + (40 * (T.mask + 1) + T.mask + 1 + 16) ≤
          2 ^ 64 := hnw
      clear hnw hb0
      omega
    obtain ⟨e, he⟩ := hr.pow2
    exact ⟨rfl, eval_mapOff g68 he h3 hsz, h3, hsz⟩

/-- **The map's free, the call**: the block `ctrl` and `T` give leaves the function's, the rest of
the state stays (`HeadB.free`). -/
private theorem end_call [ObPin] (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEndScan (EndP c s t yp p n j es' bl own tb lines)
      g st c.rel) {σ : RtState} {ab : List Region} {ctrl : BitVec 64} {T : RawTable Nat Cell}
    (hH : HeadB c s t yp p n j es' bl own (ab ++ [cellTableBlock ctrl T.mask]) σ tb st.data.dmem)
    (hAE : AEnd c p (bnd n c.threads j) ab st.data.dmem)
    (hlo : LinesOffLv c.threads lines (ab ++ (bl ++ own)))
    (hoff : ∀ b ∈ ab ++ [cellTableBlock ctrl T.mask], ∀ q, InRange b.1 b.2 q → XbOff c tb q)
    (g67 : g 67 = ctrl)
    (ho : (mapOffS.eval (cEndScan.envAt c.k g st.data)).toNat = 40 * (T.mask + 1) - 48)
    (h3 : 3 ≤ T.mask) (hsz : 40 * (T.mask + 1) + T.mask + 1 + 16 < 2 ^ 64) {st1 : MachineState}
    (hm : Match (cEndScan.envAt c.k g st.data) wEndScan.S2 st1.data)
    (hpc : Stop.Ok (cEndScan.envAt c.k g st.data) c.k st1 (.call "free" 2695)) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cScanDone
      (DoneP c s t yp p n j es' bl own tb lines) g st2 c.rel) st1 := by
  obtain ⟨⟨h50, hdf0, hok, hsd, h176, h936, hW, -⟩, k, hi, h90, hk32, hhi, hst⟩ := id hA.p
  obtain ⟨hrspS, hrdiS⟩ := wEndScan_callRegs
  have hR0 : cEndScan.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    regions_of hg (rest := [outR]) rfl
  have hreg0 : (cEndScan.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR0]; rfl
  have hb0 : (cEndScan.envAt c.k g st.data).base 0 = c.R - 8#64 := Env.base_eq (n := 2456) hreg0
  -- the leaf writes the return address
  have hsoL := hm.sameOutside_within hA.wf wEndScan_withinC
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hfr1 : ∀ u, u < 2448 →
      st1.data.dmem.get? (c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (c.R + BitVec.ofNat 64 u) :=
    fun u hu ↦ hsoL _ (by
      rw [← frame_add c u]
      exact not_inLim hA.wf hreg0 (lo := 8) (hi := 2456) (by decide) (by decide) (by omega)
        (by omega))
  have hWr : ∀ q, InLim (cEndScan.envAt c.k g st.data) [(0, 0, 8)] q →
      scratch c.m0 (c.S + segRunFrame) q := fun q hq ↦ frameLim_scratch hH.sofar
    (show (cEndScan.envAt c.k g st.data).regions[0]? = _ from hreg0) (by decide) hq
  have hH1 := hH.keepFr hL hk1 hsoL hWr fun u hu _ _ _ _ ↦ hfr1 u hu
  have hso0 := hH.sofar
  have hso1 := hH1.sofar
  have hdf1 : st1.data.df = false := hm.df.trans hdf0
  have hbx : cellTableBlock ctrl T.mask ∈ ab ++ [cellTableBlock ctrl T.mask] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hb := List.mem_append_left (bl ++ own) hbx
  have hbσ := hso1.live_of_lv hb
  obtain ⟨hmB, hnwB, hB0, -, hposB, -⟩ := hso1.apart.2.2 _ hbσ
  -- RSP and RDI at the call
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show (cEndScan.envAt c.k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = (cellTableBlock ctrl T.mask).1 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdiS]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568) (BinOp.apply .sub .W64 (g 67)
      (mapOffS.eval (cEndScan.envAt c.k g st.data))) = ctrl - BitVec.ofNat 64 (40 * (T.mask + 1))
    rw [ProverX64V3Clmul.Trace.add_apply, sub_apply64, g67]
    exact mapOff_ptr ctrl ho h3 hsz
  have hPc : FreePre c.rt (c.S + WalkMem.walkFrame) σ (cellTableBlock ctrl T.mask).2 st1.data ∧
      CallRule st1.data :=
    ⟨freePre_live (hso1.rtPre_callee hrsp1) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi1]; exact hbσ) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi1]
      exact fun i hi hs ↦ (hso1.live_safe hbσ (ProverX64V3Clmul.Hints.inRange_off0 hi)).2
        (scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp1 hs)))), hso1.callRule hL hrsp1 hdf1⟩
  have h176a : WordAt st1.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
    h176.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr1 _ (by omega)
  -- the template's regions: data memory, neither the runtime's, on the callee's stack nor the block's
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (N : Nat),
      (cEndScan.envAt c.k g st.data).regions[r]? = some (b, N) →
      ∀ i < N, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b N hr i hi ↦ hk1 _ (hA.wf.mapped r b N hr i hi)
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have happ : ∀ (r : Nat) (b : BitVec 64) (N : Nat),
      (cEndScan.envAt c.k g st.data).regions[r]? = some (b, N) → ∀ i < N,
      ¬ (σ.own (b + BitVec.ofNat 64 i) ∨
        scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i) ∨
        InRange (cellTableBlock ctrl T.mask).1 (cellTableBlock ctrl T.mask).2
          (b + BitVec.ofNat 64 i)) := by
    intro r b N hr i hi h
    have hr' : (Top.baseRegions c ++ [(g 45, 584)])[r]? = some (b, N) := by rw [← hR0]; exact hr
    by_cases hwi : r ∈ wIdx
    · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt r hwi)] at hr'
      refine not_out_of_wIdx hwi hr' hi ?_
      rcases h with h | h | h
      · exact hso1.out_of_own h
      · exact hso1.out_of_calleeScratch hL hrsp1 h
      · exact hH1.out_xb hL hbx h
    · obtain ⟨h1, h2⟩ := cSteps_ro hL hso1 hH1.env.1 hg (hH1.out_live h176a) r b N
        (by rw [hRS]; exact hr') hwi i hi
      rcases h with h | h | h
      · exact h1 h
      · exact h2 (scratchRet_of_scratch (scratch_callee hrsp1 h))
      · by_cases hr13 : r < 13
        · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact hr13)] at hr'
          have hbm := List.mem_of_getElem? hr'
          exact not_inRange_of_apart' (apart_base hL hso1 hb hbσ hposB (hH1.wrs_xb hbx) _ hbm) hnwB
            (hL.noWrap _ hbm) h
            (ProverX64V3Clmul.Hints.inRange_off0 hi)
        · -- output `j`: in the outputs' block
          rw [List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length]
            at hr'
          have hr0 : r - 13 = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp hr').1
          rw [hr0] at hr'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (show some (g 45, 584) = some (b, N) from hr'))
          obtain ⟨_, gs, _, _, ob, _, -, -, hgj, -, -, -, -, hob, -, -, -, -, -, h176'⟩ := hH1.model
          have e45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176a.2.symm.trans h176'.2)
          have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
          refine hH1.streams_off hob _ ?_ h
          rw [e45]
          exact slot_in hj (by unfold outBytes; omega)
  refine (At2.call (B := cScanDone) (P' := DoneP c s t yp p n j es' bl own tb lines) (H' := NoH) hA
    hm hpc (hfree σ (cellTableBlock ctrl T.mask).2) hPc rfl (σ := []) (res := []) (resM := [])
    (p := 14) (lim := Serial.writable) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨
      InRange (cellTableBlock ctrl T.mask).1 (cellTableBlock ctrl T.mask).2 a ∨
        (st1.data.dmem.get? a).isNone) wEndScan_edges.2.2
    fun st2 ⟨⟨σ', hcase, hhole⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ by
      rw [gC_nil] at h
      exact h
  rw [gC_nil]
  rcases hcase with ⟨h0', -⟩ | ⟨-, hpost, hlive⟩
  · rw [hrdi1] at h0'
    exact absurd h0' hB0
  rw [hrdi1] at hpost hlive
  have hS : ∀ q, scratch st1.data (c.S + WalkMem.walkFrame) q → c.callStk q := fun q hq ↦
    c.callStk_of_scratchRet hrsp1 (scratchRet_of_scratch hq)
  have F : Frame c.rt σ σ' c.callStk
      (InRange (cellTableBlock ctrl T.mask).1 (cellTableBlock ctrl T.mask).2)
      (c.virt st1.data.dmem) (c.virt st2.data.dmem) :=
    (Frame.of_postRel hpost fun _ h ↦ h).mono hS fun _ hq ↦ hq
  have hH2 := hH1.free hL (hoff _ hbx) F hlive hhole
  have hfr2 : ∀ u, u < 2448 →
      st2.data.dmem.get? (c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (c.R + BitVec.ofNat 64 u) :=
    fun u hu ↦ (Sofar.free_frame (b := cellTableBlock ctrl T.mask) hso1 F hb hu).trans (hfr1 u hu)
  have hAE2 : AEnd c p (bnd n c.threads j) ab st2.data.dmem :=
    hAE.agree (fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfr2 _ (by omega))
      fun x ⟨r, hr, hin⟩ ↦ by
        have hsf := hso1.live_safe
          (hso1.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hr))) hin
        have hsf0 := hso0.live_safe
          (hso0.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hr))) hin
        have hpw := List.pairwise_append.mp hH1.objs.1.2
        exact (free_get_eq (b := cellTableBlock ctrl T.mask) F hsf.1.1 hsf.2
          (not_inRange_of_apart' ((List.pairwise_append.mp hpw.2.1).2.2 r hr _
            (List.mem_singleton_self _)) (hH1.objs.1.1 r (List.mem_append_right _
              (List.mem_append_left _ hr))) hnwB hin) hsf.1.2).trans
          (hsoL x fun h ↦ hsf0.2 (scratchRet_of_scratch (hWr x h)))
  have h176' : WordAt st2.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
    h176.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr2 _ (by omega)
  have hRr : cScanDone.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    regions_of hg (rest := [outR]) rfl
  have hb0' : (cScanDone.envAt c.k g st2.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cScanDone.regions g)[0]? = _ by rw [hRr]; rfl)
  have hb13' : (cScanDone.envAt c.k g st2.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cScanDone.regions g)[13]? = _ by rw [hRr]; rfl)
  have hW2 := hW.agree fun u _ ↦ hfr2 u (by omega)
  refine ⟨CallEff.of_rt_free hpost hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha))
      (fun _ ha ↦ hso1.lv_rel hL hb ha) hmapped happ,
    (fun q hq ↦ by cases hq), fresh2_none (by decide), fun q hq ↦ ?_, fun q hq ↦ ?_, fun a h ↦ ?_,
    ⟨h50, hdf2, hok, h176', σ', ab, hH2, hAE2, hlo, hW2.1,
      fun b hb ↦ hoff b (List.mem_append_left _ hb)⟩,
    hsd, h936.of_agree fun i hi ↦ ?_, hW2,
    k, hi, h90, hk32, hhi.of_agree fun i hi ↦ ?_, hst⟩
  · -- the alias: output `j` at the frame's word `176`
    obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (cScanDone.envAt c.k g st2.data).load 0 (176 + 8) 8 =
      (cScanDone.envAt c.k g st2.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0' h176', hb13', ProverX64V3Clmul.Trace.ofNat_toNat',
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    exact spill_ok hg hL (show (cScanDone.regions g)[0]? = _ by rw [hRr]; rfl)
      (show (cScanDone.regions g)[10]? = _ by rw [hRr]; rfl)
      (show (cScanDone.regions g)[11]? = _ by rw [hRr]; rfl) q hq'
  · rw [List.append_nil] at h
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wEndScan_cov.1
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr2 _ (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr2 _ (by omega)

/-- **The map's free** (`2683` to `2695`). -/
theorem end_free [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEndScan (EndP c s t yp p n j es' bl own tb
        lines)
      g st c.rel) {R : MachineState → Prop}
    (kD : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cScanDone
      (DoneP c s t yp p n j es' bl own tb lines) g st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨-, -, -, -, -, -, -, σ, ab, mb, ctrl, T, hH, hAE, hlo, hoff, hseed, hmb, g67, g68, -⟩, -⟩ :=
    id hA.p
  refine At2.walkB hp hA wEndScan ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the static empty table
    exact kD st' (end_plain hL hg hA ((cond_nz hc.1).mpr rfl) hm wEndScan_mem.1 hpc
        wEndScan_edges.1)
  · -- a block of no bytes: excluded
    have h0 : g 68 ≠ 0#64 := fun h ↦ absurd ((cond_nz hc.2.1).mp h) (by decide)
    obtain ⟨-, ho, h3, hsz⟩ := end_blk hH hseed.2 hmb g68 h0 st.data
    have e : (Sym.bin .add .W64 mapOffS (.var 68)).eval (cEndScan.envAt c.k g st.data) =
        BitVec.ofNat 64 18446744073709551551 := (cond_eqv hc.1).mpr rfl
    refine absurd ?_ (mapOff_sum (K := 18446744073709551551) (by norm_num) ho h3 hsz)
    rw [← g68, ← ProverX64V3Clmul.Trace.add_apply]
    exact e
  have h0 : g 68 ≠ 0#64 := fun h ↦ absurd ((cond_nz hc.2.1).mp h) (by decide)
  obtain ⟨rfl, ho, h3, hsz⟩ := end_blk hH hseed.2 hmb g68 h0 st.data
  exact (end_call hL hfree hg hA hH hAE hlo hoff g67 ho h3 hsz hm hpc).bind kD

/-! ## The outcome -/

/-- At `cFailA` (`4339`): the held cells are not the arguments. -/
@[expose] def HFailP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧ ¬ HeldOk c p n j yp

/-- **`cFailA` with a held cell that is not the argument is `FailA`**: the merge's fourth check. -/
theorem held_failA [ObPin] (hL : Layout c)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
      (HFailP c s t yp p n j es' bl own tb lines) g st c.rel) :
    ∃ (σ : RtState) (ab : List Region), FailA c s t yp p n j es' bl own ab σ tb st := by
  obtain ⟨⟨-, hdf, -, -, σ, ab, hB, hAE, -, -, hoff⟩, hno⟩ := hA.p
  refine ⟨σ, ab, failA_of hL hA hdf hB hAE hoff fun s1 gs1 _ g1 hrs hgj _ _ hc ↦
    hno fun s2 gs2 g2 hrs2 hg2 hl k hk ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hgj.symm.trans hg2)
  by_contra hne
  have h2 := hc.2.1
  rw [hl] at h2
  refine absurd ?_ (Bool.eq_false_iff.mp h2)
  show (cellRange g1.2.1.next.1 g1.2.1.next.2).any _ = true
  exact List.any_eq_true.mpr ⟨k, hk, bne_iff_ne.mpr hne⟩

/-- **The scan's outcome** (`2695`): a failure (`kA`), or the deltas next (`kD`). -/
theorem done_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cScanDone
      (DoneP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (kA : ∀ (σ : RtState) (ab : List Region) (st' : MachineState),
      FailA c s t yp p n j es' bl own ab σ tb st' → Eventually (step1 Host.exe) R st')
    (kD : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0 (DeltaP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, hsd, h936, hW, k, hi, h90, hk32, hhi, hst⟩ := id hA.p
  obtain ⟨-, -, -, h176, σ, ab, hH, -⟩ := id hS
  have hb0 : (cScanDone.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cScanDone.regions g)[0]? = _ by
      rw [regions_of hg (rest := [outR]) rfl]
      rfl)
  have hhl : (Sym.load 0 44 4).eval (cScanDone.envAt c.k g st.data) = BitVec.ofNat 64 hi :=
    load_of hb0 (by
      rw [show c.R - 8#64 + BitVec.ofNat 64 44 = c.R + BitVec.ofNat 64 36 from frame_add c 36]
      exact hhi)
  have hlo : ∀ {v : Nat}, v < 2 ^ 32 → low .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := fun hv ↦
      by
    apply BitVec.eq_of_toNat_eq
    simp only [toNat_low, BitVec.toNat_ofNat, Width.bits]
    omega
  have hcd : (SBool.cmp .ult .W32 (.var 90) (.load 0 44 4)).eval (cScanDone.envAt c.k g st.data) =
      decide (k < hi) := by
    show CmpOp.apply .ult .W32 (g 90) ((Sym.load 0 44 4).eval (cScanDone.envAt c.k g st.data)) = _
    rw [h90, hhl, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.ult32 (hlo hk32)
      (hlo (wordAt4_lt hhi)) hk32 (wordAt4_lt hhi)]
  refine At2.walkB hp hA wScanDone ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- short of the end: the failure
    have h1 := hcd.symm.trans hc.1
    rw [decide_eq_true_eq] at h1
    have hno : ¬ HeldOk c p n j yp := hst.elim (fun h ↦ absurd h.1 (Nat.not_le.mpr h1)) (·.2)
    obtain ⟨σ1, ab1, h⟩ := held_failA hL (plain_next (B := cFailA)
      (P' := HFailP c s t yp p n j es' bl own tb lines) hL hg hA hm wScanDone_mem rfl rfl rfl rfl
          hpc
      wScanDone_edges.1 wScanDone_cov.1 hS fun hdm hdf ↦ ⟨hS.move rfl rfl hdm hdf, hno⟩)
    exact kA σ1 ab1 st' h
  · -- the end reached: the deltas
    have h1 := hcd.symm.trans hc.1
    rw [decide_eq_false_iff_not] at h1
    have hok : HeldOk c p n j yp := hst.elim (·.2) fun h ↦ absurd h.1 h1
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf wScanDone_mem
    obtain ⟨ctrl, T, F⟩ := hH.overF h176
    have w54 := out_word hg hA (rest := []) rfl (o := 408) (v := 54) (by decide)
    have e54 : g 54 = ctrl := BitVec.eq_of_toNat_eq (w54.2.symm.trans F.tab.ctrlW.2)
    have e46 : gOf [(46, .var 54)] (cScanDone.envAt c.k g st.data) 46 = ctrl := e54
    have hb14 : (cDelta0.envAt c.k (gOf [(46, .var 54)] (cScanDone.envAt c.k g st.data))
        st'.data).base 14 = ctrl := (Env.base_eq (n := 16) (show (cDelta0.regions
          (gOf [(46, .var 54)] (cScanDone.envAt c.k g st.data)))[14]? = _ from rfl)).trans e46
    refine kD _ st' (hg.of_gOf (σ := [(46, .var 54)]) (env := cScanDone.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (win_next (B := cDelta0) hL hg hA hm (rest := [(46, 16)]) (ro :=
          [14])
      (al := [(ovC, 14, 0)]) (bd := [alignFact 14 16]) rfl rfl rfl rfl (by decide) (by decide) hpc
      (by decide) wScanDone_edges.2 wScanDone_cov.2 (by rw [hdm]; exact h176) (fun q hq ↦ ?_)
      (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨hS.move rfl rfl hdm hm.df, hsd, hok, by rw [hdm]; exact h936, by rw [hdm]; exact hW, ?_⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st'.data.dmem (g 45)
        (gOf [(46, .var 54)] (cScanDone.envAt c.k g st.data) 46) 16
      rw [e46, hdm]
      have h := hH.winGroup hL hKR h176 (a := 408) F.tab hH.strOff.2.2 (G := 0) (.inl rfl)
      rwa [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl] at h
    · obtain rfl := List.mem_singleton.mp hq
      show g 54 = _ + BitVec.ofInt 64 0
      rw [hb14, e54]
      exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hq
      exact align16 (by rw [hb14]; exact F.tab.align)
    · show WordAt st'.data.dmem (g 45 + BitVec.ofNat 64 408) 8
        (gOf [(46, .var 54)] (cScanDone.envAt c.k g st.data) 46).toNat
      rw [e46, hdm]
      exact F.tab.ctrlW

/-- **The merge's check of the next segment's first frame** (`2528` to `2698` or `4339`): the run
stops (`hR`: an allocation failure in `Prediction::args`), fails (`kA`), or the deltas are next with
the check passed (`kD`, `HeldOk`). -/
theorem held_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c)
    (hargs : ArgsSpec c.rt (c.S + WalkMem.walkFrame - argsFrame))
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHeld0
      (HeldP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (hR : ∀ st', AllocAbort st' → R st')
    (kA : ∀ (σ : RtState) (ab : List Region) (st' : MachineState),
      FailA c s t yp p n j es' bl own ab σ tb st' → Eventually (step1 Host.exe) R st')
    (kD : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0 (DeltaP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  by_cases hl : j + 1 = segmentCount n c.threads
  · exact held0_last hp hL hKR hg hl hA kD
  · exact held0_args hp hL hargs hg hl hA hR fun g1 st1 hg1 h1 ↦
      held_scan hp hL hg1 hl h1 fun g2 st2 hg2 h2 ↦
        end_free hp hL hfree hg2 h2 fun st3 h3 ↦ done_step hp hL hKR hg2 h3 kA kD

end

#guard_axioms held_walk

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
