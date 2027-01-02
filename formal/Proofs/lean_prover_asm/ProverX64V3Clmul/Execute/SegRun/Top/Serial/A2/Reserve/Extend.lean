module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnsureStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabCell
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.MemPost
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Kit
public import ProverX64V3Clmul.Execute.WalkMem.CallHoleOf
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `GPow::grow_to(reach)` (x86-64): 1867 to 1873

- `MemExtendAbort`, `MemExtendHoleSpec`: `GPow::extend` as a call on the `Mem` (`MemExtendSpec`), its only stop a failed
  allocation, the second with the hole left alone;
  `memExtendHole_of_holed`: from the contracts at the runtimes that also own bytes of the hole;
- `LeftP`: `segments::run`'s precondition at a cut, the function's frame and blocks as at the start;
- `extend_step`: the g-power table covers `reach`, or an allocation fails.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints

/-- **`GPow::extend(&mut self.g, upto)`** (`MemExtendSpec`), stopping at a failed allocation only. -/
@[expose] public def MemExtendAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! gpowExtendLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      x.g.strides.size ≤ (reg m .rsi).toNat / ProverAsm.Model.Hints.stride ∧
      (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gGrow (reg m .rsi).toNat) (fun _ ↦ False) []
      (fun _ _ ↦ True) m m')

/-- **`MemExtendAbort`**, the hole left alone. -/
@[expose] public def MemExtendHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! gpowExtendLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      x.g.strides.size ≤ (reg m .rsi).toNat / ProverAsm.Model.Hints.stride ∧
      (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gGrow (reg m .rsi).toNat) (fun _ ↦ False) []
      (fun _ _ ↦ True) m m' ∧ HoleKept m m')

/-- **`GPow::extend` leaves the hole alone**, from its contract at the runtimes that also own bytes of the hole. -/
public theorem memExtendHole_of_holed [Host] {rt : Runtime} {S : Nat}
    (h : ∀ H, (∀ p, H p → InHole p) → MemExtendAbort (rt.holed H) S) : MemExtendHoleSpec rt S := by
  intro σ hm x tb ma m ⟨P, h1, h2, h3⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb ma m
    ⟨P.holed hH, h1, h2, h3⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦ ⟨hpc, hsp, ?_⟩
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨hr, holeKept_of_unmapped hH'⟩

end ProverX64V3Clmul.Execute.WalkMem

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow stride maxIndex)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (ret_leaf memCall_eff MemRc)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (ult64)

@[expose] public section

/-- **At a cut after a change of the objects**: the start's ghosts `gS`, and `segments::run`'s precondition at `y`, no byte
of the frame or of the blocks `own` changed since `dS`. -/
def LeftP [Host] (c : Ctx) (gS : Nat → BitVec 64) (own : List Region) (es : List ProverAsm.Model.Trace.Emit) (dS : DataMem)
    (y : WalkState GPow) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  GSame a2Fx gS g ∧ g 280 = gS 280 ∧ m.df = false ∧ ∃ σ bl tb, MemLeft c σ own bl tb y es dS m.dmem

end

public section

variable [Host] {c : Ctx} {gS g : Nat → BitVec 64} {own : List Region} {es : List ProverAsm.Model.Trace.Emit}
  {dS : DataMem} {y : WalkState GPow} {st : MachineState} {R : MachineState → Prop} {it : BitVec 64}

omit [Host] in
/-- `wRz`'s call leaf with the return address `4363`, and the call's registers. -/
theorem ok_Rz_4363 :
    callOk2 [] [] [] (rz.withRet 4363) ex 13 wRz.S0 [(0, 0, 2400)] [(3, 0, 768)] [] = true ∧
    ((rz.withRet 4363).dirty ++ [(0, 0, 2400)] ++ [(3, 0, 768)]).all (covered [] (exOf [] []) (rz.withRet 4363) ex) = true ∧
    wRz.S0.reg .rsp = some (.ptr 0 0) ∧ wRz.S0.reg .rdi = some (.ptr 3 48) ∧ wRz.S0.reg .rsi = some (.var 204) ∧
    writesWithin wRz.S0 [(0, 0, 8)] = true ∧ stFree none rz.S = true ∧ stFree none ex.S = true ∧
    edgeOk2 [] (rz.withRet 4363) ready 13 wRz.S1 [] = true ∧
    ((rz.withRet 4363).dirty ++ []).all (covered [] [] (rz.withRet 4363) ready) = true := by
  decide +kernel

/-- A leaf at 1873. -/
theorem to_ready (hL : Layout c) (hg0 : BaseG c it gS) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel)
    (hp : LeftP c gS own es dS y g st.data) {S : SState} {st1 : MachineState}
    (hm1 : Match (A.envAt c.k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (c.k + ready.i))
    (hok : edgeOk2 [] A ready 13 S [] = true) (hcv : (A.dirty ++ []).all (covered [] [] A ready) = true) :
    At2 c.k c.m0 frameSize (Out c) NoH ready (LeftP c gS own es dS y) g st1 c.rel := by
  obtain ⟨hgs, h280, hdf, σ, bl, tb, hM⟩ := hp
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes hok))
  have hg : BaseG c it g := Merge.baseG_of_low hg0 fun j hj ↦ hgs j (by
    unfold a2Fx
    simp only [Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq]
    omega)
  have hB : ∀ r < 13, (ready.envAt c.k g st1.data).regions[r]? = (Top.baseRegions c)[r]? := fun r hr ↦
    base_get (X := (⟨c, it, gS, tb, bl, own, σ, dS⟩ : Px a2Fx)) hg (ws := []) rfl hr
  refine hA.next_out (B := ready) (P' := LeftP c gS own es dS y) (H' := NoH) hm1 hpc hok (fresh2_none (Nat.le_refl _))
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ ?_) (fun a h ↦ ?_)
    ⟨hgs, h280, hm1.df.trans hdf, σ, bl, tb, by rw [hd]; exact hM⟩
  · exact spill_ok hg hL ((hB 0 (by decide)).trans rfl) ((hB 10 (by decide)).trans rfl) ((hB 11 (by decide)).trans rfl) q hq
  · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcv (fun _ h ↦ h) a h).elim .inl
      False.elim

/-- **`g.grow_to(reach)`** (1867 to 1873). -/
theorem extend_step (hp : PlacedBut 2006 SegmentsRun.code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hK : Merge.KitImage c) (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hg0 : BaseG c it gS)
    (hext : MemExtendHoleSpec c.rt (c.S + walkFrame)) (hstop : ∀ st', AllocAbort st' → R st') {r : Nat}
    (hr : gS 204 = BitVec.ofNat 64 r) (hrm : r < maxIndex)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH rz (LeftP c gS own es dS y) g st c.rel)
    (kR : ∀ g' st', At2 c.k c.m0 frameSize (Out c) NoH ready (LeftP c gS own es dS (y.1.gGrow r, y.2)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hP := hA.p
  obtain ⟨hgs, h280, hdf, σ, bl, tb, hM⟩ := id hP
  have hso := hM.sofar
  have hr64 : r < 2 ^ 64 := Nat.lt_trans hrm (by decide)
  have h204 : g 204 = BitVec.ofNat 64 r := (hgs 204 (by decide)).trans hr
  have hg : BaseG c it g := Merge.baseG_of_low hg0 fun j hj ↦ hgs j (by
    unfold a2Fx
    simp only [Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq]
    omega)
  have hA' := At2.withRet hA ok_Rz_4363.2.2.2.2.2.2.1 4363
  have hEr : ∀ r < 13, ((rz.withRet 4363).envAt c.k g st.data).regions[r]? = (Top.baseRegions c)[r]? := fun r hr ↦
    base_get (X := (⟨c, it, gS, tb, bl, own, σ, dS⟩ : Px a2Fx)) (B := rz.withRet 4363) hg (ws := []) rfl hr
  have h0 : ((rz.withRet 4363).regions g)[0]? = some (c.R - 8#64, 2456) := (hEr 0 (by decide)).trans rfl
  have h3 : ((rz.withRet 4363).envAt c.k g st.data).base 3 = c.ma :=
    Env.base_eq (n := 768) ((hEr 3 (by decide)).trans rfl)
  -- the strides covered
  obtain ⟨hm, rs, hbl, hrs, hH, hes, hmv⟩ := memSplit hso hM.pre
  have hsz : WordAt st.data.dmem (c.ma + BitVec.ofNat 64 64) 8 y.1.g.strides.size := by
    have h := hH.full.gpow.1.2.2.1
    rwa [BitVec.add_assoc] at h
  have hsz64 := Merge.wordAt8_lt hsz
  have hcond : (SBool.not (.cmp .ult .W64 (.bin .shr .W64 (.var 204) (.lit 6)) (.load 3 64 8))).eval
      ((rz.withRet 4363).envAt c.k g st.data) = !decide (r / stride < y.1.g.strides.size) := by
    have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (r / stride) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        stride]
      norm_num
      omega
    show (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (g 204) (BitVec.ofNat 64 6)) (Sym.eval _ (.load 3 64 8))) = _
    rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.load_of h3 hsz, h204, hshr,
      ult64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr64) hsz64]
  refine At2.walkRetB hp hA ok_Rz_4363.2.2.2.2.2.2.1 wRz 4363 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
    ⟨fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `GPow::extend`
    have hle : y.1.g.strides.size ≤ r / stride := by
      have := hcond.symm.trans hc.1
      simpa using this
    have hr1 : rspOf st1.data = c.R - 8#64 := leaf_rsp h0 hm1 ok_Rz_4363.2.2.1
    have hdf1 : st1.data.df = false := hm1.df.trans hdf
    have hrdi : reg st1.data .rdi = c.ma + 48#64 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi _ ok_Rz_4363.2.2.2.1]
      show ((rz.withRet 4363).envAt c.k g st.data).base 3 + BitVec.ofInt 64 48 = _
      rw [h3]
      rfl
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 r := by
      show st1.data.regs.get64 .rsi = _
      rw [hm1.regs .rsi _ ok_Rz_4363.2.2.2.2.1]
      exact h204
    have hrsn : (reg st1.data .rsi).toNat = r := by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]
    -- the return address
    have hnw : NoWrap (c.R - 8#64) 2456 := hL.noWrap _ (List.mem_of_getElem? (i := 0) rfl)
    have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (c.R - 8#64) 8) := fun q hq ↦
      ret_leaf hA'.wf h0 hnw hm1 ok_Rz_4363.2.2.2.2.2.1 q hq
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hA'.wf
    have hslot : ∀ q, InRange (c.R - 8#64) 8 q → c.callStk q := fun q hq ↦ hso.ret_callStk hq
    have S1 : Since c tb (bl ++ own) σ st.data.dmem [] σ st1.data.dmem :=
      (Since.refl hso).write hk1 hs1 fun q hq ↦ .inl (c.call_scratch (hslot q hq))
    have hso1 : Sofar c σ (bl ++ own) tb st1.data.dmem := S1.sofar
    have pre1 := S1.pre hpre hL (fun _ ↦ Iff.rfl) hso hM.pre
    have hfr1 : ∀ q, InRange c.R 2448 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      hs1 q fun h ↦ hso.not_callStk hq (hslot q h)
    have hpool1 : PoolAt c σ tb (bl ++ own) st1.data.dmem := S1.pool hL hso hM.pool
      (hM.pool.inTask.of_agree fun i hi ↦ hfr1 _ (inRange_off (show 64 + i < 2448 by omega)))
    have hown1 : ∀ q, InRegions own q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q ⟨b, hb, hin⟩ ↦
      hs1 q fun h ↦ (hso.live_safe (hso.live_of_lv (List.mem_append_right _ hb)) hin).2
        (scratchRet_of_scratch (c.call_scratch (hslot q h)))
    obtain ⟨hm', rs', hbl', hrs', hH', hes', hmv'⟩ := memSplit hso1 pre1
    have henv1 := (pre1.env hK hal hso1).1
    have hsoB : Sofar c σ (hm'.blocks y.1 ++ (rs' ++ own)) tb st1.data.dmem := by
      rw [← List.append_assoc, ← hbl']
      exact hso1
    have hrest : ∀ b ∈ rs' ++ own, b ∉ hm'.blocks y.1 := fun b hb ↦ (List.mem_append.mp hb).elim (hrs' b) fun h1 h2 ↦
      hM.own_off b h1 (hbl' ▸ List.mem_append_left _ h2)
    have hcpre := Merge.memCallPre hL hsoB henv1 hH' hes' hr1 hdf1
    refine (At2.callS (Stp := AllocAbort) (B := ex) (H' := NoH) (P' := LeftP c gS own es dS (y.1.gGrow r, y.2)) hA' hm1 hpc
      (Pc := fun m ↦ m = st1.data) (Qc := fun _ m2 ↦ MemCallPost c.rt (c.S + walkFrame) σ c.ma hm' y.1 tb (y.1.gGrow r)
        (fun _ ↦ False) [] (fun _ _ ↦ True) st1.data m2 ∧ HoleKept st1.data m2)
      (fun m e ↦ by
        subst e
        have h := hext σ hm' y.1 tb c.ma st1.data ⟨hcpre, hrdi, by rw [hrsn]; exact hle, by rw [hrsn]; exact hrm⟩
        dsimp only at h
        rw [hrsn] at h
        exact h) rfl rfl (σ := []) (res := []) (resM := []) (p := 13) (lim := [(0, 0, 2400)]) (clim := [(3, 0, 768)])
      (cp := []) (Rc := MemRc c σ tb hm' y.1 st1.data) ok_Rz_4363.1 fun st2 ⟨hQ, hh⟩ ↦ ?_).bind fun st2 h ↦
        h.elim (fun hB ↦ ?_) fun h ↦ .done _ (hstop st2 h)
    · obtain ⟨hdf2, σ', hm2, tb', hB, hrt⟩ := Merge.memBack hL hsoB hr1 htb0 hrest hQ hh
      have hg' : BaseG c it (gC [] [] [] ((rz.withRet 4363).envAt c.k g st.data) st2.data) := hg
      have hBr : ∀ r < 13, (ex.envAt c.k (gC [] [] [] ((rz.withRet 4363).envAt c.k g st.data) st2.data)
          st2.data).regions[r]? =
          (Top.baseRegions c)[r]? := fun r hr ↦
        base_get (X := (⟨c, it, gS, tb, bl, own, σ, dS⟩ : Px a2Fx)) (B := ex) hg' (ws := []) rfl hr
      obtain ⟨σ2, bl2, tb2, hL2⟩ := segRunPre_mem (m := st1.data) (m' := st2.data) hpre hL hK hal htb0 rfl rfl hso1
          pre1 hpool1 hM.own_off hbl' hrs' hH' hmv'
        (fun p hp ↦ scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hr1 hp)))
        (fun p hp ↦ scratch_callee hr1 hp) (fun p hq hp ↦ absurd (c.callStk_of_scratch hr1 hp) hq.2.1) hQ hh rfl pre1.counts
      refine ⟨memCall_eff hL hK hEr (fun r b k hr h ↦ ?_)
          (fun r b k hr i hi ↦ hk1 _ (hA'.wf.mapped r b k hr i hi)) hsoB henv1 hr1 hB hrt,
        (fun q hq ↦ by cases hq), fresh2_none (Nat.le_refl _), (fun q hq ↦ absurd hq List.not_mem_nil), (fun q hq ↦ ?_),
        (fun a h ↦ ?_), hgs, h280, hdf2, σ2, bl2, tb2, ⟨hL2.sofar, hL2.pre, hL2.pool, hL2.own_off,
          fun p hp ↦ (hL2.frame p hp).trans ((hfr1 p hp).trans (hM.frame p hp)),
          fun p hp ↦ (hL2.own_same p hp).trans ((hown1 p hp).trans (hM.own_same p hp))⟩⟩
      · have := (List.getElem?_eq_some_iff.mp h).1
        have h13 : ((rz.withRet 4363).envAt c.k g st.data).regions.length = 13 := rfl
        omega
      · exact spill_ok hg' hL ((hBr 0 (by decide)).trans rfl) ((hBr 10 (by decide)).trans rfl)
          ((hBr 11 (by decide)).trans rfl) q hq
      · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) ok_Rz_4363.2.1
          (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
    · -- the return
      refine At2.walkC hp hB ok_Rz_4363.2.2.2.2.2.2.2.1 wEx ⟨fun _ ↦ trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
      exact kR _ st3 (to_ready hL hg0 hB hB.p hm3 hpc3 ok_Ex.1 ok_Ex.2)
  · -- covered
    have hlt : r / stride < y.1.g.strides.size := by
      have := hcond.symm.trans hc.1
      simpa using this
    have e : y.1.gGrow r = y.1 := by
      show { y.1 with g := GPow.growTo y.1.g r } = y.1
      unfold GPow.growTo
      rw [ite_eq_right (Nat.not_le_of_lt hlt)]
    refine kR _ st1 (to_ready hL hg0 hA' ?_ hm1 hpc ok_Rz_4363.2.2.2.2.2.2.2.2.1 ok_Rz_4363.2.2.2.2.2.2.2.2.2)
    rw [e]
    exact hP

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
