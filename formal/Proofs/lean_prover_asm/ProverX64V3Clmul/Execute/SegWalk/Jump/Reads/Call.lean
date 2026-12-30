module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Call
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Call

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: a read's call

`{closure#17}(out, self, what, cell)` from a cut of the piece whose machine is on its segment as
`sc`: RDI the result at `R + o` (a frame range above the rows' area), RSI the segment, R8D the cell
`a`. `ReadKSpec` restricted to that cell (`readK_spec`) is a call on the segment writing its result
(`RowKit.callSegW`), the machine after it `read`'s (`ReadOut`: the result's tag, word and count).

- `ReadOut`: the result's words as `ReadKSpec` states them;
- `outOk_frame`: a frame range above the rows' area is a call's `SegOutOk`;
- `read_call`: the call leaf to the cut after it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 limOk highBorn low ghKeys pctx)
open ProverAsm.Model.Execute (inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A read's result at `out`** (`ReadKSpec`'s): `Ok` (the niche `u32::MAX`) with the word in
`K` at `8` and the count at `16`, or the fault `NotInK` (tag `2`). -/
def ReadOut (x : LeanVM.Parameters.E × Nat × SegMem GPow) (out : BitVec 64) (m' : MachineData) : Prop :=
  match inK x.1 with
  | .ok v => WordAt m'.dmem out 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (out + 8#64) 8 v.lane.toNat ∧
      WordAt m'.dmem (out + 16#64) 4 x.2.1
  | .error _ => WordAt m'.dmem out 4 2

end

public section

variable [Host] {E : RunCfg} {k : Nat} {r : RC}

/-- **A region apart from the frame is apart from a frame range** `n` bytes at `R + o`. -/
theorem apart_frame {z : HCtx} (Z : HFrame z) {o n : Nat} (hn : 0 < n) (hlo : 1456 ≤ o)
    (hon : o + n ≤ 2800) {y : BitVec 64} {l : Nat}
    (hap : Apart (frameReg z.R).1 (frameReg z.R).2 y l) :
    Apart (z.R + BitVec.ofNat 64 o) n y l := by
  have hT1 := Z.on.rt.1.1
  rw [Z.rsp] at hT1
  obtain ⟨-, he, -⟩ := FrameAddress.frame_sub Z (j := o + 8) (n := n) (by omega)
    (by unfold frameRegBytes; omega) hn
  rw [Nat.add_sub_cancel] at he
  have hfnw : NoWrap (frameReg z.R).1 (frameReg z.R).2 := Z.frame.noWrap
  unfold Apart at hap ⊢
  unfold frameReg frameRegBytes at hap hfnw
  dsimp only at hap hfnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hap
  rw [he]
  omega

/-- **A frame range above the rows' area is a call's result**: at a call (RSP `R - 8`) from a
cut's machine `d` (its frame `HFrame`), memory kept since `d`: the `n` bytes at `R + o` are
`SegOutOk` (`OutOk`, apart from the machine's regions and its empty tables' groups, off `TABLE`),
frame bytes off the rows' area. -/
theorem outOk_frame {z : HCtx} (Z : HFrame z) {d1 : MachineData}
    (hk : Kept z.m0.dmem d1.dmem) (hr1 : rspOf d1 = z.R - 8#64) {o n : Nat} (hn : 0 < n)
    (hlo : 1456 ≤ o) (hon : o + n ≤ 2800) :
    SegOutOk z.σ d1 z.S z.sa z.ga z.pgt z.n z.pg z.h z.gh z.s.mem.g z.tb
        (z.R + BitVec.ofNat 64 o) n ∧
      ∀ p, InRange (z.R + BitVec.ofNat 64 o) n p →
        InRange (frameReg z.R).1 (frameReg z.R).2 p ∧ ¬ rowsArea z.R p := by
  have hT1 := Z.on.rt.1.1
  rw [Z.rsp] at hT1
  obtain ⟨hnw, he, hin⟩ := FrameAddress.frame_sub Z (j := o + 8) (n := n) (by omega)
    (by unfold frameRegBytes; omega) hn
  rw [Nat.add_sub_cancel] at hnw he hin
  have e2 : (z.R - 8#64 - BitVec.ofNat 64 z.S).toNat = z.R.toNat - 8 - z.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have hfnw : NoWrap (frameReg z.R).1 (frameReg z.R).2 := Z.frame.noWrap
  have hT := Z.frame.table _ List.mem_cons_self
  refine ⟨⟨⟨fun i hi ↦ hk _ (FrameAddress.frame_byte Z (hin _ (inRange_off0 hi))).1, hnw,
    fun p ⟨x, hx, hp⟩ ho ↦ ?_, fun l hl i hi hp ↦ Z.frame.got l hl i hi (hin _ hp), ?_⟩,
    fun x hx ↦ apart_frame Z hn hlo hon (Z.frame.seg x hx),
    fun x hx ↦ ?_, fun c hc ↦ apart_frame Z hn hlo hon (Z.frame.empty c hc)⟩,
    fun p hp ↦ ⟨hin p hp, fun hra ↦ ?_⟩⟩
  · rw [List.mem_singleton.1 hx] at hp
    exact (FrameAddress.frame_byte Z (hin p hp)).2.1 ho
  · rw [hr1]
    unfold Apart
    right
    rw [e2, he]
    omega
  · rw [List.mem_singleton.1 hx]
    exact ⟨apart_frame Z hn hlo hon hT.1,
      fun hb hhb b hb' ↦ apart_frame Z hn hlo hon (hT.2 hb hhb b hb')⟩
  · have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
    rw [he] at h1
    have h2 := rowsArea_wide hra
    have e3 : (z.R + 1152#64).toNat = z.R.toNat + 1152 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold frameReg frameRegBytes NoWrap at hfnw
      dsimp only at hfnw
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hfnw
      omega
    have h3 := (ProverX64V3Clmul.Runtime.inRange_iff (by
      rw [e3]
      unfold frameReg frameRegBytes NoWrap at hfnw
      dsimp only at hfnw
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hfnw
      omega)).1 h2
    rw [e3] at h3
    omega

/-- **`ReadKSpec` for one cell `a` and result `out`**: the machine after it is `read a`'s, its
own writes the result's 72 bytes. -/
theorem readK_spec (hR : E.Ok) (hI : HIn E r.ctx) (hK : ReadKE E r.c.rt r.c.S) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} (hsr : SegMem.SameRanges r.s sc) (hroom : Room E sc 1 1) (hg : sc.mem.g = r.s.mem.g) (he : ∀ e ∈ emptyCtrls hc, e ∈ emptyCtrls r.h)
    (a : Nat) (out : BitVec 64) (hout : ∀ p, InRange out faultBytes p → InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) :
    E.SpecStop (Kraken.label! readKLabel)
      (fun m ↦ (SegCallPre r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc m ∧
          SegOutOk σc m r.c.S r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg hc r.c.gh sc.mem.g tbc
            (reg m .rdi) faultBytes ∧
          sc.seg.nbump + 1 < 2 ^ 8 ∧ (sc.slot (u32Arg m .r8)).1.count + 1 < 2 ^ 32) ∧
        reg m .rsi = r.c.sa ∧ u32Arg m .r8 = a ∧ reg m .rdi = out ∧ rspOf m = r.c.R - 8#64)
      (fun m m' ↦ SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
        (sc.read a).2.2 (InRange out faultBytes) (fun _ m' ↦ ReadOut (sc.read a) out m') m m') := by
  intro m ⟨hpre, hrsi, ha, hrdi, hr⟩
  have h := hK σc hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc m (by
    beta_reduce; rw [hrsi, hrdi]; rw [hrdi] at hpre
    exact ⟨hpre, hI.segIn hr hsr.1 hsr.reads hg he, fun d q hq ↦ hR.stk d q (hI.frame q (hout q hq)), hroom⟩)
  refine h.monoR fun st hst ↦ hst.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩
  dsimp only at h3
  rw [hrsi, ha, hrdi] at h3
  exact h3

/-- **A read's call** from a cut `A` over the three base regions, its machine on its segment as
`sc`: the walk's leaf writing only frame bytes below the rows' area (`lim`) and calling
`{closure#17}` with RDI `R + o` (`o + 8` of region 0), RSI the segment, R8D the ghost `v`'s low
half (the cell `a`); the counts and `nbump` with room. At `B` with `Q'`, from the machine after
the read and its result (`ReadOut`), or a stop entry. -/
theorem read_call (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (hK : ReadKE E r.c.rt r.c.S) (P : r.Pre) {A B : Cut2} (hrs : A.rs = rs0 ++ [])
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}
    (hS : r.Seg σc hc sc tbc st.data) (hsr : SegMem.SameRanges r.s sc) (hroom : Room E sc 1 1) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call readKLabel B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {o v a : Nat}
    (hok : callOk2 σ [] [] A B 3 S lim (climK o) [] = true)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 (o + 8)))
    (hrsi : S.reg .rsi = some (.ptr 1 0)) (hr8 : S.reg .r8 = some (.un .trunc .W32 (.var v)))
    (ha : ((g v).setWidth 32).toNat = a) (hl : limOk lim = true)
    (hl0 : lim.all (fun q ↦ q.1 == 0) = true)
    (hhi : lim.filter (3 ≤ ·.1) = []) (ho1 : 1456 ≤ o) (ho2 : o + 72 ≤ 2800)
    (hnb : sc.seg.nbump + 1 < 2 ^ 8) (hcnt : (sc.slot a).1.count + 1 < 2 ^ 32)
    (hcov : (low (A.dirty ++ lim ++ climK o)).all (covered σ [] A B) = true)
    (hborn : highBorn A (A.dirty ++ lim ++ climK o) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none && !(([] : List (Reg64 × Nat)).map (·.2)).contains j)
      = true)
    (hbd : B.bounds = []) (hal : B.aliases = []) (hBrs : B.rs.length ≤ 3)
    (hB : ∀ st2 : MachineState, ∀ σ' h' tb', r.Seg σ' h' (sc.read a).2.2 tb' st2.data →
      ReadOut (sc.read a) (r.c.R + BitVec.ofNat 64 o) st2.data → st2.data.df = false →
      Q' (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually E.tr (fun st2 ↦
      r.At k B Q' (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  set V := A.envAt k g st.data with hV
  obtain ⟨b0, b1, -⟩ := RowKit.RC.base_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, h1, -, -, -⟩ := RowKit.RC.env_gh (k := k) hrs hg (d := st.data)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrA := RowKit.RC.rsp_at hrs hrsp hA
  -- The call's registers.
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp1]
    show V.base 0 + BitVec.ofInt 64 0 = _
    rw [b0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = r.c.R + BitVec.ofNat 64 o := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show V.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [b0, BitVec.ofInt_natCast, FrameAddress.sub8_add _ (o + 8) (by omega), Nat.add_sub_cancel]
  have hrsi1 : reg st1.data .rsi = r.c.sa := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show V.base 1 + BitVec.ofInt 64 0 = _
    rw [b1]
    exact BitVec.add_zero _
  have ha1 : u32Arg st1.data .r8 = a := (Arith.Reads.RC.u32_trunc hm hr8).trans ha
  -- The machine at the cut is a handler's frame.
  have Z := RowKit.RC.Seg.hf P hS hrA hdf
  obtain ⟨hout, hW⟩ := outOk_frame Z hk1 hr1 (o := o) (n := faultBytes) (by decide) ho1
    (by simp only [faultBytes]; omega)
  refine RowKit.RC.callSegW (W' := fun _ ↦ InRange (r.c.R + BitVec.ofNat 64 o) faultBytes) hF hI P hrs hrsp hA hS
    hm hpc rfl hok hrsp1 hl (fun a' ha' ↦ by rw [hhi] at ha'; obtain ⟨_, hq, _⟩ := ha'; cases hq)
    rfl rfl ?_ rfl (fun _ h ↦ h)
    (readK_spec hR hI hK hsr hroom hS.step.g hS.step.empty a (r.c.R + BitVec.ofNat 64 o) (σc := σc) (hc := hc) (sc := sc) (tbc := tbc)
      fun p hp ↦ (hW p hp).1)
    hW (fun a' ha' ↦ ?_) (fun hPc hr ↦ ⟨⟨hPc, by rw [hrdi1]; exact hout, hnb, by rw [ha1]; exact hcnt⟩,
      hrsi1, ha1, hrdi1, hr⟩)
    (Arith.Reads.own_read sc a) (fun a' ha' ↦ ?_) (fun j hj b n hb ↦ ?_) hcov hborn hσ hbd
    fun st2 σ' h' tb' hS2 hret hdf2 ↦ ⟨fresh2_none hBrs, (fun q hq ↦ by rw [hal] at hq; cases hq),
      hB st2 σ' h' tb' hS2 hret hdf2⟩
  · -- the machine at the call: the walk wrote only frame bytes
    have hso := hm.sameOutside_within hA.wf (Arith.Reads.callOk2_lim hok)
    refine hS.step.held.agree hk1 fun p hp ↦ hso p fun hq ↦ ?_
    obtain ⟨q, hq, b, sz, hb, hlo, hhi'⟩ := hq
    have hq0 : q.1 = 0 := by
      have := List.all_eq_true.mp hl0 q hq
      simpa using this
    have hq1 : q.2.2 ≤ 1160 := by
      have := List.all_eq_true.mp hl q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      omega
    rw [hq0, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
    refine foot_not_frame hS.step.held (RowKit.RC.Seg.frameOk P hS).1 hp ?_
    show InRange (r.c.R - 8#64) 2808 p
    rw [ProverX64V3Clmul.Runtime.inRange_iff (show (r.c.R - 8#64).toNat + 2808 ≤ 2 ^ 64 by
      rw [e8]; omega), e8]
    rw [e8] at hlo hhi'
    omega
  · -- the result: in the call's ranges
    obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
    obtain ⟨hnw, he, -⟩ := FrameAddress.frame_sub Z (j := o + 8) (n := faultBytes) (by omega)
      (by unfold frameRegBytes faultBytes; omega) (by decide)
    rw [Nat.add_sub_cancel] at hnw he
    have he' : (r.c.R + BitVec.ofNat 64 o).toNat = r.c.R.toNat - 8 + (o + 8) := he
    have hnw' : NoWrap (r.c.R + BitVec.ofNat 64 o) faultBytes := hnw
    have hp := (ProverX64V3Clmul.Runtime.inRange_iff hnw').1 ha'
    rw [he'] at hp
    simp only [faultBytes] at hp
    refine ⟨(0, o + 8, o + 80), by simp [climK], r.c.R - 8#64, 2808, h0, ?_, ?_⟩
    · show (r.c.R - 8#64).toNat + (o + 8) ≤ a'.toNat
      rw [e8]; omega
    · show a'.toNat < (r.c.R - 8#64).toNat + (o + 80)
      rw [e8]; omega
  · -- the segment: in the call's ranges
    have := (ProverX64V3Clmul.Runtime.inRange_iff (P.on.held.disj.1 _ List.mem_cons_self)).1 ha'
    exact ⟨(1, 0, 272), by simp [climK], r.c.sa, 272, h1, this.1, this.2⟩
  · -- no region from `3` on
    rw [RowKit.RC.regions_gh (k := k) hrs hg] at hb
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Reads
