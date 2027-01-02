module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.BoundsEnd
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.PredL
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): `Prediction::own(5, n - 1)`

`LowOk`: the constant `LOW` at the entry. `PredL.ownPre`: the machine meets `Prediction::own`'s precondition.
`own_walk`: from 1707 to 1711, the four ends of the own ranges in the ghosts 291 and 292 (two `u32`s each).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (Prediction Arg low)
open ProverAsm.Commit.X64 (InRange.exists)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.SegRun (OwnPre OwnPost OwnSpec OwnArea ownFrame ownLowLabel own32 own32_eq predBytes)

@[expose] public section

/-- **The constant `LOW` at the entry** (`SegRunPre.segRo`). -/
structure LowOk [Host] (c : Ctx) : Prop where
  bytes : BytesAt c.m0.dmem (addrOf ownLowLabel) [0, 0, 1, 0]
  noWrap : NoWrap (addrOf ownLowLabel) 4

/-- **The own ranges' ends**, `f`, `h` the frames and the heaps: at 1711. -/
def OwQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Fill b (bd n s) (s + 1) d ∧ g 280 = b ∧ g 282 = BitVec.ofNat 64 (s - 1) ∧
    g 291 = pair32 (max (p.start 5).fp low) (max (p.start (n - 1)).fp low) ∧
    g 292 = pair32 (max (p.start 5).nextFree low) (max (p.start (n - 1)).nextFree low)

end

public section

variable [Host] {X : Px a2Fx} {g : Nat → BitVec 64} {st : MachineState} {b : BitVec 64} {s n : Nat}
  {R : MachineState → Prop} {nb xb : List Region} {hc hd ha : VecHdr} {p : Prediction Arg} {σ : RtState} {d : DataMem}

omit [Host] in
/-- Two `u32`s that follow each other. -/
theorem word_pair {a : BitVec 64} {x y : Nat} (h1 : WordAt d a 4 x) (h2 : WordAt d (a + BitVec.ofNat 64 4) 4 y) :
    WordAt d a 8 (x + 2 ^ 32 * y) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rcases Nat.lt_or_ge i 4 with h | h
    · exact h1.1 i h
    · have := h2.1 (i - 4) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 + (i - 4) = i by omega] at this
  · have h := ProverX64V3Clmul.Pool.GPowers.wordOf_add d a 4 4
    rw [h1.2, h2.2] at h
    exact h

/-- **The constant `LOW` now.** -/
theorem low_area (hL : LowOk X.c) {lv : List Region} (h : Sofar X.c σ lv X.tb d) : BytesAt d (addrOf ownLowLabel) [0,
    0, 1, 0] ∧
    ∀ i < 4, ¬ scratchRet X.c.m0 (X.c.S + segRunFrame) (addrOf ownLowLabel + BitVec.ofNat 64 i) ∧
      ¬ σ.own (addrOf ownLowLabel + BitVec.ofNat 64 i) ∧
      (d.get? (addrOf ownLowLabel + BitVec.ofNat 64 i)).isSome := by
  have hro : (addrOf ownLowLabel, 4) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have key : ∀ i < 4, Static0 X.c (addrOf ownLowLabel + BitVec.ofNat 64 i) ∧
      d.get? (addrOf ownLowLabel + BitVec.ofNat 64 i) = X.c.m0.dmem.get? (addrOf ownLowLabel + BitVec.ofNat 64 i) :=
          fun i hi ↦
    let h' := h.image _ (.inl ⟨_, List.mem_append_right _ (List.mem_append_left _ hro), inRange_off0 hi⟩)
    ⟨h'.1, h'.2.2⟩
  refine ⟨fun i hi ↦ ((key i hi).2).trans (hL.bytes i hi), fun i hi ↦ ?_⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, e⟩ := key i hi
  refine ⟨h3, fun ho ↦ ?_, by rw [e]; exact h2⟩
  rcases h.own _ ho with h' | h' | h'
  · exact h1 h'
  · exact isSome_isNone h2 h'
  · obtain ⟨r, hr, hin⟩ := h'
    exact h4 ⟨r, List.mem_append_right _ hr, hin⟩

/-- The bytes of one of the function's `Vec`s. -/
theorem vec_area (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) {a : BitVec 64} {h : VecHdr}
    {len : Nat} (hv : VecHdrAt d a h len) (hB : h.block 8 ⊆ X.own) :
    (∀ i < 8 * len, Safe X.c σ d (h.ptr + BitVec.ofNat 64 i)) ∧ NoWrap h.ptr (8 * len) := by
  have hso := hS.sofar
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hin⟩ := vec_elem_in (size := 8) (i := i / 8) (j := i % 8) hv (by omega) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hin
    exact lv_safe hso ⟨r, List.mem_append_right _ (List.mem_append_right _ (hB hr)), hin⟩
  · have hlen : len ≤ h.cap.toNat := by have := hv.2.2.2; omega
    unfold NoWrap
    by_cases h0 : h.cap = 0
    · rw [h0] at hlen
      have e0 : len = 0 := by simpa using hlen
      have := h.ptr.isLt
      rw [e0]
      omega
    · have hm : (h.ptr, 8 * h.cap.toNat) ∈ h.block 8 := by
        unfold VecHdr.block
        rw [ite_eq_right h0]
        exact List.mem_singleton_self _
      have hw : NoWrap h.ptr (8 * h.cap.toNat) := (hso.apart.2.2 _ (hso.live_of_lv
        (List.mem_append_right _ (List.mem_append_right _ (hB hm))))).2.1
      unfold NoWrap at hw
      omega

/-- **`Prediction::own`'s precondition** (RSP `R - 8`, the result at `R + 1024`, the prediction at `R + 328`). -/
theorem PredL.ownPre (P : PredL X hc hd ha p) (hX : X.Ok) (hLow : LowOk X.c) {m : MachineData}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ m.dmem) (hf : AgreeAt X.d0 m.dmem (X.c.R + 328#64) 96)
    {S' : Nat} (hS' : S' + ownFrame = X.c.S + walkFrame) (hdf : m.df = false) (hrsp : rspOf m = X.c.R - 8#64)
    (hrdi : reg m .rdi = X.c.R + 1024#64) (hrsi : reg m .rsi = X.c.R + 328#64) (hrdx : 2 ≤ (reg m .rdx).toNat)
    (hrcx : 2 ≤ (reg m .rcx).toNat) (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60) :
    OwnPre X.c.rt S' σ p hc hd m := by
  have hL := hX.layout
  have hso := hS.sofar
  obtain ⟨hP, -⟩ := P.now hX hS hf
  obtain ⟨-, hR8, hR, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  have hal := hL.align
  unfold NoWrap at h2
  have e1024 : (X.c.R + 1024#64).toNat = X.c.R.toNat + 1024 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have e328 : (X.c.R + 328#64).toNat = X.c.R.toNat + 328 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : ∀ x, InRange (X.c.R + 1024#64) 16 x → InRange X.c.R 2440 x := fun x hx ↦
    frame_sub (o := 1024) (by decide) hx
  have hprd : ∀ i < predBytes, InRange X.c.R 2440 (X.c.R + 328#64 + BitVec.ofNat 64 i) := fun i hi ↦
    frame_sub (o := 328) (k := predBytes) (by decide) (inRange_off0 hi)
  have h2448 : ∀ x, InRange X.c.R 2440 x → InRange X.c.R 2448 x := fun x hx ↦ by
    unfold InRange at hx ⊢
    omega
  have hstk : ∀ x, InRange X.c.R 2440 x → scratchRet X.c.m0 (X.c.S + segRunFrame) x := fun x hx ↦
    hso.frame_stack (hso.frame_hi (h2448 x hx))
  -- a callee's stack is the call's
  have hcs : ∀ x, scratchRet m (S' + ownFrame) x → scratchRet X.c.m0 (X.c.S + segRunFrame) x := fun x hs ↦ by
    rw [hS'] at hs
    exact scratchRet_of_scratch (X.c.call_scratch (X.c.callStk_of_scratchRet hrsp hs))
  have area : ∀ {q : BitVec 64} {k : Nat}, (∀ i < k, Safe X.c σ m.dmem (q + BitVec.ofNat 64 i)) → NoWrap q k →
      OwnArea S' σ m q k := fun h hw ↦
    ⟨fun i hi ↦ (h i hi).1.2, hw, fun i hi hs ↦ (h i hi).2 (hcs _ hs), fun i hi ↦ (h i hi).1.1⟩
  obtain ⟨v1, w1⟩ := vec_area hS hP.cursors P.hcB
  obtain ⟨v2, w2⟩ := vec_area hS hP.dcurs P.hdB
  obtain ⟨hlb, hla⟩ := low_area hLow hso
  exact {
    rt := by rw [hS']; exact hso.rtPre_callee hrsp
    df := hdf
    align := by rw [hrsp, hR8]; omega
    pred := by rw [hrsi]; exact hP
    out := by
      rw [hrdi]
      exact fun i hi ↦ hso.stack_mapped (hstk _ (hres _ (inRange_off0 hi)))
    outNoWrap := by
      rw [hrdi]
      unfold NoWrap
      rw [e1024]
      omega
    outStack := by
      rw [hrdi, hS']
      exact apart_of_inRange (by decide) (Nat.succ_pos _) fun x hx hx' ↦
        hso.not_callStk (h2448 x (hres x hx)) (X.c.callStk_of_scratchRet hrsp hx')
    outOwn := by
      rw [hrdi]
      rintro x ⟨r, hr, hx⟩ ho
      rw [List.mem_singleton] at hr
      subst hr
      exact (hso.stack_good (hstk x (hres x hx))).1 ho
    outGot := by
      rw [hrdi]
      exact fun l hl i hi hx ↦ (hso.wOk _ (.inl (frame_scr hso (hres _ hx)))).2.2.2.1 l hl i hi rfl
    predArea := by
      rw [hrsi]
      refine ⟨fun i hi ↦ hso.stack_mapped (hstk _ (hprd i hi)), ?_, fun i hi hs ↦ ?_,
        fun i hi ho ↦ (hso.stack_good (hstk _ (hprd i hi))).1 ho⟩
      · unfold NoWrap
        rw [e328, show predBytes = 96 from rfl]
        omega
      · rw [hS'] at hs
        exact hso.not_callStk (h2448 _ (hprd i hi)) (X.c.callStk_of_scratchRet hrsp hs)
    cursArea := area v1 w1
    dcurArea := area v2 w2
    low := ⟨fun i hi ↦ (hla i hi).2.2, hLow.noWrap, fun i hi hs ↦ (hla i hi).1 (hcs _ hs), fun i hi ↦ (hla i hi).2.1⟩
    lowBytes := hlb
    outPred := by
      rw [hrdi, hrsi]
      unfold Apart
      rw [e1024, e328, show predBytes = 96 from rfl]
      omega
    outCurs := by
      rw [hrdi]
      exact fun i hi hx ↦ (v1 i hi).2 (hstk _ (hres _ hx))
    outDcur := by
      rw [hrdi]
      exact fun i hi hx ↦ (v2 i hi).2 (hstk _ (hres _ hx))
    outLow := by
      rw [hrdi]
      refine apart_of_inRange (by decide) (by decide) fun x hx hx' ↦ ?_
      obtain ⟨i, hi, rfl⟩ := InRange.exists hx'
      exact (hla i hi).1 (hstk _ (hres _ hx))
    a2 := hrdx
    b2 := hrcx
    cursors := hcu }

/-! ## The call -/

omit [Host] in
/-- `ok_Bw` with the return address `1711`, and the call's registers. -/
theorem ok_Bw_1711 :
    callOk2 [] [] [(0, 1032, 291), (0, 1040, 292)] (bw.withRet 1711) ow0 13 wBw.S0 [(0, 0, 2400)] [(0, 1032, 1048)] []
        = true ∧
    ((bw.withRet 1711).dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1048)]).all
      (covered [] (exOf [] [(0, 1032, 291), (0, 1040, 292)]) (bw.withRet 1711) ow0) = true ∧
    wBw.S0.reg .rsp = some (.ptr 0 0) ∧ wBw.S0.reg .rdi = some (.ptr 0 1032) ∧ wBw.S0.reg .rsi = some (.ptr 0 336) ∧
    wBw.S0.reg .rdx = some (.load 13 0 8) ∧ wBw.S0.reg .rcx = some (.var 289) ∧
    writesWithin wBw.S0 [(0, 0, 8)] = true := by
  decide +kernel

omit [Host] in
theorem free_Bw : stFree none bw.S = true := by
  decide +kernel

omit [Host] in
theorem predW_bw : predW ⊆ bw.words := by
  decide +kernel

/-- **`Prediction::own(5, n - 1)`** (1707 to 1711). -/
theorem own_walk (hX : X.Ok) (hR : ∀ st', AllocAbort st' → R st') (hLow : LowOk X.c)
    (hown : OwnAbort X.c.rt (X.c.S + walkFrame - ownFrame)) (P : PredL X hc hd ha p)
    (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60) (B : BdN X s n)
    (hfa : (p.start 5).fp < 2 ^ 32) (hfb : (p.start (n - 1)).fp < 2 ^ 32) (hna : (p.start 5).nextFree < 2 ^ 32)
    (hnb' : (p.start (n - 1)).nextFree < 2 ^ 32) (hA : X.At bw [(b, 8 * (s + 1))] (BwQ b n s) g st)
    (kO : ∀ g' st', X.At ow0 [(b, 8 * (s + 1))] (OwQ b n s p) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_Bw 1711
  have h2 := B.two
  have h6 := B.n6
  have h32 := B.n32
  have hle := B.le
  have hS' : X.c.S + walkFrame - ownFrame + ownFrame = X.c.S + walkFrame :=
    Nat.sub_add_cancel (Nat.le_trans (by decide : ownFrame ≤ walkFrame) (Nat.le_add_left _ _))
  obtain ⟨hgs, -, -, hF, h280, h282, h289, h290⟩ := hA.p
  refine At2.walkRetB hX.placed hA free_Bw wBw 1711 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hg := hgs.base hX
  have h0 : ((bw.withRet 1711).envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) :=
    (base_get (B := bw.withRet 1711) (ws := [(290, 8)]) hg rfl (by decide)).trans rfl
  have hb0 : ((bw.withRet 1711).envAt X.c.k g st.data).base 0 = X.c.R - 8#64 := Env.base_eq (n := 2456) h0
  have hb13 : ((bw.withRet 1711).envAt X.c.k g st.data).base 13 = b :=
    (Env.base_eq (n := 8) (show ((bw.withRet 1711).regions g)[13]? = _ from rfl)).trans h290
  -- the registers
  have hrdi : reg st1.data .rdi = X.c.R + 1024#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ ok_Bw_1711.2.2.2.1]
    show ((bw.withRet 1711).envAt X.c.k g st.data).base 0 + BitVec.ofInt 64 1032 = _
    rw [hb0]
    exact Merge.frame_add X.c 1024
  have hrsi : reg st1.data .rsi = X.c.R + 328#64 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ ok_Bw_1711.2.2.2.2.1]
    show ((bw.withRet 1711).envAt X.c.k g st.data).base 0 + BitVec.ofInt 64 336 = _
    rw [hb0]
    exact Merge.frame_add X.c 328
  have hrdx : (reg st1.data .rdx).toNat = 5 := by
    have hw : WordAt st.data.dmem (b + BitVec.ofNat 64 0) 8 5 := by
      have := hF 0 (by omega)
      rwa [bd, Nat.zero_mul, Nat.zero_div] at this
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ ok_Bw_1711.2.2.2.2.2.1,
      ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.load_of (env := (bw.withRet 1711).envAt X.c.k g st.data) hb13 hw]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = n - 1 := by
    show (st1.data.regs.get64 .rcx).toNat = _
    rw [hm.regs .rcx _ ok_Bw_1711.2.2.2.2.2.2.1]
    show (g 289).toNat = _
    rw [h289, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the prediction, in the call's memory
  have hf : AgreeAt X.d0 st1.data.dmem (X.c.R + 328#64) 96 := fun u hu ↦ by
    rw [← P.frame hX hA (ws0 := [(290, 8)]) rfl predW_bw u hu]
    refine hm.sameOutside_within hA'.wf ok_Bw_1711.2.2.2.2.2.2.2 _ ?_
    rw [BitVec.add_assoc, show (328#64 + BitVec.ofNat 64 u : BitVec 64) = BitVec.ofNat 64 (328 + u) from
      (BitVec.ofNat_add 328 u).symm, ← Merge.frame_add X.c (328 + u)]
    exact not_inLim hA'.wf h0 (lo := 8) (hi := 2456) (by decide) (by decide) (by omega) (by omega)
  refine (Px.call (B := ow0) hX hA' (Q' := fun nb g d ↦ nb = [] ∧ OwQ b n s p g d) (Stp := AllocAbort)
    (Qc := fun σ m2 ↦ OwnPost X.c.rt (X.c.S + walkFrame - ownFrame) σ p st1.data m2) (ws0 := [(290, 8)]) rfl
    (fun q hq ↦ ⟨_, List.mem_append_left _ List.mem_cons_self, fun j hj ↦ ?_⟩) rfl rfl (bd := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) hm
    ok_Bw_1711.2.2.1 hpc free_nil (by decide) ok_Bw_1711.1 ok_Bw_1711.2.1 (by decide) (by decide)
    (fun σ hS hrsp hdf ↦ hown σ p hc hd st1.data
      (P.ownPre hX hLow hS hf hS' hdf hrsp hrdi hrsi (by omega) (by omega) hcu)) fun σ m2 hS hpost ↦ ?_).bind
    fun st2 h ↦ h.elim (fun ⟨nb, h⟩ ↦ ?_) fun h ↦ .done _ (hR st2 h)
  · obtain rfl := List.mem_singleton.mp hq
    show InRange b (8 * (s + 1)) (g 290 + BitVec.ofNat 64 j)
    rw [h290]
    have hj' : j < 8 := hj
    exact inRange_off0 (by omega)
  · obtain ⟨σ', hpost, hgift, hlive, hw, hdf', hhole⟩ := hpost
    rw [hS', hrdi] at hpost
    rw [hrdi, hrdx, hrcx] at hw
    have e32 := own32_eq p 5 (n - 1) hfa hfb hna hnb'
    have w0 := hw 0 (by decide)
    have w1 := hw 1 (by decide)
    have w2 := hw 2 (by decide)
    have w3 := hw 3 (by decide)
    simp only [e32, List.getElem_cons_zero, List.getElem_cons_succ] at w0 w1 w2 w3
    -- the results' two words
    have pr : ∀ {o x y : Nat}, WordAt m2.dmem (X.c.R + 1024#64 + BitVec.ofNat 64 o) 4 x →
        WordAt m2.dmem (X.c.R + 1024#64 + BitVec.ofNat 64 (o + 4)) 4 y →
        word m2.dmem (((bw.withRet 1711).envAt X.c.k g st.data).base 0 + BitVec.ofNat 64 (1024 + o + 8)) = pair32 x y :=
      fun {o x y} h1 h2 ↦ by
        rw [hb0, Merge.frame_add X.c (1024 + o), BitVec.ofNat_add 1024 o, ← BitVec.add_assoc]
        refine ProverAsm.Runtime.word_of_wordAt (word_pair h1 ?_)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨σ', [], _, hpost, fun q hq ↦ ?_, hgift, hhole, List.nodup_nil, fun b hb ↦ absurd hb List.not_mem_nil,
      fun x ↦ by rw [hlive]; simp, hdf', fun hS2 hk ↦ ⟨rfl, hF.keep fun q hq ↦ hk _ List.mem_cons_self q hq, h280, h282,
        pr (o := 0) w0 w1, pr (o := 8) w2 w3⟩⟩
    obtain ⟨-, hR8, hRn, h1, h2'⟩ := hS.sofar.toNats
    unfold NoWrap at h2'
    have e : (X.c.R + 1024#64).toNat = X.c.R.toNat + 1024 := by
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    have hfn := segRunFrame_eq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
    exact ⟨_, List.mem_singleton_self _, _, _, h0, by dsimp only; omega, by dsimp only; omega⟩
  · obtain ⟨-, -, -, rfl, -⟩ := id h.p
    exact kO _ st2 (h.imp fun _ h ↦ h.2)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
