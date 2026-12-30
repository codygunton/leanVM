module

public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldArgs
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.KitCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.CopyLoops

/-!
# `segments::run`'s part a2 (x86-64): the prediction in the frame and `Prediction::args`' call

`PredL X hc hd ha p`: where the steps start, the prediction is at `R + 328` with its three `Vec`s among the function's
blocks, and its twelve words are the ghosts 207 to 218. At a cut whose template has these words the prediction is there
(`PredL.now`), and the machine meets `Prediction::args`' precondition (`PredL.argsPre`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Commit.X64 (InRange.exists inRange_sub)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt predBytes)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsPre ArgsArea argsFrame argBytes emptyTableLabel emptyGroupLabel)

@[expose] public section

/-- **The prediction where the steps start**: its fields and `Vec`s, its words (region 0's `336` to `431`). -/
structure PredL [Host] (X : Px a2Fx) (hc hd ha : VecHdr) (p : Prediction Arg) : Prop where
  pred : PredAt X.d0 (X.c.R + 328#64) hc hd p
  args : ArgsAt X.d0 (X.c.R + 384#64) ha p.args
  hcB : hc.block 8 ⊆ X.own
  hdB : hd.block 8 ⊆ X.own
  haB : ha.block 48 ⊆ X.own
  words : ∀ i < 12, ∀ j < 8, X.d0.get? (X.c.R - 8#64 + BitVec.ofNat 64 (336 + 8 * i + j)) =
    some (Sym.byteOf (X.g0 (207 + i)) j)

end

public section

variable [Host] {X : Px a2Fx} {xb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {A : Cut2} {hc hd ha : VecHdr} {p : Prediction Arg} {σ : RtState} {d : DataMem}

omit [Host] in
/-- A template of a2 has the prediction's words. -/
theorem predW_mem : ∀ i < 12, (⟨0, 336 + 8 * i, 8, .var (207 + i)⟩ : Write) ∈ predW := by
  decide

/-- **The prediction's bytes in the frame** are the start's at a cut with `predW`. -/
theorem PredL.frame (P : PredL X hc hd ha p) (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)}
    (hA0 : A.rs = baseRs ++ ws0) (hw : predW ⊆ A.words) : AgreeAt X.d0 st.data.dmem (X.c.R + 328#64) 96 := fun u hu ↦ by
  have hb0 : (A.envAt X.c.k g st.data).base 0 = X.c.R - 8#64 :=
    Env.base_eq (n := 2456) ((base_get (hA.p.1.base hX) hA0 (by decide)).trans rfl)
  have h1 : st.data.dmem.get? ((A.envAt X.c.k g st.data).base 0 + BitVec.ofNat 64 (336 + 8 * (u / 8) + u % 8)) =
      some (Sym.byteOf (g (207 + u / 8)) (u % 8)) :=
    hA.m.known _ (hw (predW_mem (u / 8) (by omega))) (u % 8) (Nat.mod_lt _ (by decide))
  rw [hb0] at h1
  have e : X.c.R + 328#64 + BitVec.ofNat 64 u = X.c.R - 8#64 + BitVec.ofNat 64 (336 + 8 * (u / 8) + u % 8) := by
    rw [show 336 + 8 * (u / 8) + u % 8 = 8 + (328 + u) by omega, BitVec.ofNat_add 8, BitVec.ofNat_add 328,
      ← BitVec.add_assoc, BitVec.sub_add_cancel, ← BitVec.add_assoc]
  rw [e, h1, P.words _ (by omega) _ (Nat.mod_lt _ (by decide))]
  rw [hA.p.1 _ (by
    have : u / 8 < 12 := by omega
    show decide _ = true
    exact decide_eq_true (.inl (by omega)))]

/-- An element of a `Vec` of the function's keeps its bytes. -/
theorem vec_agree (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) {a : BitVec 64} {h : VecHdr}
    {len size : Nat} (hv : VecHdrAt X.d0 a h len) (hB : h.block size ⊆ X.own) {i : Nat} (hi : i < len) :
    AgreeAt X.d0 d (h.ptr + BitVec.ofNat 64 (size * i)) size := fun _ hj ↦
  let ⟨r, hr, hin⟩ := vec_elem_in hv hi hj
  hS.eq (lv_safe hX.sofar ⟨r, List.mem_append_right _ (hB hr), hin⟩)

/-- **The prediction at a cut.** -/
theorem PredL.now (P : PredL X hc hd ha p) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d)
    (hf : AgreeAt X.d0 d (X.c.R + 328#64) 96) :
    PredAt d (X.c.R + 328#64) hc hd p ∧ ArgsAt d (X.c.R + 384#64) ha p.args := by
  refine ⟨P.pred.agree hf (fun i hi ↦ vec_agree hX hS P.pred.cursors P.hcB hi)
    fun i hi ↦ vec_agree hX hS P.pred.dcurs P.hdB hi, P.args.agree (fun i hi ↦ ?_)
      fun i hi ↦ vec_agree hX hS P.args.hdr P.haB hi⟩
  have h := hf (56 + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc X.c.R,
    show (328#64 + BitVec.ofNat 64 56 : BitVec 64) = 384#64 from rfl] at h

/-! ## `Prediction::args`' precondition -/

/-- A field of the frame, in the frame. -/
theorem frame_sub {c : Ctx} {o k : Nat} (h : o + k ≤ 2440) {x : BitVec 64}
    (hx : InRange (c.R + BitVec.ofNat 64 o) k x) : InRange c.R 2440 x := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hx
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off0 (by omega)

/-- The frame's bytes below the return address are the call's scratch stack. -/
theorem frame_scr {c : Ctx} {lv : List Region} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} (h : Sofar c σ lv tb d)
    {x : BitVec 64} (hx : InRange c.R 2440 x) : scratch c.m0 (c.S + segRunFrame) x := by
  obtain ⟨hsb, -, hR, h1, -⟩ := h.toNats
  have hn := segRunFrame_eq
  exact inRange_sub (b := c.sb) hx (by rw [hsb, hR]; omega) (by rw [hsb, hR]; omega)

/-- An environment's area as `Prediction::args` takes it. -/
theorem argsArea_of {c : Ctx} {S' : Nat} (hS : S' + argsFrame = c.S + walkFrame) {m : MachineData}
    (hrsp : rspOf m = c.R - 8#64) {a : BitVec 64} {k : Nat} (h : Area c σ m.dmem a k) : ArgsArea S' σ m a k := by
  refine ⟨h.1, h.2.1, fun i hi hs ↦ h.2.2.1 i hi ?_, h.2.2.2⟩
  rw [hS] at hs
  exact scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp hs))

/-- **`Prediction::args(k)`'s precondition** (RSP `R - 8`, the result at `R + 1024`, the prediction at `R + 328`). -/
theorem PredL.argsPre (P : PredL X hc hd ha p) (hX : X.Ok) {m : MachineData}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ m.dmem) (hf : AgreeAt X.d0 m.dmem (X.c.R + 328#64) 96)
    {S' k : Nat} (hS' : S' + argsFrame = X.c.S + walkFrame) (hdf : m.df = false) (hrsp : rspOf m = X.c.R - 8#64)
    (hrdi : reg m .rdi = X.c.R + 1024#64) (hrsi : reg m .rsi = X.c.R + 328#64) (hrdx : (reg m .rdx).toNat = k)
    (hk : 2 ≤ k) (hnd : (p.args.map (·.1)).Nodup) (hfit : ∀ a ∈ p.args, (p.start k).fp + a.1 < 2 ^ 32)
    (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60) : ArgsPre X.c.rt S' σ p hc hd ha m := by
  have hL := hX.layout
  have hso := hS.sofar
  have hAE := hS.argsEnv hX.argsEnv
  obtain ⟨hP, hA⟩ := P.now hX hS hf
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
  have hres : ∀ x, InRange (X.c.R + 1024#64) 32 x → InRange X.c.R 2440 x := fun x hx ↦
    frame_sub (o := 1024) (by decide) hx
  have hprd : ∀ i < predBytes, InRange X.c.R 2440 (X.c.R + 328#64 + BitVec.ofNat 64 i) := fun i hi ↦
    frame_sub (o := 328) (k := predBytes) (by decide) (inRange_off0 hi)
  have h2448 : ∀ x, InRange X.c.R 2440 x → InRange X.c.R 2448 x := fun x hx ↦ by
    unfold InRange at hx ⊢
    omega
  have hstk : ∀ x, InRange X.c.R 2440 x → scratchRet X.c.m0 (X.c.S + segRunFrame) x := fun x hx ↦
    hso.frame_stack (hso.frame_hi (h2448 x hx))
  -- the arguments' bytes are a live block's
  have harg : ∀ i < argBytes * p.args.length, Safe X.c σ m.dmem (ha.ptr + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hb : argBytes = 48 := rfl
    rw [hb] at hi
    obtain ⟨r, hr, hin⟩ := vec_elem_in (size := 48) (i := i / 48) (j := i % 48) hA.hdr (by omega) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hin
    exact lv_safe hso ⟨r, List.mem_append_right _ (List.mem_append_right _ (P.haB hr)), hin⟩
  have hargW : NoWrap ha.ptr (argBytes * p.args.length) := by
    have hb : argBytes = 48 := rfl
    have hlen : p.args.length ≤ ha.cap.toNat := by have := hA.hdr.2.2.2; omega
    unfold NoWrap
    rw [hb]
    by_cases h0 : ha.cap = 0
    · rw [h0] at hlen
      have e0 : p.args.length = 0 := by simpa using hlen
      have := ha.ptr.isLt
      rw [e0]
      omega
    · have hm : (ha.ptr, 48 * ha.cap.toNat) ∈ ha.block 48 := by
        unfold VecHdr.block
        rw [ite_eq_right h0]
        exact List.mem_singleton_self _
      have hw : NoWrap ha.ptr (48 * ha.cap.toNat) := (hso.apart.2.2 _ (hso.live_of_lv
        (List.mem_append_right _ (List.mem_append_right _ (P.haB hm))))).2.1
      unfold NoWrap at hw
      omega
  -- the result's bytes are apart from every constant
  have hout : ∀ (a : BitVec 64) (k : Nat), 0 < k → Area X.c σ m.dmem a k → Apart (X.c.R + 1024#64) 32 a k :=
    fun a k hk h ↦ apart_of_inRange (by decide) hk fun x hx hx' ↦ (h.safe hx').2 (hstk x (hres x hx))
  exact {
    rt := by rw [hS']; exact hso.rtPre_callee hrsp
    df := hdf
    align := by rw [hrsp, hR8]; omega
    pred := by rw [hrsi]; exact hP
    args := by
      rw [hrsi, BitVec.add_assoc, show (328#64 + 56#64 : BitVec 64) = 384#64 from rfl]
      exact hA
    predArea := by
      rw [hrsi]
      refine ⟨fun i hi ↦ hso.stack_mapped (hstk _ (hprd i hi)), ?_, fun i hi hs ↦ ?_,
        fun i hi ho ↦ (hso.stack_good (hstk _ (hprd i hi))).1 ho⟩
      · unfold NoWrap
        rw [e328, show predBytes = 96 from rfl]
        omega
      · rw [hS'] at hs
        exact hso.not_callStk (h2448 _ (hprd i hi)) (X.c.callStk_of_scratchRet hrsp hs)
    argsArea := ⟨fun i hi ↦ (harg i hi).1.2, hargW, fun i hi hs ↦ by
      rw [hS'] at hs
      exact (harg i hi).2 (scratchRet_of_scratch (X.c.call_scratch (X.c.callStk_of_scratchRet hrsp hs))),
      fun i hi ↦ (harg i hi).1.1⟩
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
    hole := fun x hx ↦ hso.hole x hx (hL.hole x hx)
    outGot := by
      rw [hrdi]
      exact fun l hl i hi hx ↦ (hso.wOk _ (.inl (frame_scr hso (hres _ hx)))).2.2.2.1 l hl i hi rfl
    outPred := by
      rw [hrdi, hrsi]
      unfold Apart
      rw [e1024, e328, show predBytes = 96 from rfl]
      omega
    outArgs := by
      rw [hrdi]
      exact fun i hi hx ↦ (harg i hi).2 (hstk _ (hres _ hx))
    table := argsArea_of hS' hrsp hAE.table
    tableWords := hAE.tableWords
    outTable := by rw [hrdi]; exact hout _ _ (by decide) hAE.table
    consts := fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := hAE.consts q hq
      exact ⟨argsArea_of hS' hrsp h1, h2, h3, by rw [hrdi]; exact hout _ _ (by decide) h1⟩
    groupPool := hAE.groupPool
    k2 := by rw [hrdx]; exact hk
    cursors := hcu
    nodup := hnd
    fits := by rw [hrdx]; exact hfit }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
