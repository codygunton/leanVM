module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.CheckAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoWalk
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the walk to iteration `k`

- `Walked.core`: the runtime, the blocks and the objects after a walk that stopped;
- `pred_move`: the prediction in memory across a step that keeps the frame's words and the function's own blocks;
- `AwR`: the walk's return (1134), any outcome; `check_call`: from 1123 to there;
- `AwI`: the facts at 1134 after a walk that stopped, where the steps of iteration `k` start (`AwR.stopped`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk execInterp toExecStop)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.SegRun.Own (wordOf_8)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.WalkMem (StopAtE LanesPin)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)

@[expose] public section

/-- What the check's leaf writes: the return address, the stop. -/
def limChk : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1752, 1776)]

/-- The ghosts at 1134 that the walk's memory gives. -/
def resAw : List (Nat × Nat × Nat) := [(0, 1032, 221), (0, 1040, 222), (4, 8, 223), (4, 16, 224), (4, 272, 225), (4,
    280, 226)]

/-- **At 1134 the steps of iteration `k` start** (`X`): the walk stopped at `w`, its result `Ok(true)`. -/
structure AwI [Host] (X : Px a2Fx) (c : Ctx) (p : Prediction Arg) (n : Nat) (hc hd ha : VecHdr) (fb : List Region) (k : Nat)
    (w : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  ok : X.Ok
  ctx : X.c = c
  it : X.it = itOf c
  own : X.own = chkOwn hc hd ha fb
  gs : ChkG c p n fb X.g0
  g220 : X.g0 220 = BitVec.ofNat 64 k
  core : PCore X.c w es X.bl X.own X.tb X.σ0 X.d0
  pred : PredL X hc hd ha p
  run : ∃ hs, RunG X w hs
  g221 : X.g0 221 = BitVec.ofNat 64 (2 ^ 64 - 1)
  g222 : (X.g0 222).toNat % 256 = 1
  atAw : X.At aw [] (fun g _ ↦ g = X.g0) g st

/-- **The return of the walk to iteration `k`** (1134) from the check at `u`, the walk's outcome any. -/
structure AwR [Host] [LanesPin] (c : Ctx) (p : Prediction Arg) (n : Nat) (hc hd ha : VecHdr) (fb : List Region) (k : Nat) (u : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  gs : ChkG c p n fb g
  g220 : g 220 = BitVec.ofNat 64 k
  after : ∃ bl σ tb d, Disjoint (bl ++ chkOwn hc hd ha fb) ∧ At2 c.k c.m0 frameSize (Out c) NoH aw
    (AfterWalk c (itOf c) u es (toExecStop (p.stop k)) σ bl (chkOwn hc hd ha fb) tb limChk d) g st c.rel
  pred : PredAt st.data.dmem (c.R + 328#64) hc hd p
  args : ArgsAt st.data.dmem (c.R + 384#64) ha p.args

end

public section

/-- The check's leaf: the walk's registers, its stop. -/
theorem chk_leaf : WalkRegs wChk.S0 ∧ writesWithin wChk.S0 limChk = true ∧ FrLim limChk ∧ stFree none chk.S = true ∧
    Ends.writesWords wChk.S0.mem [(0, 1752, 8, .var 200), (0, 1760, 4, .un .trunc .W32 (.var 219)), (0, 1768, 8, .var 220)] =
      true ∧
    callOk2 [] [] resAw (chk.withRet 1134) aw 13 wChk.S0 limChk [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)] [] =
      true ∧
    ((chk.withRet 1134).dirty ++ limChk ++ [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]).all
      (covered [] (exOf [] resAw) (chk.withRet 1134) aw) = true := by
  decide +kernel

variable [Host] {c : Ctx} {p : Prediction Arg} {n k : Nat} {hc hd ha : VecHdr} {fb bl own nb : List Region} {u w :
    WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {g : Nat → BitVec 64} {st : MachineState} {σ σ' : RtState} {tb tb' : Option GPowHdr}
  {m m' : MachineData} {d d' : DataMem} {stop : ProverAsm.Model.Execute.Stop}

omit [Host] in
/-- A word's halves. -/
theorem word_halves {a : BitVec 64} {x y : Nat} (h : WordAt d a 8 (x + 2 ^ 32 * y)) (hx : x < 2 ^ 32) :
    WordAt d a 4 x ∧ WordAt d (a + 4#64) 4 y := by
  have h4 : wordOf d a 4 < 2 ^ 32 := wordOf_lt_pow _ _ 4
  have h8 := (wordOf_8 d a).symm.trans h.2
  refine ⟨⟨fun i hi ↦ h.1 i (by omega), by omega⟩, fun i hi ↦ ?_, by omega⟩
  rw [BitVec.add_assoc, show 4#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (4 + i) from (BitVec.ofNat_add 4 i).symm]
  exact h.1 (4 + i) (by omega)

/-- **After a walk that stopped at `w`**: the runtime, the blocks, the objects. -/
theorem Walked.core [LanesPin] (hW : Walked c u es stop σ σ' bl own nb tb tb' m m') (hd : Disjoint (bl ++ own))
    (hP : PoolAt c σ tb (bl ++ own) m.dmem) (hit : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat)
    (hw : ProverAsm.Model.Execute.walk c.plan stop u.2.2 u.1 u.2.1 = .ok (true, w.1, w.2.1, w.2.2)) :
    PCore c w (es ++ walkEmits c.plan c.prog stop u.2.2 u.1 u.2.1) nb own tb' σ' m'.dmem ∧
      WordAt m'.dmem (c.R + 1024#64) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (c.R + 1024#64 + 8#64) 1 1 := by
  have hB := hW.back
  have hr := hW.res
  rw [hw] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  have hcomm : ∀ b, b ∈ nb ++ own ↔ b ∈ own ++ nb := fun b ↦ by simp only [List.mem_append]; exact or_comm
  obtain ⟨-, d2, d3⟩ := LoopEntry.disjoint_append_iff.mp hd
  have d1 := (LoopEntry.disjoint_append_iff.mp hB.disj).1
  refine ⟨⟨Merge.Sofar.congr hB.after hcomm, LoopEntry.disjoint_append_iff.mpr ⟨d1, d2, fun a ha b hb ↦ ?_⟩,
    (hW.pool hP hit).sub fun b hb ↦ (hcomm b).1 hb, going_of_pre h3⟩, h1, h2⟩
  -- an object's new block is none of the function's own
  have hbσ := hB.before.live_of_lv (List.mem_append_right bl hb)
  refine apart_of_inRange (hB.after.apart.2.2 a (hB.after.live_of_lv (List.mem_append_right _ ha))).2.2.2.2.1
    (hB.before.apart.2.2 b hbσ).2.2.2.2.1 fun q hq hq' ↦ ?_
  have hs := hB.before.live_safe hbσ hq'
  have hbl : ∀ r ∈ bl, ¬ InRange r.1 r.2 q := fun r hr hin ↦
    not_inRange_both (d3 r hr b hb) (hB.before.apart.2.2 r (hB.before.live_of_lv (List.mem_append_left _ hr))).2.1
      (hB.before.apart.2.2 b hbσ).2.1 hin hq'
  rcases hB.src a (List.mem_append_left _ ha) with h | h
  · exact hbl a h hq
  · rcases h q hq with h | h | ⟨r, hr, hin⟩
    · exact hs.1.1 h
    · exact isSome_isNone hs.1.2 h
    · exact hbl r hr hin

omit [Host] in
/-- **The prediction across a step** that keeps the frame's words and the own blocks. -/
theorem pred_move [Host] {R : BitVec 64} (hP : PredAt d (R + 328#64) hc hd p) (hA : ArgsAt d (R + 384#64) ha p.args)
    (hf : AgreeAt d d' (R + 328#64) 96) (ho : ∀ q, InRegions (chkOwn hc hd ha fb) q → d'.get? q = d.get? q) :
    PredAt d' (R + 328#64) hc hd p ∧ ArgsAt d' (R + 384#64) ha p.args := by
  have hv : ∀ {a : BitVec 64} {h : VecHdr} {len size : Nat}, VecHdrAt d a h len → h.block size ⊆ chkOwn hc hd ha fb →
      ∀ i < len, AgreeAt d d' (h.ptr + BitVec.ofNat 64 (size * i)) size := fun hv hB i hi j hj ↦
    let ⟨r, hr, hin⟩ := vec_elem_in hv hi hj
    ho _ ⟨r, hB hr, hin⟩
  refine ⟨hP.agree hf (hv hP.cursors chkOwn_sub.1)
    (hv hP.dcurs chkOwn_sub.2.1), hA.agree (fun i hi ↦ ?_)
      (hv hA.hdr chkOwn_sub.2.2)⟩
  have h := hf (56 + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc R,
    show (328#64 + BitVec.ofNat 64 56 : BitVec 64) = 384#64 from rfl] at h

/-- The prediction's bytes in the frame at a template of the part. -/
theorem predW_bytes {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 frameSize (Out c) NoH A
    P g st c.rel)
    {i' ret' : Nat} {regs' : List (Reg64 × Sym)} {words' : List Write} {vregs' : List (RegMm × List Sym)}
    (hAe : A = sc i' regs' words' (vregs := vregs') (ret := ret')) (hw : predW ⊆ A.words) :
    ∀ i < 12, ∀ j < 8, st.data.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (336 + 8 * i + j)) = some (Sym.byteOf (g (207 +
        i)) j) :=
  fun i hi j hj ↦ by
    have h := sc_known hA (hw (predW_mem i hi)) hj
    rw [show (A.envAt c.k g st.data).base 0 = c.R - 8#64 from (sc_at hA hAe).2] at h
    exact h

omit [Host] in
/-- The prediction's bytes in the frame are the same where its words' ghosts are. -/
theorem predW_agree [Kraken.Labels] {R : BitVec 64} {g1 g2 : Nat → BitVec 64}
    (b1 : ∀ i < 12, ∀ j < 8, d.get? (R - 8#64 + BitVec.ofNat 64 (336 + 8 * i + j)) = some (Sym.byteOf (g1 (207 + i)) j))
    (b2 : ∀ i < 12, ∀ j < 8, d'.get? (R - 8#64 + BitVec.ofNat 64 (336 + 8 * i + j)) = some (Sym.byteOf (g2 (207 + i)) j))
    (hg : ∀ i < 12, g2 (207 + i) = g1 (207 + i)) : AgreeAt d d' (R + 328#64) 96 := fun i hi ↦ by
  have e : R + 328#64 + BitVec.ofNat 64 i = R - 8#64 + BitVec.ofNat 64 (336 + 8 * (i / 8) + i % 8) := by
    rw [show 336 + 8 * (i / 8) + i % 8 = 8 + (328 + i) by omega, BitVec.ofNat_add 8, BitVec.ofNat_add 328,
      ← BitVec.add_assoc, BitVec.sub_add_cancel, ← BitVec.add_assoc]
  rw [e, b1 _ (by omega) _ (Nat.mod_lt _ (by decide)), b2 _ (by omega) _ (Nat.mod_lt _ (by decide)), hg _ (by omega)]

/-- **A word that a template of the part keeps**, in its region. -/
theorem word_eval {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 frameSize (Out c) NoH A P
    g st c.rel)
    {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ A.words) {b : BitVec 64} {N : Nat} (hr : (A.regions g)[r]? =
        some (b, N)) :
    WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval (A.envAt c.k g st.data)).toNat := by
  refine wordAt8_of fun i hi ↦ ?_
  have h := sc_known hA hw hi
  rw [show (A.envAt c.k g st.data).base r = b from Env.base_eq (n := N) hr] at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

/-- A ghost's word that a template of the part keeps. -/
theorem word_at {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g
    st c.rel)
    {r o j : Nat} (hw : (⟨r, o, 8, .var j⟩ : Write) ∈ A.words) {b : BitVec 64} {N : Nat} (hr : (A.regions g)[r]? =
        some (b, N)) :
    WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 (g j).toNat :=
  word_eval hA hw hr

omit [Host] in
/-- A ghost from its word. -/
theorem ghost_of {a x : BitVec 64} {v : Nat} (h : WordAt d a 8 x.toNat) (h' : WordAt d a 8 v) : x = BitVec.ofNat 64 v := by
  rw [← h'.2, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The `Run`'s ghosts at 1134.** -/
theorem runG_of {X : Px a2Fx} (hC : PCore X.c w es X.bl X.own X.tb X.σ0 X.d0) (h1 : WordAt X.d0 (X.c.ra + 8#64) 8
    (X.g0 223).toNat)
    (h2 : WordAt X.d0 (X.c.ra + 16#64) 8 (X.g0 224).toNat) (h3 : WordAt X.d0 (X.c.ra + 272#64) 8 (X.g0 225).toNat)
    (h4 : WordAt X.d0 (X.c.ra + 280#64) 8 (X.g0 226).toNat) : ∃ hs, RunG X w hs := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, -, hR, -, -, -, -, -, hbl, -⟩ := hC.going.objs.objs
  have hv : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have lt4 : ∀ {a : BitVec 64} {v : Nat}, WordAt X.d0 a 4 v → v < 2 ^ 32 := fun h ↦ h.2 ▸ wordOf_lt_pow _ _ 4
  have hadd : ∀ a b : Nat, X.c.ra + BitVec.ofNat 64 a + BitVec.ofNat 64 b = X.c.ra + BitVec.ofNat 64 (a + b) := fun a b ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hs, hR.streams, fun b hb ↦ ?_, fun i hi ↦ ?_, (ghost_of h1 hR.streams.2.1).trans (hv _), ghost_of h2
      hR.streams.2.2.1,
    ⟨w.2.1.pc, lt4 hR.pc, ?_⟩, ⟨wordOf X.d0 (X.c.ra + 284#64) 4, wordOf_lt_pow _ _ 4, ?_⟩, lt4 hR.fp, lt4 hR.nextFree⟩
  · rw [hbl]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))
  · have h := (hR.stream i hi).next
    rwa [BitVec.add_assoc, show BitVec.ofNat 64 (40 * i) + 32#64 = BitVec.ofNat 64 (40 * i + 32) from
      (BitVec.ofNat_add (40 * i) 32).symm] at h
  · refine ghost_of h3 (word_pair hR.pc ?_)
    exact (hadd 272 4).symm ▸ hR.fp
  · refine ghost_of h4 (word_pair hR.nextFree ⟨fun i hi ↦ ?_, ?_⟩)
    · rw [show X.c.ra + 280#64 + 4#64 + BitVec.ofNat 64 i = X.c.ra + 280#64 + BitVec.ofNat 64 (4 + i) by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
      exact h4.1 (4 + i) (by omega)
    · rw [show X.c.ra + 280#64 + 4#64 = X.c.ra + 284#64 from hadd 280 4]

/-- **`check_cut` with the return** of the walk. -/
theorem check_cut_back [LanesPin] (G : Lib c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u es) g st c.rel) (hk : k < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧
      Eventually (step1 Host.exe) (fun st' ↦ (WalkBack c u (toExecStop (p.stop k)) w st' ∧ ∃ g', AwR c p n hc hd ha fb k u es g' st') ∨ Stp st') w) st := by
  obtain ⟨hG, h220, hdf, bl, σ, tb, hC, hP, hAr⟩ := hA.p
  obtain ⟨hregs, hwr, hlim, hS, hww, hok, hcv⟩ := chk_leaf
  have hg := hG.base
  have hso := hC.sofar
  have hL := G.layout
  have hpre := hC.pre G.pre hL
  have hAr' : (chk.withRet 1134).regions g = baseRegions c :=
    (hg.regions 1123 _ _ [] [] [] [] _ 1134 [] [] []).trans (List.append_nil _)
  have hA' := At2.withRet hA hS 1134
  refine At2.walkRetB G.placed hA hS wChk 1134 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have h0 : ((chk.withRet 1134).envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := by
    show ((chk.withRet 1134).regions g)[0]? = _
    rw [hAr']; rfl
  -- the stop's words
  have hpc32 : p.pc < 2 ^ 32 := by rw [← hP.pc.2]; exact wordOf_lt_pow _ _ 4
  have hst32 : p.stream < 2 ^ 32 := by rw [← hP.stream.2]; exact wordOf_lt_pow _ _ 4
  have hstp : StopAtE st1.data.dmem (Ctx.R c + 1744#64) (toExecStop (p.stop k)) := by
    have w0 := Ends.Match.word_written hm1 hww (r := 0) (o := 1752) (n := 8) (v := .var 200) (by simp) h0 (by decide)
    have w1 := Ends.Match.word_written hm1 hww (r := 0) (o := 1760) (n := 4) (v := .un .trunc .W32 (.var 219)) (by simp) h0
      (by decide)
    have w2 := Ends.Match.word_written hm1 hww (r := 0) (o := 1768) (n := 8) (v := .var 220) (by simp) h0 (by decide)
    have e200 : (g 200).toNat % 256 ^ 8 = 2 + 2 ^ 32 * p.pc := by
      rw [hG.g200, BitVec.toNat_ofNat]
      omega
    have e219 : (Sym.eval ((chk.withRet 1134).envAt c.k g st.data) (.un .trunc .W32 (.var 219))).toNat % 256 ^ 4 =
        p.stream := by
      show (UnOp.apply .trunc .W32 (g 219)).toNat % 256 ^ 4 = _
      rw [hG.g219]
      simp only [UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_ofNat, Width.bits]
      omega
    have e220 : (g 220).toNat % 256 ^ 8 = k := by
      rw [h220, BitVec.toNat_ofNat]
      omega
    have add : ∀ a b : Nat, c.R + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.R + BitVec.ofNat 64 (a + b) := fun a b ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [Merge.frame_add c 1744, show (Sym.eval ((chk.withRet 1134).envAt c.k g st.data) (.var 200)).toNat % 256 ^ 8 =
      2 + 2 ^ 32 * p.pc from e200] at w0
    rw [Merge.frame_add c 1752, e219] at w1
    rw [Merge.frame_add c 1760, show (Sym.eval ((chk.withRet 1134).envAt c.k g st.data) (.var 220)).toNat % 256 ^ 8 =
      k from e220] at w2
    obtain ⟨a1, a2⟩ := word_halves w0 (by decide)
    exact ⟨a1, a2, (add 1744 8).symm ▸ w1, (add 1744 16).symm ▸ w2⟩
  refine .done _ ⟨at_walk G.pre hL hA' (fun _ _ ↦ by rw [hAr']) hpre hso hdf hm1 hregs hwr hlim hpc1 hstp, (walk_call_back G.pre hL hwalk G.pre.table.1 (i' := 1134) (ret' := 0) (B := aw) rfl hg hA'
    (fun _ _ ↦ by rw [hAr']) hpre hso (fun b hb hm ↦ not_apart_self (hC.pos (List.mem_append_right _ hb))
      ((List.pairwise_append.mp hC.apart.2).2.2 b hm b hb)) hdf hm1 hregs hwr hlim (by decide) hC.site hpc1 hstp
    (fun r b n hr h ↦ by
      rw [hAr', List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h)
    (σs := []) (res := []) (resM := resAw) (by decide) (by decide) hok hcv).bind fun st2 h2 ↦ h2.elim (fun ⟨h2, hb⟩ ↦ ?_)
      fun h2 ↦ .done _ (.inr h2)⟩
  -- the walk's return
  obtain ⟨g', hg'⟩ : ∃ g', g' = gC [] [] resAw ((chk.withRet 1134).envAt c.k g st.data) st2.data := ⟨_, rfl⟩
  rw [← hg'] at h2
  have gk : ∀ j, (exOf [] resAw).contains j = false → g' j = g j := fun j hj ↦ by
    rw [hg']
    exact gC_gok [] [] resAw ((chk.withRet 1134).envAt c.k g st.data) st2.data j hj
  have g220 : g' 220 = BitVec.ofNat 64 k := (gk 220 (by decide)).trans h220
  have gkp : ∀ i < 12, g' (207 + i) = g (207 + i) := fun i hi ↦ gk _ (by
    have : ∀ i < 12, (exOf [] resAw).contains (207 + i) = false := by decide
    exact this i hi)
  obtain ⟨hB2, m1, σ', nb, tb', hl, hW, hP1⟩ := h2.p
  have hG' : ChkG c p n fb g' := by
    have k1 : ∀ j ∈ [200, 201, 202, 203, 204, 205, 206, 219], g' j = g j := fun j hj ↦ gk j (by revert j; decide)
    exact ⟨hB2, (k1 200 (by decide)).trans hG.g200, (k1 201 (by decide)).trans hG.g201, (k1 202 (by decide)).trans hG.g202,
      (k1 203 (by decide)).trans hG.g203, (k1 204 (by decide)).trans hG.g204, (k1 219 (by decide)).trans hG.g219,
      by rw [k1 205 (by decide), k1 206 (by decide)]; exact hG.flag0, by rw [k1 205 (by decide)]; exact hG.flag1⟩
  -- the prediction, in the call's memory
  have b1 := predW_bytes hA (i' := 1123) (ret' := 0) rfl (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ h)))
  have b2 := predW_bytes h2 (i' := 1134) (ret' := 0) (vregs' := []) rfl (fun _ h ↦ List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_right _ h)))
  have hf : AgreeAt st.data.dmem st2.data.dmem (c.R + 328#64) 96 := predW_agree b1 b2 gkp
  have ho : ∀ q, InRegions (chkOwn hc hd ha fb) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q ⟨b, hb, hin⟩ ↦
    (hW.back.own_same hL hC.apart q ⟨b, hb, hin⟩).trans
      (hl.out q (hso.live_safe (hso.live_of_lv (List.mem_append_right _ hb)) hin).2)
  obtain ⟨p1, p2⟩ := pred_move hP hAr hf ho
  exact .done _ (.inl ⟨hb, g', hG', g220, ⟨bl, σ, tb, _, hC.apart, h2⟩, p1, p2⟩)

/-- **From 1123 to the call of the walk to iteration `k`**, and from there to its return (1134), or the run stops. -/
theorem check_cut [LanesPin] (G : Lib c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u es) g st c.rel) (hk : k < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AwR c p n hc hd ha fb k u es g' st') ∨ Stp st') w) st :=
  (check_cut_back G hwalk hA hk).mono fun _ ⟨a, h⟩ ↦ ⟨a, h.mono fun _ h ↦ h.imp_left And.right⟩

/-- **The check's walk** (1123 to 1134): it stops at iteration `k`, or the run stops. -/
theorem check_call [LanesPin] (G : Lib c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u es) g st c.rel) (hk : k < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AwR c p n hc hd ha fb k u es g' st') ∨ Stp st') st :=
  (check_cut G hwalk hA hk).bind fun _ h ↦ h.2

/-- **The walk stopped** at `w`: the facts for iteration `k`'s steps. -/
theorem AwR.stopped [LanesPin] (G : Lib c) {g' : Nat → BitVec 64} {st2 : MachineState} (h : AwR c p n hc hd ha fb k u es g' st2)
    (hw : Walk (execInterp c.plan) (p.stop k) u (.ok (true, w))) :
    ∃ X, AwI X c p n hc hd ha fb k w (es ++ walkEmits c.plan c.prog (toExecStop (p.stop k)) u.2.2 u.1 u.2.1) g' st2 := by
  obtain ⟨hG', g220, ⟨bl, σ, tb, d, hdj, h2⟩, p1, p2⟩ := h
  obtain ⟨hB2, m1, σ', nb, tb', hl, hW, hP1⟩ := h2.p
  have hR : aw.regions g' = baseRegions c := (hB2.regions 1134 _ _ [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)
  have hit : WordAt st2.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat := (sc_headSlots h2 (C := aw) rfl hB2).inTask
  have hx : ProverAsm.Model.Execute.walk c.plan (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 = .ok (true, w.1, w.2.1, w.2.2) :=
    walk_eq hw
  obtain ⟨hC2, r1, r2⟩ := Walked.core (w := w) hW hdj hP1 hit hx
  have b2 := predW_bytes h2 (i' := 1134) (ret' := 0) (vregs' := []) rfl (fun _ h ↦ List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_right _ h)))
  -- the ghosts of the result and the `Run`
  have hfr : ∀ {o j : Nat}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ aw.words → WordAt st2.data.dmem (c.R + BitVec.ofNat 64
      o) 8 (g' j).toNat :=
    fun {o j} hw ↦ by
      have h := word_at h2 hw (b := c.R - 8#64) (N := 2456) (by rw [hR]; rfl)
      rwa [Merge.frame_add] at h
  have h4 : (aw.regions g')[4]? = some (c.ra, 288) := by rw [hR]; rfl
  obtain ⟨X, hX⟩ : ∃ X : Px a2Fx, X = px a2Fx c (itOf c) g' tb' nb (chkOwn hc hd ha fb) σ' st2.data.dmem := ⟨_, rfl⟩
  have hXok : X.Ok := hX ▸ hC2.ok G hB2 fun j hj ↦ decide_eq_true (.inl (by omega))
  refine ⟨X, ?_⟩
  subst hX
  exact {
    ok := hXok
    ctx := rfl
    it := rfl
    own := rfl
    gs := hG'
    g220 := g220
    core := hC2
    pred := ⟨p1, p2, chkOwn_sub.1, chkOwn_sub.2.1,
      chkOwn_sub.2.2, b2⟩
    run := runG_of hC2 (word_at h2 (by decide) h4) (word_at h2 (by decide) h4) (word_at h2 (by decide) h4) (word_at h2
        (by decide) h4)
    g221 := ghost_of (hfr (o := 1024) (j := 221) (by decide)) r1
    g222 := by
      have h := hfr (o := 1032) (j := 222) (by decide)
      have e : c.R + 1024#64 + 8#64 = c.R + BitVec.ofNat 64 1032 := by rw [BitVec.add_assoc]; rfl
      rw [e] at r2
      have b1 := ProverX64V3Clmul.Hints.get?_of_wordAt h (i := 0) (by decide)
      have b2 := ProverX64V3Clmul.Hints.get?_of_wordAt r2 (i := 0) (by decide)
      have b3 := congrArg UInt8.toNat (Option.some.inj (b1.symm.trans b2))
      simpa using b3
    atAw := hC2.at0 h2 hW.df rfl }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
