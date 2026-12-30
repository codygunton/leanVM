module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellSlot3
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Spec
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s prologue's contract

`cellPre_spec`: `CellPreSpec` from `Cell`'s entry (`cellEnt`, 6574): the event (`cell_ev`), `Mid`
at `.LBB520_1072` (6622, `mid_step`), the slot of `a2` re-based there (`slot2`), `Mid` at
directive 7005, the slot of `a3` re-based there (`slot3`), and at a tail's entry `Mid` and
`TailPre`'s words and registers from the tail's cut.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre gE)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

/-- **A frame word's value** at a cut, as a ghost's number. -/
theorem ghost_toNat {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j x : Nat}
    (h : g j = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    ((Sym.var j).eval (B.envAt k g d)).toNat = x := by
  show (g j).toNat = x
  rw [h, toNat_ofNat_lt hx]

/-- **A lane's value** at a cut. -/
theorem lane_toNat {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {l : UInt64}
    (h : g j = l.toBitVec) : ((Sym.var j).eval (B.envAt k g d)).toNat = l.toNat := by
  show (g j).toNat = _
  rw [h]; rfl

/-- **`Cell`'s prologue's contract.** -/
theorem cellPre_spec (hR : E.Ok) (hF : E.Full) (hp : Placed code k) (hI : HIn E c.toHCtx) (hop : OpPre c) (hO : OverE E c.rt c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) : CellPreSpec E k c := by
  intro W hW H hroom _ st hA0
  subst hW
  obtain ⟨g0, hA⟩ := hA0
  have ha2 : W.a2 < 2 ^ 28 := a2_lt H
  have ha3 : W.a3 < 2 ^ 28 := a3_lt H
  have hv64 : W.v32 < 2 ^ 64 := by have := FrameAddress.wordAt_lt H.a2W8; simpa using this
  obtain ⟨r15a, r15b, r15t, dPre, dRd, dT⟩ := r15_cells
  obtain ⟨-, -, -, -, rspP, -, -, -, -, rspR, -, -, -, -, rspT⟩ := rsp_cells
  refine (cell_ev hR hF (H.pre.toMid.hin hop hI H.step (hroom.mono (by decide) (by decide))) hp hG H hA).bindR fun st1 h ↦ ?_
  rcases h with ⟨⟨g1, hP⟩, hown1⟩ | h
  swap
  · exact .done _ (.inr h)
  have hr1 : Room E (cellS1 W.s W.a2 W.a3) 1 1 :=
    (hroom.uses (n := 1) (k := 1) (r := 3) (j := 0) (linkEvent_uses W.s W.a2 W.a3)).mono (by decide) (by decide)
  /- `Mid` at 6622. -/
  obtain ⟨hg1, hdf1, hst1⟩ := hP.p
  have hw1 := wgh hg1
  have K1 := keeps_cellS1 W.s W.a2 W.a3
  have M1 : Mid W.c (cellS1 W.s W.a2 W.a3) st1.data :=
    mid_step H.pre.toMid H.step H.rows H.on H.frame H.lk H.rowsOff (X := px W) rfl
      (by decide) (rest := []) rfl rspP r15a dPre hP hg1 hdf1 hst1 K1 (cellS1_core _ _ _)
  /- The slot of `a2`, re-based at 6622. -/
  obtain ⟨σ2, h2, tb2, hs2, hra2, hOn2, hF2, hlk2, hro2⟩ := M1.step
  obtain ⟨X2, hX2⟩ : ∃ X2 : PCtx, X2 = cellX W.c σ2 h2 (cellS1 W.s W.a2 W.a3) tb2 st1.data W.a2
      (putEx W.a3 W.v32) := ⟨_, rfl⟩
  have hd2 : X2.d = W.c.toHCtx.at σ2 h2 (cellS1 W.s W.a2 W.a3) tb2 st1.data := by rw [hX2]; rfl
  have hex2 : X2.ex = putEx W.a3 W.v32 := by rw [hX2]; rfl
  have ht2 : X2.t = W.a2 := by rw [hX2]; rfl
  have HX2 : HFrame X2.d := by
    rw [hd2]; exact ⟨M1.rsp, hOn2, M1.align, hF2, hlk2, ownPaged_of_own M1.ownPaged M1.own⟩
  have HL2 : LPre X2 fr2 cellOs :=
    { toHFrame := HX2, ex := exOk_putEx hex2, tlt := by rw [ht2]; exact ha2,
      frIn := PutKit.frIn_of HX2 (by decide), osOk := by decide }
  obtain ⟨pRdi, pRsi, pR9, pW24, pW32, pW48⟩ := pre2_facts
  have b1 : (pre2.envAt k g1 st1.data).base 1 = W.c.sa := by
    rw [(PutKit.base_rs (k := k) (B := pre2) (rest := []) rfl).2, hg1.sa]; rfl
  have I2 : SlotIn X2.d W.a3 W.v32 := by
    rw [hd2]
    exact {
      rdi := by
        show st1.data.regs.get64 .rdi = _
        rw [hP.m.regs .rdi _ pRdi]
        show (pre2.envAt k g1 st1.data).base 1 + BitVec.ofInt 64 0 = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      rsi := by
        show st1.data.regs.get64 .rsi = _
        rw [hP.m.regs .rsi _ pRsi]
        exact hw1.v32
      r9 := by
        show st1.data.regs.get64 .r9 = _
        rw [hP.m.regs .r9 _ pR9]
        exact Arith.Put.u32v_eval (show (pre2.envAt k g1 st1.data).vars 56 = _ from hw1.a3)
          (by omega)
      own := by
        show OwnRegs (cellS1 W.s W.a2 W.a3).seg.own st1.data
        rw [K1.own]; exact hown1
      segW := M1.segW
      a2W8 := frame_wordP (X := px W) (o := 32) (rest := []) rfl hP hg1 pW32
        (ghost_toNat hw1.v32 hv64) (by simpa using hv64)
      a3W := frame_wordP (X := px W) (o := 24) (rest := []) rfl hP hg1 pW24 (x := W.a3) (by
        show (Sym.un (.bytes 0 4) .W64 (.var 56) |>.eval (pre2.envAt k g1 st1.data)).toNat = _
        rw [Arith.Put.u32v_eval (show (pre2.envAt k g1 st1.data).vars 56 = _ from hw1.a3)
          (by omega), toNat_ofNat_lt (by omega)]) (by omega)
      a3W48 := frame_wordP (X := px W) (o := 48) (rest := []) rfl hP hg1 pW48
        (ghost_toNat hw1.a3 (by omega)) (by omega) }
  have hst1e : st1 = ⟨X2.d.m0, Host.addrOf (k + sl2.i)⟩ := by
    rw [hd2, show sl2.i = pre2.i from rfl, ← hP.pc]; rfl
  have hA2 := sl2_at (k := k) HX2 hex2 ha3 (by rw [hd2]; exact hdf1) I2
  rw [← hst1e] at hA2
  have hv2 : W.v32 % 2 ^ 32 = X2.t := by rw [ht2]; exact H.v32a
  refine (slot2 hR hF (by rw [hd2]; exact M1.hin hop hI hs2 hr1) hp (by rw [hd2]; exact hO) HL2 hex2 hv2 hA2).bindR fun st2 h ↦ ?_
  rcases h with ⟨⟨g2, hRd, h27⟩, hown2⟩ | h
  swap
  · exact .done _ (.inr h)
  /- `Mid` at 7005. -/
  obtain ⟨⟨hg2, hdf2, hst2⟩, hOW2⟩ := hRd.p
  have g63 : g2 63 = BitVec.ofNat 64 W.v32 :=
    hg2.ex (63, BitVec.ofNat 64 W.v32) (by rw [hex2]; simp [putEx])
  have g56 : g2 56 = BitVec.ofNat 64 W.a3 :=
    hg2.ex (56, BitVec.ofNat 64 W.a3) (by rw [hex2]; simp [putEx])
  have hs1 : X2.d.s = cellS1 W.s W.a2 W.a3 := by rw [hd2]; rfl
  rw [hs1, ht2] at hst2 h27
  rw [hs1] at hown2
  have hsl2 : GetKit.slAt X2.d.s X2 = (cellS1 W.s W.a2 W.a3).slot W.a2 := by
    show X2.d.s.slot X2.t = _; rw [hs1, ht2]
  have M2 : Mid W.c ((cellS1 W.s W.a2 W.a3).slot W.a2).2 st2.data :=
    mid_step M1 hs2 hra2 hOn2 hF2 hlk2 hro2 hd2 (fr := fr2) (by decide) (rest := []) rfl rspR
      r15b dRd hRd hg2 hdf2 hst2 (keeps_slot _ _) (SegMem.slot_core _ _)
  /- The slot of `a3`, re-based at 7005. -/
  obtain ⟨σ3, h3, tb3, hs3, hra3, hOn3, hF3, hlk3, hro3⟩ := M2.step
  obtain ⟨X3, hX3⟩ : ∃ X3 : PCtx, X3 = cellX W.c σ3 h3 ((cellS1 W.s W.a2 W.a3).slot W.a2).2 tb3
      st2.data W.a3 (ex3 W.a3 W.v32 ((cellS1 W.s W.a2 W.a3).slot W.a2).1) := ⟨_, rfl⟩
  have hd3 : X3.d = W.c.toHCtx.at σ3 h3 ((cellS1 W.s W.a2 W.a3).slot W.a2).2 tb3 st2.data := by
    rw [hX3]; rfl
  have hex3 : X3.ex = ex3 W.a3 W.v32 ((cellS1 W.s W.a2 W.a3).slot W.a2).1 := by rw [hX3]; rfl
  have ht3 : X3.t = W.a3 := by rw [hX3]; rfl
  have HX3 : HFrame X3.d := by
    rw [hd3]; exact ⟨M2.rsp, hOn3, M2.align, hF3, hlk3, ownPaged_of_own M2.ownPaged M2.own⟩
  have HL3 : LPre X3 fr3 cellOs :=
    { toHFrame := HX3, ex := exOk_ex3 hex3, tlt := by rw [ht3]; exact ha3,
      frIn := PutKit.frIn_of HX3 (by decide), osOk := by decide }
  obtain ⟨dRdi, dRbp, dR12, dR9, dW24, dW32, dW48, dW528, dW536, dW544⟩ := rd2_facts
  have hR2 : X2.d.R = W.c.R := by rw [hd2]; rfl
  have b1' : (rd2.envAt k g2 st2.data).base 1 = W.c.sa := by
    rw [(PutKit.base_rs (k := k) (B := rd2) (rest := []) rfl).2, hg2.sa, hd2]; rfl
  have I3 : SlotIn3 X3.d W.a2 W.a3 W.v32 ((cellS1 W.s W.a2 W.a3).slot W.a2).1 := by
    rw [hd3]
    have e24 := frame_wordP (X := X2) (o := 24) (rest := []) rfl hRd hg2 dW24
      (ghost_toNat g56 (by omega)) (by omega)
    have e32 := frame_wordP (X := X2) (o := 32) (rest := []) rfl hRd hg2 dW32
      (ghost_toNat g63 hv64) (by simpa using hv64)
    have e48 := frame_wordP (X := X2) (o := 48) (rest := []) rfl hRd hg2 dW48
      (ghost_toNat g56 (by omega)) (by omega)
    have e528 := frame_wordP (X := X2) (o := 528) (rest := []) rfl hRd hg2 dW528
      (lane_toNat hOW2.1) (by simpa using UInt64.toNat_lt_size _)
    have e536 := frame_wordP (X := X2) (o := 536) (rest := []) rfl hRd hg2 dW536
      (lane_toNat hOW2.2.1) (by simpa using UInt64.toNat_lt_size _)
    have e544 := frame_wordP (X := X2) (o := 544) (rest := []) rfl hRd hg2 dW544
      (lane_toNat hOW2.2.2) (by simpa using UInt64.toNat_lt_size _)
    rw [hR2] at e24 e32 e48 e528 e536 e544
    rw [hsl2] at e528 e536 e544
    exact {
      rdi := by
        show st2.data.regs.get64 .rdi = _
        rw [hRd.m.regs .rdi _ dRdi]
        show (rd2.envAt k g2 st2.data).base 1 + BitVec.ofInt 64 0 = _
        rw [b1', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      rbp := by
        show st2.data.regs.get64 .rbp = _
        rw [hRd.m.regs .rbp _ dRbp]
        exact h27
      r12 := by
        show st2.data.regs.get64 .r12 = _
        rw [hRd.m.regs .r12 _ dR12, trunc_val (show (Sym.var 63).eval (rd2.envAt k g2 st2.data) = _
          from g63), H.v32a]
      r9 := by
        show st2.data.regs.get64 .r9 = _
        rw [hRd.m.regs .r9 _ dR9]
        exact g56
      own := by
        show OwnRegs ((cellS1 W.s W.a2 W.a3).slot W.a2).2.seg.own st2.data
        rw [ProverAsm.Model.Segments.SegMem.slot_ownR]; exact hown2
      segW := M2.segW
      a2W8 := e32
      a3W := e24
      a3W48 := e48
      c2W := wordE_of e528 e536 e544 }
  have hst2e : st2 = ⟨X3.d.m0, Host.addrOf (k + a3t.i)⟩ := by
    rw [hd3, show a3t.i = rd2.i from rfl, ← hRd.pc]; rfl
  have hA3 := a3t_at (k := k) HX3 hex3 ha3 H.v32a (by rw [hd3]; exact hdf2) I3
  rw [← hst2e] at hA3
  refine (slot3 hR hF (by rw [hd3]; exact M2.hin hop hI hs3 (hr1.same (.slot _ _))) hp (by rw [hd3]; exact hO) HL3 hex3 ht3 hA3).monoR fun st3 h ↦ ?_
  rcases h with ⟨i, hi, hpc, ⟨g3, hT⟩, hbr⟩ | h
  swap
  · exact .inr h
  /- At a tail's entry. -/
  obtain ⟨⟨hg3, hdf3, hst3⟩, hOW3⟩ := hT.p
  have hs2 : X3.d.s = ((cellS1 W.s W.a2 W.a3).slot W.a2).2 := by rw [hd3]; rfl
  rw [hs2, ht3] at hst3 hbr
  have hsl3 : GetKit.slAt X3.d.s X3 = ((cellS1 W.s W.a2 W.a3).slot W.a2).2.slot W.a3 := by
    show X3.d.s.slot X3.t = _; rw [hs2, ht3]
  obtain ⟨ow0, ow1, ow2⟩ := hOW3
  rw [hsl3] at ow0 ow1 ow2
  have M3 : Mid W.c (((cellS1 W.s W.a2 W.a3).slot W.a2).2.slot W.a3).2 st3.data :=
    mid_step M2 hs3 hra3 hOn3 hF3 hlk3 hro3 hd3 (fr := fr3) (by decide) (rest := []) rfl
      (rspT i hi) (r15t i hi) (dT i hi) hT hg3 hdf3 hst3 (keeps_slot _ _) (SegMem.slot_core _ _)
  obtain ⟨tRdi, tR12, tR9, tW24, tW32, tW48, tW528, tW536, tW544, tW192, tW200, tW208⟩ :=
    tail_facts i hi
  have hR3 : X3.d.R = W.c.R := by rw [hd3]; rfl
  have h63 : g3 63 = BitVec.ofNat 64 W.v32 :=
    hg3.ex (63, BitVec.ofNat 64 W.v32) (by rw [hex3]; simp [ex3])
  have h56 : g3 56 = BitVec.ofNat 64 W.a3 :=
    hg3.ex (56, BitVec.ofNat 64 W.a3) (by rw [hex3]; simp [ex3])
  have fw : ∀ {o n : Nat} {v : Sym}, (⟨0, o + 8, n, v⟩ : Write) ∈ (tailCut i).words →
      ∀ {x : Nat}, (v.eval ((tailCut i).envAt k g3 st3.data)).toNat = x → x < 256 ^ n →
      WordAt st3.data.dmem (W.c.R + BitVec.ofNat 64 o) n x := fun {o n v} hw {x} hx hxn ↦ by
    have := frame_wordP (X := X3) (rest := []) rfl hT hg3 hw hx hxn
    rwa [hR3] at this
  have b1'' : ((tailCut i).envAt k g3 st3.data).base 1 = W.c.sa := by
    rw [(PutKit.base_rs (k := k) (B := tailCut i) (rest := []) rfl).2, hg3.sa, hd3]; rfl
  have TP : TailPre W.c W.a2 W.a3 W.v32 (cellPre W.s W.a2 W.a3).2.2 st3.data :=
    { toMid := M3
      a2Lt := H.pre.a2Lt
      a3Lt := H.pre.a3Lt
      a2W8 := fw (o := 32) tW32 (ghost_toNat h63 hv64) (by simpa using hv64)
      v32a := H.v32a
      a3W := fw (o := 24) tW24 (ghost_toNat h56 (by omega)) (by omega)
      a3W48 := fw (o := 48) tW48 (ghost_toNat h56 (by omega)) (by omega)
      rdi := by
        show st3.data.regs.get64 .rdi = _
        rw [hT.m.regs .rdi _ tRdi]
        show ((tailCut i).envAt k g3 st3.data).base 1 + BitVec.ofInt 64 0 = _
        rw [b1'', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      r12 := by
        show (st3.data.regs.get64 .r12).toNat = _
        rw [hT.m.regs .r12 _ tR12, trunc_val (show (Sym.var 63).eval
          ((tailCut i).envAt k g3 st3.data) = _ from h63), H.v32a, toNat_ofNat_lt (by omega)]
      r9 := by
        show (st3.data.regs.get64 .r9).toNat = _
        rw [hT.m.regs .r9 _ tR9]
        exact ghost_toNat h56 (by omega) }
  have W2 : WordE st3.data.dmem (W.c.R + 528#64) (cellPre W.s W.a2 W.a3).1.word := by
    have l0 : g3 64 = ((cellS1 W.s W.a2 W.a3).slot W.a2).1.word.c0.lane.toBitVec :=
      hg3.ex (64, ((cellS1 W.s W.a2 W.a3).slot W.a2).1.word.c0.lane.toBitVec)
        (by rw [hex3]; simp [ex3])
    have l1 : g3 65 = ((cellS1 W.s W.a2 W.a3).slot W.a2).1.word.c1.lane.toBitVec :=
      hg3.ex (65, ((cellS1 W.s W.a2 W.a3).slot W.a2).1.word.c1.lane.toBitVec)
        (by rw [hex3]; simp [ex3])
    have l2 : g3 66 = ((cellS1 W.s W.a2 W.a3).slot W.a2).1.word.c2.lane.toBitVec :=
      hg3.ex (66, ((cellS1 W.s W.a2 W.a3).slot W.a2).1.word.c2.lane.toBitVec)
        (by rw [hex3]; simp [ex3])
    exact wordE_of (fw (o := 528) tW528 (lane_toNat l0) (by simpa using UInt64.toNat_lt_size _))
      (fw (o := 536) tW536 (lane_toNat l1) (by simpa using UInt64.toNat_lt_size _))
      (fw (o := 544) tW544 (lane_toNat l2) (by simpa using UInt64.toNat_lt_size _))
  have W3 : WordE st3.data.dmem (W.c.R + 192#64) (cellPre W.s W.a2 W.a3).2.1.word :=
    wordE_of (fw (o := 192) tW192 (lane_toNat ow0) (by simpa using UInt64.toNat_lt_size _))
      (fw (o := 200) tW200 (lane_toNat ow1) (by simpa using UInt64.toNat_lt_size _))
      (fw (o := 208) tW208 (lane_toNat ow2) (by simpa using UInt64.toNat_lt_size _))
  refine .inl ⟨W.v32, TP, ?_⟩
  rcases hbr with ⟨rfl, hw2⟩ | ⟨rfl, hw2, hw3⟩ | ⟨rfl, hw2, hw3⟩
  · exact .inl ⟨hpc, hw2, W2⟩
  · exact .inr (.inl ⟨hpc, hw2, hw3, W3⟩)
  · exact .inr (.inr ⟨hpc, hw2, hw3⟩)

end

#guard_axioms cellPre_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
