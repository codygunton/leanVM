module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellWalks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellEval
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowPut
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Event
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s event

From `Cell`'s entry (`cellEnt`, 6574), the own tests of `a2` and `a3`; unless both are own, the
event `Link(a2, a3)` pushed (`evS`, `evR`, `evSl`, `PutKit.Event`'s leaves); then `.LBB520_1072`
(`pre2`, 6622) with the machine `cellS1`, ECX and EDX the first own range (`OwnRegs`), which the
slot of `a2` reads.

The cuts are the write's piece's (`px W`), its frame range `24(%rsp)` (`frW`), the aligned frame
words `cellOs` (`lpreW`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre Shape Stepped EG EV KeptG
  retOk_of)
open ProverAsm.Model.Segments (SegMem Event)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `deref_cell`'s machine after its event: `Link(a2, a3)` unless both cells are own. -/
def cellS1 (s : SegMem GPow) (a2 a3 : Nat) : SegMem GPow :=
  if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s

/-- **ECX and EDX hold the first own range** `o.1`. -/
def OwnRegs (o : (Nat × Nat) × (Nat × Nat)) (m : MachineData) : Prop :=
  reg m .rcx = BitVec.ofNat 64 o.1.1 ∧ reg m .rdx = BitVec.ofNat 64 o.1.2

/-- At `.LBB520_1072` (6622): the machine `cellS1`, ECX and EDX the first own range. -/
def PreAt [Host] (k : Nat) (W : WCtx) (st : MachineState) : Prop :=
  (∃ g, At2 k W.m 8 (Out (pctx W)) NoH pre2
    (PF (px W) frW (cellS1 W.s W.a2 W.a3) fun _ ↦ True) g st) ∧ OwnRegs W.s.seg.own st.data

/-! ## The own tests of `cellEnt`'s walk -/

/-- `a2` in the first range (`R` RAX, `X` R8). -/
def cX : SBool := rngF (.reg .rax) (.reg .r8) (.load 1 224 4) (.var 63) (.load 1 228 4)

/-- `a3` in the first range, RAX's low byte replaced by `a2`'s first `SETcc`. -/
def cY : SBool :=
  rngF (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.load 1 224 4) (.var 63)).or
    (SBool.cmp .eq .W32 (.load 1 224 4) (.var 63))) (.lit 1) (.lit 0))) (.reg .r10)
    (.load 1 224 4) (.var 56) (.load 1 228 4)

/-- `a2`, `a3` below the second range; below its end. -/
def bX : SBool := belowF (.load 1 232 4) (.var 63)
def bY : SBool := belowF (.load 1 232 4) (.var 56)
def dX : SBool := ltF (.var 63) (.load 1 236 4)
def dY : SBool := ltF (.var 56) (.load 1 236 4)

end

public section

variable [Host] {E : RunCfg} {k : Nat} {W : WCtx}

omit [Host] in
theorem cellS1_own {s : SegMem GPow} {a2 a3 : Nat} (h : (s.own a2 && s.own a3) = true) :
    cellS1 s a2 a3 = s := by
  simp [cellS1, h]

omit [Host] in
theorem cellS1_ev {s : SegMem GPow} {a2 a3 : Nat} (h : (s.own a2 && s.own a3) = false) :
    cellS1 s a2 a3 = s.event (.link a2 a3) := by
  simp [cellS1, h]

omit [Host] in
/-- `cellS1` keeps the segment's core. -/
theorem cellS1_core (s : SegMem GPow) (a2 a3 : Nat) : SegMem.SameCore s (cellS1 s a2 a3) := by
  unfold cellS1
  split
  · exact SegMem.event_core _ _
  · exact .refl _

/-- **The write's piece's facts** over `Cell`'s cuts. -/
theorem lpreW (H : WPre W) : LPre (px W) frW cellOs where
  toHFrame := hframe H
  ex := wEx_ok
  tlt := a2_lt H
  frIn := frIn H
  osOk := by decide

omit [Host] in
/-- `Cell`'s cuts' shapes. -/
theorem shapes : Shape evS [] cellOs ∧ Shape evR [] cellOs ∧ Shape evSl [(23, 32)] cellOs ∧
    Shape pre2 [] cellOs ∧ Shape sl2 [] cellOs ∧ Shape pg2 [(21, 8)] cellOs ∧
    Shape ov2 [(22, 32)] cellOs ∧ Shape c2 [(22, 32)] cellOs ∧ Shape rd2 [] cellOs ∧
    Shape a3t [] cellOs ∧ Shape pg3 [(21, 8)] cellOs ∧ Shape ov3 [(22, 32)] cellOs ∧
    Shape c3 [(22, 32)] cellOs ∧ (∀ i ∈ [7133, 7153, 7194], Shape (tailCut i) [] cellOs) := by
  obtain ⟨-, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := rsp_cells
  exact ⟨⟨rfl, r1, rfl⟩, ⟨rfl, r2, rfl⟩, ⟨rfl, r3, rfl⟩, ⟨rfl, r4, rfl⟩, ⟨rfl, r5, rfl⟩,
    ⟨rfl, r6, rfl⟩, ⟨rfl, r7, rfl⟩, ⟨rfl, r8, rfl⟩, ⟨rfl, r9, rfl⟩, ⟨rfl, r10, rfl⟩,
    ⟨rfl, r11, rfl⟩, ⟨rfl, r12, rfl⟩, ⟨rfl, r13, rfl⟩, fun i hi ↦ ⟨rfl, r14 i hi, rfl⟩⟩

/-- **The own ranges' words** at a cut over the frame and the segment. -/
theorem own_loads {X : PCtx} {fr : List (Nat × Nat)} {A : Cut2} {rest : List (Nat × Nat)}
    (hrs : A.rs = PutKit.rs ++ rest) {g : Nat → BitVec 64} {d : MachineData} (hg : Gh X g)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q d)
    (ho : s'.seg.own = X.d.s.seg.own) :
    (Sym.load 1 224 4).eval (A.envAt k g d) = BitVec.ofNat 64 X.d.s.seg.own.1.1 ∧
      (Sym.load 1 228 4).eval (A.envAt k g d) = BitVec.ofNat 64 X.d.s.seg.own.1.2 ∧
      (Sym.load 1 232 4).eval (A.envAt k g d) = BitVec.ofNat 64 X.d.s.seg.own.2.1 ∧
      (Sym.load 1 236 4).eval (A.envAt k g d) = BitVec.ofNat 64 X.d.s.seg.own.2.2 := by
  obtain ⟨σ2, h2, tb2, hs, -⟩ := hst
  have hb : (A.envAt k g d).base 1 = X.d.sa := by rw [(PutKit.base_rs (k := k) hrs).2, hg.sa]
  have hO := hs.held.full.seg.own
  rw [ho] at hO
  exact ⟨Arith.Put.load_word hb hO.1, Arith.Put.load_word hb hO.2.1,
    Arith.Put.load_word hb hO.2.2.1, Arith.Put.load_word hb hO.2.2.2⟩

/-- `OwnRegs` from a leaf whose ECX, EDX are the first range's loads. -/
theorem ownRegs_of_loads {X : PCtx} {fr : List (Nat × Nat)} {A : Cut2} {rest : List (Nat × Nat)}
    (hrs : A.rs = PutKit.rs ++ rest) {g : Nat → BitVec 64} {d d' : MachineData} (hg : Gh X g)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q d)
    (ho : s'.seg.own = X.d.s.seg.own) {S : SState} (hm : Match (A.envAt k g d) S d')
    (hc : S.reg .rcx = some (.load 1 224 4)) (hd : S.reg .rdx = some (.load 1 228 4)) :
    OwnRegs X.d.s.seg.own d' := by
  obtain ⟨e1, e2, -, -⟩ := own_loads (k := k) (A := A) hrs hg hst ho
  exact ⟨(hm.regs .rcx _ hc).trans e1, (hm.regs .rdx _ hd).trans e2⟩

omit [Host] in
theorem lo32_lt [Kraken.Labels] {env : Env} {e : Sym} {x : Nat}
    (h : e.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) : Lo32 env e x := by
  have := lo32_of_eval h
  rwa [Nat.mod_eq_of_lt hx] at this

/-- **`cellEnt`'s own tests' values.** -/
theorem ent_tests (H : WPre W) {A : Cut2} (hArs : A.rs = PutKit.rs ++ [(50, 648), (51, 16)])
    {g : Nat → BitVec 64} {d : MachineData}
    (hP : PF (px W) frW W.s (fun _ ↦ True) g d) :
    cX.eval (A.envAt k g d) = !(decide (W.s.seg.own.1.1 ≤ W.a2) && decide (W.a2 < W.s.seg.own.1.2)) ∧
    cY.eval (A.envAt k g d) = !(decide (W.s.seg.own.1.1 ≤ W.a3) && decide (W.a3 < W.s.seg.own.1.2)) ∧
    bX.eval (A.envAt k g d) = decide (W.a2 < W.s.seg.own.2.1) ∧
    bY.eval (A.envAt k g d) = decide (W.a3 < W.s.seg.own.2.1) ∧
    dX.eval (A.envAt k g d) = decide (W.a2 < W.s.seg.own.2.2) ∧
    dY.eval (A.envAt k g d) = decide (W.a3 < W.s.seg.own.2.2) := by
  obtain ⟨hg, -, hst⟩ := hP
  have hw := wgh hg
  obtain ⟨o0, o1, o2, o3⟩ := PutKit.own_lt (X := px W) (hframe H)
  obtain ⟨e0, e1, e2, e3⟩ := own_loads (k := k) (A := A) hArs hg hst rfl
  have h2 : W.a2 < 2 ^ 28 := a2_lt H
  have h3 : W.a3 < 2 ^ 28 := a3_lt H
  have l0 := lo32_lt e0 o0
  have l1 := lo32_lt e1 o1
  have l2 := lo32_lt e2 o2
  have l3 := lo32_lt e3 o3
  have lx : Lo32 (A.envAt k g d) (.var 63) W.a2 := lo32_var hw.v32 H.v32a
  have ly : Lo32 (A.envAt k g d) (.var 56) W.a3 := lo32_var hw.a3 (Nat.mod_eq_of_lt (by omega))
  exact ⟨rngF_eval _ _ l0 lx l1 o0 (by omega) o1, rngF_eval _ _ l0 ly l1 o0 (by omega) o1,
    belowF_eval l2 lx o2 (by omega), belowF_eval l2 ly o2 (by omega),
    ltF_eval lx l3 (by omega) o3, ltF_eval ly l3 (by omega) o3⟩

/-! ## The event -/

/-- **The event pushed**: from `evS` (the event to push), `Link(a2, a3)` on the machine, at
`pre2`. -/
theorem ev_run (hR : E.Ok) (hF : E.Full) (hI : HIn E (pctx W)) (hp : Placed code k)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      W.c.rt W.c.S) (H : WPre W) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH evS (PF (px W) frW W.s fun _ ↦ True) g st) :
    Eventually E.tr (fun st' ↦
      ((∃ g', At2 k W.m 8 (Out (pctx W)) NoH pre2
        (PF (px W) frW (W.s.event (.link W.a2 W.a3)) fun _ ↦ True) g' st') ∧
        OwnRegs W.s.seg.own st'.data) ∨ E.Stp st') st := by
  have HL := lpreW H
  obtain ⟨shS, shR, shSl, shP, -⟩ := shapes
  -- From `evR` (room for the event) on.
  have fromR : ∀ {g1 : Nat → BitVec 64} {st2 : MachineState},
      At2 k W.m 8 (Out (pctx W)) NoH evR (EG (px W) frW W.s True) g1 st2 →
      Eventually E.tr (fun st' ↦
        ((∃ g', At2 k W.m 8 (Out (pctx W)) NoH pre2
          (PF (px W) frW (W.s.event (.link W.a2 W.a3)) fun _ ↦ True) g' st') ∧
          OwnRegs W.s.seg.own st'.data) ∨ E.Stp st') st2 := by
    intro g1 st2 hB
    refine At2.walkE hR hp hB (PutKit.cut0 (X := px W) hR hI shR hB.p.1 _) wCR ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨g2, hC⟩ := PutKit.evSlot_leafE (hbo := rfl) HL shR shSl rfl rfl hB
      (a39 := .load 1 8 8) (aof := .bin .shl .W64 (.var 38) (.lit 5)) rfl rfl ok_R.1 ok_R.2
      hm hpc
    refine At2.walkE hR hp hC (cutEV (X := px W) hR hI shSl hC.p) wCP ⟨trivial, trivial⟩ ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    obtain ⟨hg2, -, hst2⟩ := hC.p
    have hw := wgh hg2
    have hb2 : (evSl.envAt k g2 st3.data).regions[2]? = some (g2 23, 32) := by
      rw [PutKit.regions_eq (k := k) (B := evSl) (rest := [(23, 32)]) rfl hg2]; rfl
    obtain ⟨-, -, p0, p1, p2, p3⟩ := ok_P
    have he : EventAt st4.data.dmem (g2 23) (.link W.a2 W.a3) := by
      refine ⟨?_, ?_, ?_⟩
      · have := LibcWitness.wordAt_of_write hm4 hb2 (o := 0) (n := 4) (by decide) p1 (x := 1) rfl
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      · refine LibcWitness.wordAt_of_write hm4 hb2 (o := 4) (n := 4) (by decide) p2 ?_
        show (UnOp.apply .trunc .W32 (g2 63)).toNat % 2 ^ 32 = W.a2
        rw [hw.v32, trunc_ofNat, Nat.mod_mod, H.v32a]
      · refine LibcWitness.wordAt_of_write hm4 hb2 (o := 8) (n := 4) (by decide) p3 ?_
        show (UnOp.apply .trunc .W32 (g2 56)).toNat % 2 ^ 32 = W.a3
        have := a3_lt H
        rw [hw.a3, trunc_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨g3, hD⟩ := PutKit.push_leafE (hbo := rfl) HL shSl rfl shP rfl hC ok_P.1 ok_P.2.1 p0
      hm4 he hpc4
    exact .done _ (.inl ⟨⟨g3, hD⟩, ownRegs_of_loads (A := evSl) (rest := [(23, 32)]) rfl hg2
      hst2 rfl hm4 ok_rcx.2.1 ok_rcx.2.2.1⟩)
  refine At2.walkE hR hp hA (PutKit.cut0 (X := px W) hR hI shS hA.p.1 _) wCV ⟨trivial, retOk_of (A := evS) rfl, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h : (!CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (evS.envAt k g st.data))
        ((Sym.load 1 0 8).eval (evS.envAt k g st.data))) = true := hcd.1
    obtain ⟨g1, hB⟩ := PutKit.room_leafE (hbo := rfl) HL shS shR rfl hA rfl ok_V.1 ok_V.2.1 hm
      (by simpa using h) hpc
    exact fromR hB
  · refine (PutKit.grow_leafE (hbo := rfl) hF hI hI.room hG HL shS rfl shR rfl hA rfl ok_Vc.1 ok_Vc.2.1
      ok_Vc.2.2.1 ok_Vc.2.2.2.1 ok_Vc.2.2.2.2 hm (PutKit.full_of hcd.1) hpc).bindR fun st2 h ↦ ?_
    rcases h with ⟨g1, hB⟩ | h
    · exact fromR hB
    · exact .done _ (.inr h)

/-! ## From `Cell`'s entry -/

/-- **`Cell`'s entry to `pre2`**: the event unless both cells are own. -/
theorem cell_ev (hR : E.Ok) (hF : E.Full) (hI : HIn E (pctx W)) (hp : Placed code k)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      W.c.rt W.c.S) (H : WPre W) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH cellEnt (PF (px W) frW W.s fun _ ↦ True) g st) :
    Eventually E.tr (fun st' ↦ PreAt k W st' ∨ E.Stp st') st := by
  have HL := lpreW H
  obtain ⟨shS, -, -, shP, -⟩ := shapes
  have hArs : cellEnt.rs = PutKit.rs ++ [(50, 648), (51, 16)] := rfl
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hg' : Gh (px W) (gOf [] (cellEnt.envAt k g st.data)) :=
    hg.over HL.ex (PutKit.lookup_none (ks := []) rfl (by decide))
  obtain ⟨tX, tY, tbX, tbY, tdX, tdY⟩ := ent_tests (k := k) H hArs hA.p
  -- A leaf at `pre2`: both cells own.
  have toPre : ∀ {S : SState}, S ∈ [wCE.S0, wCE.S1, wCE.S2, wCE.S3, wCE.S4] → ∀ {st' : MachineState},
      Match (cellEnt.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + pre2.i) →
      (W.s.own W.a2 && W.s.own W.a3) = true →
      Eventually E.tr (fun st' ↦ PreAt k W st' ∨ E.Stp st') st' := by
    intro S hS st' hm hpc ho
    refine .done _ (.inl ⟨⟨gOf [] (cellEnt.envAt k g st.data), ?_⟩, ?_⟩)
    · rw [cellS1_own ho]
      exact PutKit.frame_leaf HL hArs rsp_cells.1 hA id rfl ((ok_E S hS).2) (by
        rw [List.append_nil]; exact ok_E_cov.2) (fun q hq ↦ by cases hq) hg' hm hpc shP.fresh
        (fun q hq ↦ by rw [show pre2.aliases = [] from rfl] at hq; cases hq) (shP.bd HL hg') id
    · exact ownRegs_of_loads (A := cellEnt) hArs hg hst rfl hm (ok_rcx.1 S hS).1
        (ok_rcx.1 S hS).2
  -- A leaf at `evS`: not both own.
  have toEv : ∀ {S : SState}, S ∈ [wCE.S0, wCE.S1, wCE.S2, wCE.S3, wCE.S4] → ∀ {st' : MachineState},
      Match (cellEnt.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + evS.i) →
      (W.s.own W.a2 && W.s.own W.a3) = false →
      Eventually E.tr (fun st' ↦ PreAt k W st' ∨ E.Stp st') st' := by
    intro S hS st' hm hpc ho
    have hB := PutKit.frame_leaf HL hArs rsp_cells.1 hA id rfl ((ok_E S hS).1) (by
      rw [List.append_nil]; exact ok_E_cov.1) (fun q hq ↦ by cases hq) hg' hm hpc shS.fresh
      (fun q hq ↦ by rw [show evS.aliases = [] from rfl] at hq; cases hq) (shS.bd HL hg') id
    refine (ev_run hR hF hI hp hG H hB).monoR fun st'' h ↦ h.imp_left fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩
    rw [cellS1_ev ho]
    exact h1
  refine At2.walkE hR hp hA (cutW hR hI rfl rfl hg _) wCE ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  -- `a2` in the first range, `a3` in the first range.
  · have h1 : (!cY.eval (cellEnt.envAt k g st.data)) = true := hcd.1
    have h2 : (!cX.eval (cellEnt.envAt k g st.data)) = true := hcd.2.1
    rw [tY] at h1
    rw [tX] at h2
    exact toPre (by simp) hm hpc (both_own (by unfold OwnP; simp at h1 h2; omega))
  -- `a2` in the first range, `a3` below the second.
  · have h1 : bY.eval (cellEnt.envAt k g st.data) = true := hcd.1
    have h2 : (!cY.eval (cellEnt.envAt k g st.data)) = false := hcd.2.1
    rw [tbY] at h1
    rw [tY] at h2
    exact toEv (by simp) hm hpc (not_both (by unfold OwnP; simp at h1 h2; omega))
  -- `a2` in the first range, `a3` in the second.
  · have h1 : dY.eval (cellEnt.envAt k g st.data) = true := hcd.1
    have h2 : bY.eval (cellEnt.envAt k g st.data) = false := hcd.2.1
    have h4 : (!cX.eval (cellEnt.envAt k g st.data)) = true := hcd.2.2.2.1
    rw [tdY] at h1
    rw [tbY] at h2
    rw [tX] at h4
    exact toPre (by simp) hm hpc (both_own (by unfold OwnP; simp at h1 h2 h4; omega))
  -- `a2` in the first range, `a3` past the second.
  · have h1 : dY.eval (cellEnt.envAt k g st.data) = false := hcd.1
    have h2 : bY.eval (cellEnt.envAt k g st.data) = false := hcd.2.1
    have h3 : (!cY.eval (cellEnt.envAt k g st.data)) = false := hcd.2.2.1
    rw [tdY] at h1
    rw [tbY] at h2
    rw [tY] at h3
    exact toEv (by simp) hm hpc (not_both (by unfold OwnP; simp at h1 h2 h3; omega))
  -- `a2` below the second range.
  · have h1 : bX.eval (cellEnt.envAt k g st.data) = true := hcd.1
    have h2 : (!cX.eval (cellEnt.envAt k g st.data)) = false := hcd.2.1
    rw [tbX] at h1
    rw [tX] at h2
    exact toEv (by simp) hm hpc (not_both (by unfold OwnP; simp at h1 h2; omega))
  -- `a2` past the second range.
  · have h1 : (!dX.eval (cellEnt.envAt k g st.data)) = true := hcd.1
    have h2 : bX.eval (cellEnt.envAt k g st.data) = false := hcd.2.1
    have h3 : (!cX.eval (cellEnt.envAt k g st.data)) = false := hcd.2.2.1
    rw [tdX] at h1
    rw [tbX] at h2
    rw [tX] at h3
    exact toEv (by simp) hm hpc (not_both (by unfold OwnP; simp at h1 h2 h3; omega))
  -- `a2` in the second range, `a3` in the first.
  · have h1 : (!cY.eval (cellEnt.envAt k g st.data)) = true := hcd.1
    have h2 : (!dX.eval (cellEnt.envAt k g st.data)) = false := hcd.2.1
    have h3 : bX.eval (cellEnt.envAt k g st.data) = false := hcd.2.2.1
    rw [tY] at h1
    rw [tdX] at h2
    rw [tbX] at h3
    exact toPre (by simp) hm hpc (both_own (by unfold OwnP; simp at h1 h2 h3; omega))
  -- `a2` in the second range, `a3` below it.
  · have h1 : bY.eval (cellEnt.envAt k g st.data) = true := hcd.1
    have h2 : (!cY.eval (cellEnt.envAt k g st.data)) = false := hcd.2.1
    have h3 : (!dX.eval (cellEnt.envAt k g st.data)) = false := hcd.2.2.1
    have h4 : bX.eval (cellEnt.envAt k g st.data) = false := hcd.2.2.2.1
    rw [tbY] at h1
    rw [tY] at h2
    rw [tdX] at h3
    rw [tbX] at h4
    exact toEv (by simp) hm hpc (not_both (by unfold OwnP; simp at h1 h2 h3 h4; omega))
  -- `a2` in the second range, `a3` in it.
  · have h1 : dY.eval (cellEnt.envAt k g st.data) = true := hcd.1
    have h2 : bY.eval (cellEnt.envAt k g st.data) = false := hcd.2.1
    have h4 : (!dX.eval (cellEnt.envAt k g st.data)) = false := hcd.2.2.2.1
    have h5 : bX.eval (cellEnt.envAt k g st.data) = false := hcd.2.2.2.2.1
    rw [tdY] at h1
    rw [tbY] at h2
    rw [tdX] at h4
    rw [tbX] at h5
    exact toPre (by simp) hm hpc (both_own (by unfold OwnP; simp at h1 h2 h4 h5; omega))
  -- `a2` in the second range, `a3` past it.
  · have h1 : dY.eval (cellEnt.envAt k g st.data) = false := hcd.1
    have h2 : bY.eval (cellEnt.envAt k g st.data) = false := hcd.2.1
    have h3 : (!cY.eval (cellEnt.envAt k g st.data)) = false := hcd.2.2.1
    rw [tdY] at h1
    rw [tbY] at h2
    rw [tY] at h3
    exact toEv (by simp) hm hpc (not_both (by unfold OwnP; simp at h1 h2 h3; omega))

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
