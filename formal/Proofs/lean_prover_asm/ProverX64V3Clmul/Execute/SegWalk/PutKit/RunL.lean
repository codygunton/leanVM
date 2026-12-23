module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.LeavesL
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy whose cell is a `u32`'s low bits

`PutKit.Run` runs a copy whose code holds the cell `t` as the kit's ghost `33`. A copy that reads
`t` from a 4-byte frame slot as 8 bytes holds a value whose low 32 bits are `t` (its cut states the
slot's 8 bytes as a ghost `cg` of its own, `LowG`): its walks' conditions and the cell's symbols
are the kit's with `cg` for `33`, its own test's scratch registers `R1`, `R2` and the flag's `Rf`
its own. The code only reads that ghost's low 32 bits (`W32` compares, `trunc`), so each
condition has the kit's value (`atoms_eq`, `flag_eq`).

- the atoms over `cg` (`nAtomsL`), the flag `flagTL`, the page's index and the cell's offset;
- the leaf kinds `NLeafL`, `VLeafL`, `LLeafL` (the others are the kit's) and `WalksL`;
- `ens_nextL`, `ev_nextL`, `linked_nextL`, `run_ensL`: as the kit's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (outFlag_low own_false own_true1 own_true2
  linked_eval limCall climSeg u32v)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The cell's ghost `cg` holds `t` in its low 32 bits**, under every assignment the kit
keeps. -/
def LowG [Kraken.Labels] (X : PCtx) (cg : Nat) : Prop :=
  ∀ g, Gh X g → (g cg).setWidth 32 = BitVec.ofNat 32 X.t

/-- `atomA` over the cell's ghost `cg`. -/
def atomAL (cg : Nat) : SBool :=
  (SBool.cmp .ult .W32 (u32v 40) (.var cg)).not.and (SBool.cmp .eq .W32 (u32v 40) (.var cg)).not

/-- `atomB` over `cg`. -/
def atomBL (cg : Nat) : SBool := (SBool.cmp .ult .W32 (.var cg) (u32v 41)).not

/-- `atomC` over `cg`, the `setbe`/`setb` bytes in `R1`, `R2`. -/
def atomCL (cg : Nat) (R1 R2 : Sym) : SBool :=
  SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 R1 (.ite ((SBool.cmp .ult .W32
      (u32v 42) (.var cg)).or (SBool.cmp .eq .W32 (u32v 42) (.var cg))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 R2 (.ite (SBool.cmp .ult .W32 (.var cg) (u32v 43)) (.lit 1)
      (.lit 0)))) (.lit 0)

/-- `atomI` over `cg`. -/
def atomIL (cg : Nat) : SBool :=
  (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var cg)) (.lit 16)) (.var 46)).not

/-- The own test's atoms over `cg`. -/
def nAtomsL (cg : Nat) (R1 R2 : Sym) (a b c d : Bool) : List (SBool × Bool) :=
  [(atomAL cg, a), (atomBL cg, b), (atomCL cg R1 R2, c), (atomIL cg, d)]

/-- `flagT` over `cg`, the `setae` byte in `Rf`. -/
def flagTL (cg : Nat) (R Rf : Sym) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var cg)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var cg)).not) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var cg)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var cg)).not) (.lit 1) (.lit 0)))
      (.bin .merge .W8 Rf (.ite (SBool.cmp .ult .W32 (.var cg) (u32v 43)).not (.lit 1)
        (.lit 0))))

/-- The page's index from `cg`. -/
def idxTL (cg : Nat) : Sym := .bin .shr .W32 (.un .trunc .W32 (.var cg)) (.lit 16)

/-- The cell's offset in its page from `cg`. -/
def offTL (cg : Nat) : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var cg))) (.lit 5)

/-- The cell's symbol as an argument: `cg` itself or its `u32`. -/
def CellArg (cg : Nat) (e : Sym) : Prop := e = .var cg ∨ e = .un .trunc .W32 (.var cg)

/-- **A leaf of the own test**, as `NLeaf` over `cg`, the registers `R1`, `R2`, `Rf`. -/
def NLeafL (C : Cuts) (cg : Nat) (R1 R2 Rf : Sym) (lf : Leaf) : Prop :=
  (lf.stop = .call overLabel C.cell.i ∧
    (∀ a b c d, Consistent (nAtomsL cg R1 R2 a b c d) lf.conds = true → ((a || b) && c) = true) ∧
    ∃ R a34 e, a34 = flagTL cg R Rf ∧ CellArg cg e ∧
      callOk2 [(34, a34)] [(.rax, 22)] [] C.ens C.cell 2 lf.S limCall climSeg [] = true ∧
      writesWithin lf.S limCall = true ∧
      (C.ens.dirty ++ limCall ++ climSeg).all
        (covered [(34, a34)] (exOf [(.rax, 22)] []) C.ens C.cell) = true ∧
      lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0) ∧
      lf.S.reg .rsi = some e) ∨
  (lf.stop = .at 9665 ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
  (lf.stop = .at C.pgSlot.i ∧ ∃ a34 a36 a37,
    (((∀ a b c d, Consistent (nAtomsL cg R1 R2 a b c d) lf.conds = true → (!c && !d) = true) ∧
        ∃ R, a34 = flagTL cg R Rf) ∨
      ((∀ a b c d, Consistent (nAtomsL cg R1 R2 a b c d) lf.conds = true →
        (!a && !b && !d) = true) ∧ a34 = .lit 0)) ∧
    a36 = offTL cg ∧ a37 = idxTL cg ∧
    edgeOk2 (σPg a34 a36 a37) C.ens C.pgSlot 2 lf.S [] = true ∧
    C.ens.dirty.all (covered (σPg a34 a36 a37) [] C.ens C.pgSlot) = true)

/-- **The push**, as `VLeaf`, the event's cell `cg`'s `u32`. -/
def VLeafL (C : Cuts) (cg : Nat) (lf : Leaf) : Prop :=
  lf.stop = .at C.linked.i ∧
    edgeOk2 [] C.evSlot C.linked 2 lf.S [(1, 16, 24), (2, 0, 32)] = true ∧
    (C.evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] C.evSlot C.linked) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) lf.S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) lf.S.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) lf.S.mem = some (.un .trunc .W32 (.var cg), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) lf.S.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) lf.S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) lf.S.mem = some (.lit 0, i))

/-- **A leaf of the old state's test**, as `LLeaf`, ESI the cell's argument over `cg`. -/
def LLeafL (C : Cuts) (cg : Nat) (lf : Leaf) : Prop :=
  (lf.stop = .call spreadLabel C.afterSpread.i ∧
    (∀ l, Consistent (lAtoms l) lf.conds = true → l = true) ∧
    callOk2 [] [] [] C.linked C.afterSpread 2 lf.S limCall climSeg [] = true ∧
    writesWithin lf.S limCall = true ∧
    (C.linked.dirty ++ limCall ++ climSeg).all (covered [] [] C.linked C.afterSpread) = true ∧
    lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0) ∧
    (∃ e, CellArg cg e ∧ lf.S.reg .rsi = some e) ∧
    lf.S.reg .rdx = some (.ptr 0 ((C.vo : Int) + 8))) ∨
  (lf.stop = .at C.exit.i ∧
    (∀ l, Consistent (lAtoms l) lf.conds = true → l = false) ∧
    edgeOk2 [] C.linked C.exit 2 lf.S [] = true ∧
    C.linked.dirty.all (covered [] [] C.linked C.exit) = true)

/-- **A copy's walks** over `cg` and its registers. -/
structure WalksL (C : Cuts) (jt : List (Nat × Nat)) (cg : Nat) (R1 R2 Rf : Sym) : Prop where
  n : WalkOf jt C.ens (NLeafL C cg R1 R2 Rf)
  p : WalkOf jt C.pgSlot (PLeaf C)
  c : WalkOf jt C.cell (CLeaf C)
  t : WalkOf jt C.stored (TLeaf C)
  r : C.ret = C.grow ∨ WalkOf jt C.ret (RLeaf C)
  g : WalkOf jt C.grow (GLeaf C)
  v : WalkOf jt C.evSlot (VLeafL C cg)
  l : WalkOf jt C.linked (LLeafL C cg)
  a : WalkOf jt C.afterSpread (ALeaf C)

end

/-! ## The conditions' values -/

public section

variable [Kraken.Labels] {env : Env} {cg : Nat}

/-- The ghosts `cg` and `33` agree on their low 32 bits. -/
abbrev Low33 (env : Env) (cg : Nat) : Prop := low .W32 (env.vars cg) = low .W32 (env.vars 33)

theorem atomAL_eq (hl : Low33 env cg) :
    (atomAL cg).eval env = ((SBool.cmp .ult .W32 (u32v 40) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 40) (.var 33)).not).eval env := by
  simp only [atomAL, SBool.eval, Sym.eval, CmpOp.apply, hl]

theorem atomBL_eq (hl : Low33 env cg) :
    (atomBL cg).eval env = (SBool.cmp .ult .W32 (.var 33) (u32v 41)).not.eval env := by
  simp only [atomBL, SBool.eval, Sym.eval, CmpOp.apply, hl]

theorem atomCL_eq (hl : Low33 env cg) (R1 R2 : Sym) :
    (atomCL cg R1 R2).eval env = (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 R1
      (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).or (SBool.cmp .eq .W32 (u32v 42)
        (.var 33))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 R2 (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)) (.lit 1) (.lit 0))))
      (.lit 0)).eval env := by
  simp only [atomCL, SBool.eval, Sym.eval, CmpOp.apply, hl]
  rfl

theorem trunc_eq (hl : Low33 env cg) :
    (Sym.un .trunc .W32 (.var cg)).eval env = (Sym.un .trunc .W32 (.var 33)).eval env := by
  simp only [Sym.eval, UnOp.apply, hl]

theorem atomIL_eq (hl : Low33 env cg) :
    (atomIL cg).eval env = (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33))
      (.lit 16)) (.var 46)).not.eval env := by
  simp only [atomIL, SBool.eval, Sym.eval, UnOp.apply, hl]

theorem flagTL_eq (hl : Low33 env cg) (R Rf : Sym) :
    (flagTL cg R Rf).eval env = (Sym.bin .merge .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult
      .W32 (u32v 42) (.var 33)).not.and (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1)
      (.lit 0)))
      (.bin .or .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
        (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
        (.bin .merge .W8 Rf (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)).not (.lit 1)
          (.lit 0))))).eval env := by
  simp only [flagTL, SBool.eval, Sym.eval, CmpOp.apply, hl]
  rfl

theorem idxTL_eq (hl : Low33 env cg) : (idxTL cg).eval env = idxT.eval env := by
  simp only [idxTL, idxT, Sym.eval, UnOp.apply, hl]

theorem offTL_eq (hl : Low33 env cg) : (offTL cg).eval env = offT.eval env := by
  simp only [offTL, offT, Sym.eval, UnOp.apply, hl]

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : Cuts}
  {jt : List (Nat × Nat)} {cg : Nat} {R1 R2 Rf : Sym}

theorem LowG.low33 (hL : LowG X cg) (H : LPre X fr os) {env : Env} (hg : Gh X env.vars) :
    Low33 env cg := by
  show (env.vars cg).setWidth 32 = (env.vars 33).setWidth 32
  rw [hL _ hg, hg.t]
  apply BitVec.eq_of_toNat_eq
  have := H.tlt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The cell's argument's low 32 bits are `t`. -/
theorem LowG.arg (hL : LowG X cg) {g : Nat → BitVec 64} (hg : Gh X g) (htl : X.t < 2 ^ 28)
    {e : Sym} (he : CellArg cg e) {env : Env} (hv : env.vars = g) :
    ((e.eval env).setWidth 32).toNat = X.t := by
  have h := hL g hg
  rcases he with rfl | rfl
  · show ((env.vars cg).setWidth 32).toNat = _
    rw [hv, h, BitVec.toNat_ofNat]
    omega
  · show (((env.vars cg).setWidth 32).setWidth 64 |>.setWidth 32).toNat = _
    rw [hv, h]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- **The own test and the slot**, as `ens_next`, over `cg` and its registers. -/
theorem ens_nextL (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S) (H : LPre X fr os)
    (hL : LowG X cg) (hC : C.Ok os) (W : WalkOf jt C.ens (NLeafL C cg R1 R2 Rf))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.ens (PN X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X C.pgSlot (PP X fr) st' ∨ AtP k X C.cell (PC X fr) st' ∨ AtStop st')
      st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have hg' : Gh X (C.ens.envAt k g st.data).vars := hg
  have h33 : (C.ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  have hlo := hL.low33 H hg'
  obtain ⟨eA, eB, eC, eI⟩ := own_evals H (env := C.ens.envAt k g st.data) hg R1 R2
  have fl : ∀ R : Sym, low .W8 ((flagTL cg R Rf).eval (C.ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8
      else 1#8 := fun R ↦ by
    rw [flagTL_eq hlo]
    exact outFlag_low R Rf h33 hg.own2 hg.own3 (by omega) ho2 ho3
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.ensR
    · trivial
    · trivial
  have hk := consistent_of (as := nAtomsL cg R1 R2 _ _ _ _)
    ⟨(atomAL_eq hlo).trans eA, (atomBL_eq hlo).trans eB, (atomCL_eq hlo R1 R2).trans eC,
      (atomIL_eq hlo).trans eI, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, R, a34, e, rfl, he, hok, hlim, hcov, hrsp, hrdi, hrsi⟩ |
    ⟨hs, hrsp⟩ | ⟨hs, a34, a36, a37, hfl, rfl, rfl, hok, hcov⟩ <;> rw [hs] at hpc
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have h2 : ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) := h.2
    have hfl : ((flagTL cg R Rf).eval (C.ens.envAt k g st.data)).setWidth 8 = 1#8 := by
      refine (fl R).trans ?_
      by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t
      · have h2' : ¬ X.t < X.d.s.seg.own.2.2 := fun h2' ↦ h2 ⟨h1, h2'⟩
        simp [h2']
      · simp [h1]
    exact (over_leafL hO H hC.ens hC.ensB hC.cell hC.cellA hC.cellB hA rfl (own_false h.1 h2)
      hok hlim hcov hrsp hrdi hrsi (hL.arg hg hc he rfl) hfl hm hpc).mono
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · exact panic_leaf hp H.toHFrame hC.ens.rs hA hg hrsp hm hpc fun _ h ↦ .inr (.inr h)
  · have hoff := (offTL_eq hlo).trans (offT_eval (env := C.ens.envAt k g st.data) h33 (by omega))
    have hidx := (idxTL_eq hlo).trans (idxT_eval (env := C.ens.envAt k g st.data) h33 (by omega))
    rcases hfl with ⟨hb, R, rfl⟩ | ⟨hb, rfl⟩
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_not] at h
      have h0 : ((flagTL cg R Rf).eval (C.ens.envAt k g st.data)).setWidth 8 = 0#8 :=
        (fl R).trans (by simp [h.1.1, h.1.2])
      exact .done _ (.inl (pg_leaf H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hoff hidx h0
        (own_true2 h.1) h.2 hm hpc))
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_lt, not_le] at h
      exact .done _ (.inl (pg_leaf H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hoff hidx rfl
        (own_true1 ⟨h.1.1, h.1.2⟩) h.2 hm hpc))

/-- **The event pushed**, as `ev_next`, the event's cell `cg`'s `u32`. -/
theorem ev_nextL (hp : Placed code k) (H : LPre X fr os) (hL : LowG X cg) (hC : C.Ok os)
    (hv1 : X.v.c1.lane.toNat = 0) (hv2 : X.v.c2.lane.toNat = 0)
    (W : WalkOf jt C.evSlot (VLeafL C cg)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.evSlot (PV X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X C.linked (PL X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hg : Gh X g := hA.p.1
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov, p0, p1, p2, p3, p4, p5⟩ := hl lf hlf
  rw [hs] at hpc
  have he : ((Sym.un .trunc .W32 (.var cg)).eval (C.evSlot.envAt k g st.data)).toNat % 2 ^ 32 =
      X.t := by
    show (((g cg).setWidth 32).setWidth 64).toNat % 2 ^ 32 = X.t
    have htl := H.tlt
    rw [hL g hg]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  exact .done _ (push_leafL H hC.ev hC.evB hC.linked hC.linkedA hA hok hcov p0 p1 p2 he
    p3 p4 p5 LaneSym.v0 (LaneSym.zero hv1) (LaneSym.zero hv2) hm hpc)

/-- **`spread` if the cell was linked**, as `linked_next`, ESI the cell's argument over `cg`. -/
theorem linked_nextL (hp : Placed code k) (hSp : SpreadSpec X.d.rt X.d.S) (H : LPre X fr os)
    (hL : LowG X cg) (hC : C.Ok os) (W : WalkOf jt C.linked (LLeafL C cg))
    (WA : WalkOf jt C.afterSpread (ALeaf C))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.linked (PL X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  obtain ⟨hg, -, -, -, -, -, hw3, h48⟩ := hA.p
  have eL := linked_eval (E := C.linked.envAt k g st.data) h48
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.linkedR
    · trivial
  have hk := consistent_of (as := lAtoms _) ⟨eL, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, hok, hlim, hcov, hrsp, hrdi, ⟨e, he, hrsi⟩, hrdx⟩ |
    ⟨hs, hb, hok, hcov⟩ <;> rw [hs] at hpc
  · refine (spread_leafL hSp H hC.linked hC.linkedB hC.after hC.afterA hC.vo hC.val hA
      (by simpa using hb _ hk) hok hlim hcov hrsp hrdi hrsi (hL.arg hg H.tlt he rfl) hrdx hm
      hpc).bind fun st'' h ↦ ?_
    rcases h with ⟨_, hS⟩ | h
    · exact (spread_exit hp H hC WA hS).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · have hput : X.d.s.put X.t X.v = s3 X := by
      have hne : (cx X).state ≠ .linked := by simpa using hb _ hk
      rw [put_s3 hw3]; simp [hne]
    exact .done _ (.inl (keep_leaf H hC.linked hC.exit hC.exitA hput s3_seg_own hA
      (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) hok hcov hm hpc))

/-- **A copy's run**, as `run_ens`, its cell a `u32`'s low bits in `cg`. -/
theorem run_ensL (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadSpec X.d.rt X.d.S) (H : LPre X fr os) (hL : LowG X cg)
    (hC : C.Ok os) (W : WalksL C jt cg R1 R2 Rf) (hv1 : X.v.c1.lane.toNat = 0)
    (hv2 : X.v.c2.lane.toNat = 0) {st : MachineState} (hE : AtP k X C.ens (PN X fr) st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st := by
  have fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st' :=
    fun _ ⟨_, hG'⟩ ↦ ((grow_next hp H hC W.g hG').bind fun _ ⟨_, hV⟩ ↦
      ev_nextL hp H hL hC hv1 hv2 W.v hV).mono fun _ h ↦ .inl h
  have fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st' := by
    rcases W.r with hr | hr
    · rw [hr]; exact fromGrow
    · exact fun _ ⟨_, hR⟩ ↦ (ret_grow hp H hC hr hR).bind fromGrow
  have fromCell : ∀ st', AtP k X C.cell (PC X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st' :=
    fun _ ⟨_, hc⟩ ↦ (cell_next hp H hC hv1 hv2 W.c hc).bind fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hp hG H hC W.t fromRet fromGrow hT).bind fun _ h ↦ h.elim
        (fun ⟨_, hL'⟩ ↦ linked_nextL hp hSp H hL hC W.l W.a hL') fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  obtain ⟨_, hN⟩ := hE
  refine (ens_nextL hp hO H hL hC W.n hN).bind fun st' h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hp H hC W.p hP).bind fromCell
  · exact fromCell st' h
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
