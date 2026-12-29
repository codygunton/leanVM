module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: its `put` as a `PutKit` run

The unplaced write's inlined `put` (7375 to 7456) is a `PutKit` copy but for its own test: its
not-own flag's second half is the `setae` byte in AL (`PutKit.flagT`'s is in CL), the second
range's test `testb %cl, %dl` (`PutKit.atomC`'s `testb` of SIL and DL), and the page table's bound
fails to the copy's own panic `pa` (`.LBB520_1682`, 10575, in the unplaced write; `.LBB520_1690`,
10613, in the placed one), not `.LBB520_898`; the cell's offset in its page is formed from `t`
itself (`offK`, `PutKit.offT` truncates it first). So the own test's leaves are of the kind
`NLeafK`, and `ens_nextK`, `run_ensK` are `PutKit.ens_next`, `PutKit.run_ens` over it; the other
leaves and steps are the kit's. The panic is dead (decision 14 (c)): its leaf is an own cell whose
page is past the table, and the own cells lie in the pages (`hpaged`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (outFlag_low own_false own_true1 own_true2
  limCall climSeg u32v)

@[expose] public section

/-- `t` outside the second own range: `testb %cl, %dl` of the `setb` byte in CL and the `setbe`
byte in DL. -/
def atomCK : SBool :=
  SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rdx) (.ite ((SBool.cmp .ult .W32
      (u32v 42) (.var 33)).or (SBool.cmp .eq .W32 (u32v 42) (.var 33))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rcx) (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)) (.lit 1)
      (.lit 0)))) (.lit 0)

/-- The own test's atoms, `PutKit.nAtoms` with `atomCK`. -/
def nAtomsK (a b c d : Bool) : List (SBool × Bool) :=
  [(atomA, a), (atomB, b), (atomCK, c), (atomI, d)]

/-- The not-own flag (`seta %r12b; orb %al, %r12b`), over the flag's register `R`. -/
def flagK (R : Sym) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)).not (.lit 1)
        (.lit 0))))

/-- The cell's offset in its page, `32 (t mod 2^16)`, from `t` itself (`movzwl %bx`). -/
def offK : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 33)) (.lit 5)

/-- **A leaf of the own test** (`PutKit.NLeaf` over `nAtomsK`, `flagK`, `offK`, the panic at
`pa`, an own cell's page past the table). -/
def NLeafK (pa : Nat) (C : Cuts) (lf : Leaf) : Prop :=
  (lf.stop = .call overLabel C.cell.i ∧
    (∀ a b c d, Consistent (nAtomsK a b c d) lf.conds = true → ((a || b) && c) = true) ∧
    ∃ R a34, a34 = flagK R ∧
      callOk2 [(34, a34)] [(.rax, 22)] [] C.ens C.cell 2 lf.S (limCall ++ C.nlim) climSeg [] =
        true ∧
      writesWithin lf.S (limCall ++ C.nlim) = true ∧
      (C.ens.dirty ++ (limCall ++ C.nlim) ++ climSeg).all
        (covered [(34, a34)] (exOf [(.rax, 22)] []) C.ens C.cell) = true ∧
      lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0) ∧
      lf.S.reg .rsi = some (.un .trunc .W32 (.var 33))) ∨
  (lf.stop = .at pa ∧
    ∀ a b c d, Consistent (nAtomsK a b c d) lf.conds = true → (d && ((!a && !b) || !c)) = true) ∨
  (lf.stop = .at C.pgSlot.i ∧ ∃ a34 a36 a37,
    (((∀ a b c d, Consistent (nAtomsK a b c d) lf.conds = true → (!c && !d) = true) ∧
        ∃ R, a34 = flagK R) ∨
      ((∀ a b c d, Consistent (nAtomsK a b c d) lf.conds = true → (!a && !b && !d) = true) ∧
        a34 = .lit 0)) ∧
    a36 = offK ∧ a37 = idxT ∧
    edgeOk2 (σPg a34 a36 a37) C.ens C.pgSlot 2 lf.S C.nlim = true ∧
    (C.ens.dirty ++ C.nlim).all (covered (σPg a34 a36 a37) [] C.ens C.pgSlot) = true)

/-- **The copy's walks**: `PutKit.Walks` with the own test's leaves `NLeafK`. -/
structure WalksK (pa : Nat) (C : Cuts) (jt : List (Nat × Nat)) : Prop where
  n : WalkOf jt C.ens (NLeafK pa C)
  p : WalkOf jt C.pgSlot (PLeaf C)
  c : WalkOf jt C.cell (CLeaf C)
  t : WalkOf jt C.stored (TLeaf C)
  r : C.ret = C.grow ∨ WalkOf jt C.ret (RLeaf C)
  g : WalkOf jt C.grow (GLeaf C)
  v : WalkOf jt C.evSlot (VLeaf C)
  l : WalkOf jt C.linked (LLeaf C)
  a : WalkOf jt C.afterSpread (ALeaf C)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : Cuts}
  {jt : List (Nat × Nat)}

/-- **The own cells lie in the pages**, for the cell `t`: an own cell's page is one of the `n`. -/
@[expose] def Paged (X : PCtx) : Prop :=
  (X.d.s.seg.own.1.1 ≤ X.t ∧ X.t < X.d.s.seg.own.1.2) ∨
    (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) → X.t / 65536 < X.d.n

/-- **The own test and the slot** (`PutKit.ens_next` over `NLeafK`); the panic dead. -/
theorem ens_nextK (hp : Under ρ k X.d) (hO : OverE ρ X.d.rt X.d.S) (H : LPre X fr os)
    (hpaged : Paged X) {pa : Nat}
    (hC : C.Ok os) (hnl : NlimIn C fr) (W : WalkOf jt C.ens (NLeafK pa C)) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.ens (PN X fr) g st) :
    Eventually ρ.tr
      (fun st' ↦ AtP k X C.pgSlot (PP X fr) st' ∨ AtP k X C.cell (PC X fr) st' ∨ ρ.Stp st')
      st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (C.ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, eC, eI⟩ := own_evals H (env := C.ens.envAt k g st.data) hg (.reg .rdx)
    (.reg .rcx)
  have fl : ∀ R : Sym, low .W8 ((flagK R).eval (C.ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8
      else 1#8 := fun R ↦
    outFlag_low R (.reg .rax) h33 hg.own2 hg.own3 (by omega) ho2 ho3
  refine hp.walk hA (cut0 hp.ok hp.hin hC.ens hg _) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.ensR
    · trivial
    · trivial
  have hk := consistent_of (as := nAtomsK _ _ _ _) ⟨eA, eB, eC, eI, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, R, a34, rfl, hok, hlim, hcov, hrsp, hrdi, hrsi⟩ | ⟨hs, hpk⟩ |
    ⟨hs, a34, a36, a37, hfl, rfl, rfl, hok, hcov⟩ <;> rw [hs] at hpc
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have h2 : ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) := h.2
    have hfl : ((flagK R).eval (C.ens.envAt k g st.data)).setWidth 8 = 1#8 := by
      refine (fl R).trans ?_
      by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t
      · have h2' : ¬ X.t < X.d.s.seg.own.2.2 := fun h2' ↦ h2 ⟨h1, h2'⟩
        simp [h2']
      · simp [h1]
    exact (over_leafW hp.full hp.hin hO H hC.ens hC.ensB hC.cell hC.cellA hC.cellB hA rfl (ProverAsm.Model.Segments.SegMem.ensure_ranges _ _) (own_false h.1 h2) hok
      hlim hnl hcov hrsp hrdi hrsi hfl hm hpc).monoR
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · -- the panic: an own cell, its page past the table
    have h := hpk _ _ _ _ hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_not] at h
    obtain ⟨hd, hown⟩ := h
    exact absurd (hpaged (hown.imp (fun h ↦ ⟨by omega, by omega⟩) id)) hd
  · have hoff := offV_eval (env := C.ens.envAt k g st.data) h33 (by omega)
    have hidx := idxT_eval (env := C.ens.envAt k g st.data) h33 (by omega)
    rcases hfl with ⟨hb, R, rfl⟩ | ⟨hb, rfl⟩
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_not] at h
      have h0 : ((flagK R).eval (C.ens.envAt k g st.data)).setWidth 8 = 0#8 :=
        (fl R).trans (by simp [h.1.1, h.1.2])
      exact .done _ (.inl (pg_leafW H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hnl hoff hidx h0
        (own_true2 h.1) h.2 hm hpc))
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_lt, not_le] at h
      exact .done _ (.inl (pg_leafW H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hnl hoff hidx rfl
        (own_true1 ⟨h.1.1, h.1.2⟩) h.2 hm hpc))

/-- **The copy's run** (`PutKit.run_ens` over `NLeafK`): from `ens`, `put(t, v)` done at `exit`,
or a stop entry. -/
theorem run_ensK (hp : Under ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE ρ X.d.rt X.d.S) (H : LPre X fr os) (hpaged : Paged X)
    {pa : Nat} (hC : C.Ok os) (W : WalksK pa C jt) (hl1 : LaneSym X X.v.c1.lane C.w1)
    (hl2 : LaneSym X X.v.c2.lane C.w2)
    (hz : C.sameRw = true → X.v.c1.lane.toNat = 0 ∧ X.v.c2.lane.toNat = 0)
    {st : MachineState} (hE : AtP k X C.ens (PN X fr) st)
    (hnl : NlimIn C fr := by intro _ h; cases h) :
    Eventually ρ.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ ρ.Stp st') st := by
  have fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually ρ.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ ρ.Stp st') st' :=
    fun _ ⟨_, hG'⟩ ↦ ((grow_next hp.ok hp.hin hp.code H hC W.g hG').bindR fun _ ⟨_, hV⟩ ↦
      ev_next hp.ok hp.hin hp.code H hC hl1 hl2 W.v hV).monoR fun _ h ↦ .inl h
  have fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually ρ.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ ρ.Stp st') st' := by
    rcases W.r with hr | hr
    · rw [hr]; exact fromGrow
    · exact fun _ ⟨_, hR⟩ ↦ (ret_grow hp.ok hp.hin hp.code H hC hr hR).bindR fromGrow
  have fromCell : ∀ st', AtP k X C.cell (PC X fr) st' →
      Eventually ρ.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ ρ.Stp st') st' :=
    fun _ ⟨_, hc⟩ ↦ (cell_next hp.ok hp.hin hp.code H hC hl1 hl2 hz W.c hc).bindR fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hp.ok hp.full hp.hin hp.code hG H hC W.t fromRet fromGrow hT).bindR fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ linked_next hp.ok hp.full hp.hin hp.code hSp H hC W.l W.a hL) fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  obtain ⟨_, hN⟩ := hE
  refine (ens_nextK hp hO H hpaged hC hnl W.n hN).bindR fun st' h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hp.ok hp.hin hp.code H hC W.p hP).bindR fromCell
  · exact fromCell st' h
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
