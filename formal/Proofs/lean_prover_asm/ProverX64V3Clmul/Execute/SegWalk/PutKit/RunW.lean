module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.StepsL

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy's run, any word, any cell cuts

A copy runs from its cut after `ensure(t)` to its cut after `put` (`run_ensW`). This is the run of
every copy; `PutKit.RunL`'s `run_ensL` and `PutKit.Run`'s `run_ens` are its instances. Beyond the
kit's leaf kinds (`PutKit.Steps`, `PutKit.StepsL`), a copy states:

- the word's lanes as its code holds them (`Lanes`: `Lanes.zero` for a word of one lane, the
  others the literal `0`; `Lanes.full` for a word in ghosts `30` to `32`), which its store's tests
  compare (`cAtomsW`) and its store and push write;
- its cell cuts (`CutsW`): `Segment::over` returns to `cell`, the own cell's page slot reaches
  any of `cell :: cells` (a copy whose own path and over path join only after the state test has
  one cut per path), each a `CellCut`;
- the leaf kinds over these: `PLeafW` (the page's slot to a cell cut), `CLeafW` (the store's tests
  from a cell cut; written and the same word, the lanes rewritten or nothing written), `VLeafW`
  (the push), and `WalksW`.

The steps: `pgSlot_cellW`, `cell_nextW`, `ev_nextW`, then `run_ensW`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (state_eval load_word lane_eval eq64_eval
  word_eq_iff limAb)

@[expose] public section

/-- **The word's lanes as a copy's code holds them.** -/
structure Lanes where
  l0 : Sym
  l1 : Sym
  l2 : Sym

/-- A word of one lane (ghost `30`), its other lanes the literal `0`. -/
def Lanes.zero : Lanes := ⟨.var 30, .lit 0, .lit 0⟩

/-- A full word, its lanes in ghosts `30`, `31`, `32`. -/
def Lanes.full : Lanes := ⟨.var 30, .var 31, .var 32⟩

/-- **The lanes are the word's**, under any ghosts the kit keeps. -/
def Lanes.Ok [Kraken.Labels] (X : PCtx) (L : Lanes) : Prop :=
  LaneSym X X.v.c0.lane L.l0 ∧ LaneSym X X.v.c1.lane L.l1 ∧ LaneSym X X.v.c2.lane L.l2

/-- The store's atoms over the lanes `L`: `written` (`w`), each lane the word's (`b0`, `b1`,
`b2`). -/
def cAtomsW (L : Lanes) (w b0 b1 b2 : Bool) : List (SBool × Bool) :=
  [(stAtom, w), (SBool.cmp .eq .W64 (.load 2 0 8) L.l0, b0),
    (SBool.cmp .eq .W64 (.load 2 8 8) L.l1, b1), (SBool.cmp .eq .W64 (.load 2 16 8) L.l2, b2)]

/-- **A copy's cuts with its cell cuts**: `Segment::over` returns to `cell`; the own cell's page
slot reaches any of `cell :: cells`. -/
structure CutsW extends Cuts where
  cells : List Cut2

/-- A copy's cuts with the one cell cut `cell`. -/
def Cuts.toW (C : Cuts) : CutsW := { toCuts := C, cells := [] }

/-- **A cell cut's shape**: the slot's cell (born, region 2), the cell's dirty ranges `D` before
it; both of `cell`'s `put` done leaves covered. -/
structure CellCut (C : Cuts) (os : List Nat) (A : Cut2) : Prop where
  shape : Shape A [(22, 32)] os
  aliases : A.aliases = []
  born : A.born = [2]
  dirty : A.dirty = C.D ++ [(2, 0, 32)]
  covConf : (C.D ++ limAb).all (covered [] [] A C.exit) = true
  covSame : C.D.all (covered [] [] A C.exit) = true

/-- **A copy's cuts' shapes**, each further cell cut's too. -/
structure CutsW.Ok (C : CutsW) (os : List Nat) : Prop extends Cuts.Ok C.toCuts os where
  cellsOk : ∀ A ∈ C.cells, CellCut C.toCuts os A

/-- **The page's slot's leaf**, to a cell cut `B`: the cell `a22` its slot's page plus its
offset. -/
def PLeafW (C : CutsW) (lf : Leaf) : Prop :=
  ∃ B ∈ C.cell :: C.cells, lf.stop = .at B.i ∧
    ∃ a22, a22 = .bin .add .W64 (.load 2 0 8) (.var 36) ∧
      edgeOk2 [(22, a22)] C.pgSlot B 2 lf.S [] = true ∧
      C.pgSlot.dirty.all (covered [(22, a22)] [] C.pgSlot B) = true

/-- **A leaf of the store's tests** from the cell cut `A`, the word's lanes `L`: as `CLeaf`; written
and the same word, the lanes rewritten or nothing written. -/
def CLeafW (C : CutsW) (L : Lanes) (A : Cut2) (lf : Leaf) : Prop :=
  (lf.stop = .at C.stored.i ∧
    (∀ w b0 b1 b2, Consistent (cAtomsW L w b0 b1 b2) lf.conds = true → (!w) = true) ∧
    ∃ a48, a48 = .un (.zext .W8) .W32 (.load 2 28 1) ∧
      edgeOk2 [(48, a48)] A C.stored 2 lf.S [(2, 0, 32)] = true ∧
      C.D.all (covered [(48, a48)] [] A C.stored) = true ∧
      (∀ i < 8, findWrite 2 (0 + i) lf.S.mem = some (L.l0, i)) ∧
      (∀ i < 8, findWrite 2 (8 + i) lf.S.mem = some (L.l1, i)) ∧
      (∀ i < 8, findWrite 2 (16 + i) lf.S.mem = some (L.l2, i)) ∧
      (∀ i < 1, findWrite 2 (28 + i) lf.S.mem = some (.lit 2, i)) ∧
      (∀ i < 4, findWrite 2 (24 + i) lf.S.mem = none)) ∨
  (lf.stop = .at C.exit.i ∧
    (∀ w b0 b1 b2, Consistent (cAtomsW L w b0 b1 b2) lf.conds = true →
      (w && !(b0 && b1 && b2)) = true) ∧
    edgeOk2 [] A C.exit 2 lf.S limAb = true ∧
    (∀ i < 1, findWrite 1 (264 + i) lf.S.mem = some (.lit 1, i))) ∨
  (lf.stop = .at C.exit.i ∧
    (∀ w b0 b1 b2, Consistent (cAtomsW L w b0 b1 b2) lf.conds = true →
      (w && b0 && b1 && b2) = true) ∧
    (edgeOk2 [] A C.exit 2 lf.S [] = true ∨
      (edgeOk2 [] A C.exit 2 lf.S [(2, 8, 24)] = true ∧
        (∀ i < 8, findWrite 2 (8 + i) lf.S.mem = some (L.l1, i)) ∧
        (∀ i < 8, findWrite 2 (16 + i) lf.S.mem = some (L.l2, i)))))

/-- **The push**, as `VLeafL`, the event's word's lanes `L`. -/
def VLeafW (C : Cuts) (cg : Nat) (L : Lanes) (lf : Leaf) : Prop :=
  lf.stop = .at C.linked.i ∧
    edgeOk2 [] C.evSlot C.linked 2 lf.S [(1, 16, 24), (2, 0, 32)] = true ∧
    (C.evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] C.evSlot C.linked) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) lf.S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) lf.S.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) lf.S.mem = some (.un .trunc .W32 (.var cg), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) lf.S.mem = some (L.l0, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) lf.S.mem = some (L.l1, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) lf.S.mem = some (L.l2, i))

/-- **A copy's walks** over its cell's ghost `cg`, its own test's registers, the word's lanes
`L`: one from each cell cut. -/
structure WalksW (C : CutsW) (jt : List (Nat × Nat)) (cg : Nat) (R1 R2 Rf : Sym) (L : Lanes) :
    Prop where
  n : WalkOf jt C.ens (NLeafL C.toCuts cg R1 R2 Rf)
  p : WalkOf jt C.pgSlot (PLeafW C)
  c : ∀ A ∈ C.cell :: C.cells, WalkOf jt A (CLeafW C L A)
  t : WalkOf jt C.stored (TLeaf C.toCuts)
  r : C.ret = C.grow ∨ WalkOf jt C.ret (RLeaf C.toCuts)
  g : WalkOf jt C.grow (GLeaf C.toCuts)
  v : WalkOf jt C.evSlot (VLeafW C.toCuts cg L)
  l : WalkOf jt C.linked (LLeafL C.toCuts cg)
  a : WalkOf jt C.afterSpread (ALeaf C.toCuts)

end

public section

/-- A walk's leaves of a kind `K` are of any kind `K` implies. -/
theorem WalkOf.imp {jt : List (Nat × Nat)} {A : Cut2} {K K' : Leaf → Prop}
    (h : ∀ lf, K lf → K' lf) : WalkOf jt A K → WalkOf jt A K'
  | ⟨cs, lv, hw, hl⟩ => ⟨cs, lv, hw, fun lf hlf ↦ h lf (hl lf hlf)⟩

/-- `cell`'s shape. -/
theorem Cuts.Ok.cellCut {C : Cuts} {os : List Nat} (hC : C.Ok os) : CellCut C os C.cell :=
  ⟨hC.cell, hC.cellA, hC.cellB, hC.cellD, hC.covConf, hC.covSame⟩

/-- Each cell cut's shape. -/
theorem CutsW.Ok.cellCut {C : CutsW} {os : List Nat} (hC : C.Ok os) :
    ∀ A ∈ C.cell :: C.cells, CellCut C.toCuts os A
  | _, .head _ => hC.toOk.cellCut
  | A, .tail _ h => hC.cellsOk A h

variable [Kraken.Labels] {X : PCtx}

/-- A lane's value, under the kit's ghosts. -/
theorem LaneSym.eval_eq {x : UInt64} {l : Sym} (h : LaneSym X x l) {env : Env}
    (hg : Gh X env.vars) : l.eval env = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h1 := h env hg
  have h2 : (l.eval env).toNat < 256 ^ 8 := (l.eval env).isLt
  rwa [Nat.mod_eq_of_lt h2] at h1

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : CutsW}
  {jt : List (Nat × Nat)} {cg : Nat} {R1 R2 Rf : Sym} {L : Lanes}

theorem Lanes.zero_ok (hv1 : X.v.c1.lane.toNat = 0) (hv2 : X.v.c2.lane.toNat = 0) :
    Lanes.zero.Ok X :=
  ⟨LaneSym.v0, LaneSym.zero hv1, LaneSym.zero hv2⟩

theorem Lanes.full_ok : Lanes.full.Ok X := ⟨LaneSym.v0, LaneSym.v1, LaneSym.v2⟩

/-- **An own cell's place**: from the page's slot, the cell in its page, at a cell cut. -/
theorem pgSlot_cellW {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.pgSlot (PLeafW C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.pgSlot (PP X fr) g st) :
    Eventually E.tr (fun st' ↦ ∃ A ∈ C.cell :: C.cells, AtP k X A (PC X fr) st')
      st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine At2.walkE hR hp hA (cut_pg hR hI hC.pg hC.pgRo hA.p) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  · obtain ⟨B, -, hs, -⟩ := hl lf hlf
    rw [hs]; trivial
  obtain ⟨B, hB, hs, a22, rfl, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  have hB' := hC.cellCut B hB
  exact .done _ ⟨B, hB, pgCell_leaf H hC.pg hB'.shape hB'.aliases hB'.born hA rfl hok hcov rfl hm
    hpc⟩

/-- **The store's tests** from a cell cut `A`: not written, the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_nextW {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os) (hL : L.Ok X)
    {A : Cut2} (hA' : CellCut C.toCuts os A) (W : WalkOf jt A (CLeafW C L A))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PC X fr) g st) :
    Eventually E.tr
      (fun st' ↦ AtP k X C.stored (PT X fr) st' ∨ AtP k X C.exit (PX X fr) st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hcell : CellAt st.data.dmem (g 22) (cx X) := hcell
  have hg' : Gh X (A.envAt k g st.data).vars := hg
  have hb2 : (A.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions hA'.shape hg]; rfl)
  have eS : stAtom.eval (A.envAt k g st.data) = decide ((cx X).state = .written) := by
    have h : (!stAtom.eval (A.envAt k g st.data)) = decide ((cx X).state ≠ .written) :=
      state_eval hb2 hcell
    rw [← Bool.not_not (stAtom.eval _), h]
    simp
  have eL : ∀ (o : Nat) (s : Sym) (x y : UInt64),
      WordAt st.data.dmem (g 22 + BitVec.ofNat 64 o) 8 x.toNat → LaneSym X y s →
      (SBool.cmp .eq .W64 (.load 2 o 8) s).eval (A.envAt k g st.data) =
        decide (x.toBitVec = y.toBitVec) := fun o s x y hx hy ↦ by
    show CmpOp.apply .eq .W64 ((Sym.load 2 o 8).eval _) (s.eval _) = _
    rw [load_word hb2 hx, hy.eval_eq hg', lane_eval, eq64_eval]
  have hc0 : WordAt st.data.dmem (g 22 + BitVec.ofNat 64 0) 8 (cx X).word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  have e0 := eL 0 L.l0 _ _ hc0 hL.1
  have e1 := eL 8 L.l1 _ _ hcell.c1 hL.2.1
  have e2 := eL 16 L.l2 _ _ hcell.c2 hL.2.2
  refine At2.walkE hR hp hA (cut_cell hR hI hA'.shape hA.p) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  have hk := consistent_of (as := cAtomsW L _ _ _ _) ⟨eS, e0, e1, e2, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, a48, rfl, hok, hcov, c0, c1, c2, c3, ckeep⟩ |
    ⟨hs, hb, hok, hab⟩ | ⟨hs, hb, hsame⟩ <;> rw [hs] at hpc
  · have hnw : (cx X).state ≠ .written := by simpa using hb _ _ _ _ hk
    exact .done _ (.inl (store_leaf H hA'.shape hA'.born hA'.dirty hC.stored hC.storedA hA hnw rfl
      hok hcov c0 c1 c2 c3 ckeep hL.1 hL.2.1 hL.2.2 hm hpc))
  · have h := hb _ _ _ _ hk
    have hwr : (cx X).state = .written := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hne : (cx X).word ≠ X.v := fun he ↦ by
      obtain ⟨q0, q1, q2⟩ := word_eq_iff.1 he
      simp [q0, q1, q2] at h
    exact .done _ (.inr (conflict_leaf H hA'.shape hA'.born hA'.dirty hC.exit hC.exitA hA hwr hne
      hok hA'.covConf hab hm hpc))
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : (cx X).word = X.v := word_eq_iff.2 ⟨h.1.1.2, h.1.2, h.2⟩
    rcases hsame with hok | ⟨hok, hs1, hs2⟩
    · exact .done _ (.inr (same_leaf0 H hA'.shape hA'.born hA'.dirty hC.exit hC.exitA hA h.1.1.1
        heq hok hA'.covSame hm hpc))
    · exact .done _ (.inr (same_leaf H hA'.shape hA'.born hA'.dirty hC.exit hC.exitA hA h.1.1.1
        heq hok hA'.covSame hs1 hs2 hL.2.1 hL.2.2 hm hpc))

/-- **The event pushed**: from `evSlot`, the event `Put(t, v)` (its cell `cg`'s `u32`, its word's
lanes `L`) and the length plus one written, to `linked`. -/
theorem ev_nextW {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hLg : LowG X cg) (hC : C.Ok os)
    (hL : L.Ok X) (W : WalkOf jt C.evSlot (VLeafW C.toCuts cg L)) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH C.evSlot (PV X fr) g st) :
    Eventually E.tr (AtP k X C.linked (PL X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hg : Gh X g := hA.p.1
  refine At2.walkE hR hp hA (cut_ev hR hI hC.ev hA.p) hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov, p0, p1, p2, p3, p4, p5⟩ := hl lf hlf
  rw [hs] at hpc
  have he : ((Sym.un .trunc .W32 (.var cg)).eval (C.evSlot.envAt k g st.data)).toNat % 2 ^ 32 =
      X.t := by
    show (((g cg).setWidth 32).setWidth 64).toNat % 2 ^ 32 = X.t
    have htl := H.tlt
    rw [hLg g hg]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  exact .done _ (push_leafL H hC.ev hC.evB hC.linked hC.linkedA hA hok hcov p0 p1 p2 he
    p3 p4 p5 hL.1 hL.2.1 hL.2.2 hm hpc)

/-- **A copy's run**: from `ens` (after `ensure(t)`), `put(t, v)` done at `exit`, or a stop
entry; the cell `t` the low 32 bits of `cg`, the word's lanes `L`. -/
theorem run_ensW {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X fr os) (hLg : LowG X cg)
    (hC : C.Ok os) (hL : L.Ok X) (W : WalksW C jt cg R1 R2 Rf L) {st : MachineState}
    (hE : AtP k X C.ens (PN X fr) st) :
    Eventually E.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ E.Stp st') st := by
  have fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st' :=
    fun _ ⟨_, hG'⟩ ↦ ((grow_next hR hI hp H hC.toOk W.g hG').bindR fun _ ⟨_, hV⟩ ↦
      ev_nextW hR hI hp H hLg hC hL W.v hV).monoR fun _ h ↦ .inl h
  have fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st' := by
    rcases W.r with hr | hr
    · rw [hr]; exact fromGrow
    · exact fun _ ⟨_, hRt⟩ ↦ (ret_grow hR hI hp H hC.toOk hr hRt).bindR fromGrow
  have fromCell : ∀ A ∈ C.cell :: C.cells, ∀ st', AtP k X A (PC X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ E.Stp st') st' :=
    fun A hA _ ⟨_, hc⟩ ↦ (cell_nextW hR hI hp H hC hL (hC.cellCut A hA) (W.c A hA) hc).bindR fun _ h ↦
      h.elim
        (fun ⟨_, hT⟩ ↦ (stored_next hR hF hI hp hG H hC.toOk W.t fromRet fromGrow hT).bindR fun _ h ↦ h.elim
          (fun ⟨_, hL'⟩ ↦ linked_nextL hR hF hI hp hSp H hLg hC.toOk W.l W.a hL') fun h ↦ .done _ (.inr h))
        fun h ↦ .done _ (.inl h)
  obtain ⟨_, hN⟩ := hE
  refine (ens_nextL hR hF hI hp hO H hLg hC.toOk W.n hN).bindR fun st' h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cellW hR hI hp H hC W.p hP).bindR fun st'' ⟨A, hA, h⟩ ↦ fromCell A hA st'' h
  · exact fromCell C.cell List.mem_cons_self st' h
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
