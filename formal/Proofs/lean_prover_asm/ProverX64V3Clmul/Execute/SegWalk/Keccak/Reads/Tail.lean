module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Copy
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Tail

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: `bump(a)` after the copy

From the copy's end `R0` (5027), a second entry of the bump kit (`RowKit.Bump`), the piece's
context any `RC` whose machine is the copy's: the own test again, then

- an own cell below the pages' count: `S2`, `C2` (the kit's `entry_page_u`, `page_cell`,
  `cell_tag`);
- any other: `Segment::over` (`entry_over_u`) to `O2`, the overlay cell's count raised, the pending
  counts' `grow_one` if full (`over_pend`, `over_grow`, back at `Gr`), the push (`pend_store`,
  `pend_tag_b`);
- a page past the pages' count (the bounds panic, 9665): dead, an own cell's page is one of the
  `n` (`ownPaged`);

to `bump(a)`'s end at `X` (4969, the read's top limb zero) or `W` (9628, `KeccakInput`), the read's
lanes and the loop's ghosts kept (`Kq`). `from_R0` composes the paths.

The code raises a count by `leal 1(%r13)`, where the kit expects `incl`; `Match.fixS` restates such
a leaf's stores with the kit's values (`fixS`), equal in every environment (`fixV_eval`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 σPageOf σCellOf σPend σPendS cntS countsS)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh loads)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverX64V3Clmul.Execute.SegWalk.Deref.Read (v30_low pageT_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **What the bump keeps**: the read's lanes, the loop's ghosts. -/
def Kq (w : LeanVM.Parameters.E) (v g : Nat → BitVec 64) : Prop := LanesAt g w ∧ GV v g

/-- **The bump's end**: `X` with the read's top limb zero, `W` with it not, the ghosts kept; or a
stop entry. -/
abbrev TailGoal [Host] (ρ : RunCfg) (k : Nat) (r : RC) (a : Nat) (w : LeanVM.Parameters.E)
    (v : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ g, r.At k X (r.qTag a) g st ∧ Kq w v g ∧ w.c2 = 0) ∨
    (∃ g, r.At k W (r.qTag a) g st ∧ Kq w v g ∧ w.c2 ≠ 0) ∨ ρ.Stp st

/-- The ghosts `Kq` reads: the lanes' and `keepG`. -/
def kqKeys : List Nat := [25, 26, 28] ++ keepG

end

public section

/-! ## `leal` for `incl` -/

section fix

variable [Kraken.Labels]

theorem cntL_eval (env : Env) : cntL.eval env = cntS.eval env := by
  simp only [cntL, cntS, Sym.eval, UnOp.apply, BinOp.apply, ext, low, Width.bits,
    BitVec.setWidth_eq]
  rw [BitVec.setWidth_add _ _ (by decide)]

theorem countsL_eval (env : Env) :
    (Sym.un .trunc .W32 countsL).eval env = (Sym.un .trunc .W32 countsS).eval env := by
  simp only [countsL, countsS, Sym.eval, SBool.eval, cntL_eval]
  rfl

theorem fixV_eval (env : Env) (v : Sym) : (fixV v).eval env = v.eval env := by
  unfold fixV
  split_ifs with h1 h2
  · rw [h1]; exact (cntL_eval env).symm
  · rw [h2]; exact (countsL_eval env).symm
  · rfl

omit [Kraken.Labels] in
theorem findWrite_fix (r i : Nat) :
    ∀ ws : List Write, findWrite r i (ws.map fun w ↦ { w with v := fixV w.v }) =
      (findWrite r i ws).map fun p ↦ (fixV p.1, p.2)
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, findWrite]
    split <;> simp [findWrite_fix r i ws]

/-- **A leaf restated with the kit's values** matches as the leaf does. -/
theorem Match.fixS {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) :
    Match env (fixS S) m :=
  { hm with
    mem := fun r b n hr i hi ↦ by
      rw [hm.mem r b n hr i hi]
      show memByte env S.mem r b i = memByte env (S.mem.map fun w ↦ { w with v := fixV w.v }) r b i
      unfold memByte
      rw [findWrite_fix]
      cases findWrite r i S.mem with
      | none => rfl
      | some p => simp [fixV_eval] }

end fix

variable {w : LeanVM.Parameters.E} {v : Nat → BitVec 64}

theorem K_zero {x : LeanVM.Parameters.K} (h : x.lane.toBitVec = 0#64) : x = 0 := by
  obtain ⟨l⟩ := x
  have hl : l = 0 := UInt64.toBitVec_inj.1 h
  subst hl
  rfl

/-- The top limb's zero test (`testq %rdi, %rdi`), from the ghosts. -/
theorem top_eval [Kraken.Labels] {env : Env} (hK : Kq w v env.vars) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 28) (.var 28)) (.lit 0)).eval env =
      decide (w.c2 = 0) := by
  have h28 : env.vars 28 = w.c2.lane.toBitVec := hK.1.2.2
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h28,
    BitVec.and_self]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine Bool.eq_iff_iff.2 ?_
  rw [beq_iff_eq, decide_eq_true_iff]
  constructor
  · exact K_zero
  · intro h; rw [h]; rfl

theorem top_not_eval [Kraken.Labels] {env : Env} (hK : Kq w v env.vars) :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 28) (.var 28)) (.lit 0))).eval env =
      !decide (w.c2 = 0) := by
  show (!(SBool.cmp .eq .W64 (.bin .and .W64 (.var 28) (.var 28)) (.lit 0)).eval env) = _
  rw [top_eval hK]

/-- `O2` as the kit's constructor states it. -/
theorem O2_eq : O2 = RowKit.overOf readDirty 5072
    (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rax, .ptr 3 0)]) (keepW ++ laneW ++ spillW)
      5082 := rfl

theorem fl_ok : RowKit.FrameLim [(0, 32, 48)] := RowKit.FrameLim.one (by decide)

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC} {a : Nat}

theorem Kq_gOf {σ : List (Nat × Sym)} (hσ : kqKeys.all (fun j ↦ σ.lookup j == none) = true)
    {env : Env} (hK : Kq w v env.vars) : Kq w v (gOf σ env) := by
  have hk : ∀ j ∈ kqKeys, gOf σ env j = env.vars j := fun j hj ↦ by
    have := List.all_eq_true.1 hσ j hj
    simp only [beq_iff_eq] at this
    exact gOf_keep this
  refine ⟨⟨(hk 25 (by decide)).trans hK.1.1, (hk 26 (by decide)).trans hK.1.2.1,
    (hk 28 (by decide)).trans hK.1.2.2⟩, fun j hj ↦ (hk j ?_).trans (hK.2 j hj)⟩
  exact List.mem_append_right _ hj

theorem Kq_gC {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hσ : kqKeys.all (fun j ↦ σ.lookup j == none && !(res.map (·.2)).contains j) = true)
    {env : Env} {d : MachineData} (hK : Kq w v env.vars) : Kq w v (gC σ res [] env d) := by
  have hk : ∀ j ∈ kqKeys, gC σ res [] env d j = env.vars j := fun j hj ↦ by
    have := List.all_eq_true.1 hσ j hj
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact RowKit.RC.gC_keep this.1 this.2
  refine ⟨⟨(hk 25 (by decide)).trans hK.1.1, (hk 26 (by decide)).trans hK.1.2.1,
    (hk 28 (by decide)).trans hK.1.2.2⟩, fun j hj ↦ (hk j ?_).trans (hK.2 j hj)⟩
  exact List.mem_append_right _ hj

/-! ## The bump's end -/

/-- **From an own cell** (`C2`): its count, `counts` and `nbump` raised; `X` or `W` by the top
limb. -/
theorem from_C2 (B : r.BPre a) (hp : Under ρ k r.ctx) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k C2 (r.qCell a) g st) (hK : Kq w v g) :
    Eventually ρ.tr (TailGoal ρ k r a w v) st := by
  obtain ⟨-, -, -, -, -, -, rC2, -⟩ := rsp_read
  obtain ⟨okX, okW⟩ := ok_C2
  obtain ⟨mc1, mc2, mc3⟩ := mem_C2
  have hK' : Kq w v (gOf RowKit.σCnt (C2.envAt k g st.data)) :=
    Kq_gOf (by decide +kernel) hK
  refine hp.walk hA (hA.cut_cell hp.ok hp.hin) wC2 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf, and_true] at hc
  · rw [top_eval (env := C2.envAt k g st.data) hK] at hc
    exact .done _ (.inl ⟨_, RowKit.RC.cell_tag B.toBLoc (o := 56) rC2 hA (Match.fixS hm) hpc okX mc1 mc2
      mc3, hK', by simpa using hc⟩)
  · rw [top_eval (env := C2.envAt k g st.data) hK] at hc
    exact .done _ (.inr (.inl ⟨_, RowKit.RC.cell_tag B.toBLoc (o := 56) rC2 hA (Match.fixS hm) hpc okW mc1
      mc2 mc3, hK', by simpa using hc⟩))

/-- **From the push's slot** (`H`): the pending count pushed, `nbump` raised; `X` or `W` by the
top limb. -/
theorem from_H (B : r.BPre a) (hp : Under ρ k r.ctx) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k H (r.qPendS a) g st) (hK : Kq w v g) :
    Eventually ρ.tr (TailGoal ρ k r a w v) st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, rH, -⟩ := rsp_read
  obtain ⟨okX, okW⟩ := ok_H
  obtain ⟨mh1, mh2, mh3, mh4⟩ := mem_H
  obtain ⟨-, -, h30, -⟩ := hA.p
  have hx : NativeRustcX64.Sym.low .W32 ((Sym.var 30).eval (H.envAt k g st.data)) =
      BitVec.ofNat 32 a := v30_low h30
  have hK' : Kq w v (gOf σpushX (H.envAt k g st.data)) := Kq_gOf (by decide +kernel) hK
  refine hp.walk hA (hA.cut_pendS hp.ok hp.hin) wH ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf, and_true] at hc
  · -- 9628, `KeccakInput`
    rw [top_not_eval (env := H.envAt k g st.data) hK] at hc
    exact .done _ (.inr (.inl ⟨_, RowKit.RC.pend_tag_b B.toBLoc rH hA hm hpc okW mh1 (nb := nbH) mh2
      (fun _ h hb ↦ Deref.Read.nbH_eval h hb) mh3 hx mh4, hK', by simpa using hc⟩))
  · rw [top_not_eval (env := H.envAt k g st.data) hK] at hc
    exact .done _ (.inl ⟨_, RowKit.RC.pend_tag_b B.toBLoc rH hA hm hpc okX mh1 (nb := nbH) mh2
      (fun _ h hb ↦ Deref.Read.nbH_eval h hb) mh3 hx mh4, hK', by simpa using hc⟩)

/-- **From the push's room** (`G`, or `Gr` back from `grow_one`) to its slot. -/
theorem from_G (B : r.BPre a) (hp : Under ρ k r.ctx) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k G (r.qPend a) g st) (hK : Kq w v g) :
    Eventually ρ.tr (TailGoal ρ k r a w v) st := by
  obtain ⟨-, -, -, -, -, -, -, -, rG, -⟩ := rsp_read
  refine hp.walk hA (hA.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wG ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact from_H B hp (RowKit.RC.pend_store B.toBLoc rG hA hm hpc ok_G_H) (Kq_gOf (by decide +kernel) hK)

theorem from_Gr (B : r.BPre a) (hp : Under ρ k r.ctx) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k Gr (r.qPend a) g st) (hK : Kq w v g) :
    Eventually ρ.tr (TailGoal ρ k r a w v) st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rGr, -⟩ := rsp_read
  refine hp.walk hA (hA.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wGr ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact from_H B hp (RowKit.RC.pend_store B.toBLoc rGr hA hm hpc ok_Gr_H) (Kq_gOf (by decide +kernel) hK)

/-- **From the overlay cell** (`O2`): its count raised, `grow_one` if the pending counts are full,
to the push. -/
theorem from_O2 (B : r.BPre a) (hp : Under ρ k r.ctx)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k O2 (r.qOver a) g st) (hK : Kq w v g) :
    Eventually ρ.tr (TailGoal ρ k r a w v) st := by
  obtain ⟨-, -, -, -, -, -, -, rO2, -⟩ := rsp_read
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok_O2_grow
  obtain ⟨mo0, mo1⟩ := mem_O2
  have hok := ok_O2_G
  rw [O2_eq] at hok cg cc ch
  rw [O2_eq] at hA
  refine hp.walk hA (hA.cut_over hp.ok hp.hin) wO2 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact from_G B hp (RowKit.RC.over_pend B.toBLoc (o := 56) (fl := [(0, 32, 48)]) rO2 hA
      (Match.fixS hm) hc hpc hok mo0 (by decide) fl_ok) (Kq_gOf (by decide +kernel) hK)
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (RowKit.RC.over_grow hp.full hp.hin B.toBLoc (o := 56) (fl := [(0, 32, 48)]) hG rO2 hA
      (Match.fixS hm) hc hpc cg cw cc ch crd crs mo1 (by decide) fl_ok).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact from_Gr B hp h2 (Kq_gC (by decide +kernel) hK)
    · exact .done _ (.inr (.inr h2))

/-! ## From `R0` -/

/-- **A leaf that writes only frame bytes keeps the machine on its segment.** -/
theorem seg_frame_leaf (P : r.Pre) {A B : Cut2} (hrs : A.rs = rs0 ++ [])
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) {σc : RtState}
    {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} (hS : r.Seg σc hc sc tbc st.data)
    {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d')
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true) (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1160)
    (hl : RowKit.limOk lim = true) : r.Seg σc hc sc tbc d' := by
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h0, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hF := (RowKit.RC.Seg.frameOk P hS).1
  have hnwF : NoWrap (r.c.R - 8#64) 2808 := hF.noWrap
  obtain ⟨hk, hso⟩ := RowKit.RC.leaf_same hA hm hok
  refine RowKit.RC.leaf_seg P.toLoc hrs hrsp hA hS hm hok hl (fun a ⟨q, hq, _⟩ ↦ ?_) rfl rfl
    (H.agree hk fun a hfoot ↦ hso a fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_)
  · rw [List.mem_filter] at hq
    have := (hlim q hq.1).1
    simp only [decide_eq_true_eq] at hq
    omega
  · obtain ⟨hq0, hq8⟩ := hlim q hq
    rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact foot_not_frame H hF hfoot ((inRange_toNat hnwF).2 ⟨by omega, by omega⟩)

/-- **`used`'s word kept** across a leaf that writes at most frame bytes. -/
theorem used_kept (B : r.BPre a) {A : Cut2} (hrs : A.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k A Q g st) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hwl : writesWithin S lim = true) (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808) :
    WordAt d'.dmem (r.c.sa + 248#64) 8 sc.seg.used := by
  have P := B.pre
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h0, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hF := (RowKit.RC.Seg.frameOk P hS).1
  have hnwF : NoWrap (r.c.R - 8#64) 2808 := hF.noWrap
  have hso := hm.sameOutside_within hA.wf hwl
  refine (Scalars.of_full H.full).used.of_agree fun i hi ↦ hso _ fun hin ↦ ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  obtain ⟨hq0, hq8⟩ := hlim q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine foot_not_frame H hF (.inl ⟨_, List.mem_cons_self, inRange_of_off
    (H.disj.1 _ List.mem_cons_self) (o := 248) (k := 8) (by show 248 + 8 ≤ segBytes; decide)
    (inRange_off0 hi)⟩) ?_
  show InRange (r.c.R - 8#64) 2808 (r.c.sa + 248#64 + BitVec.ofNat 64 i)
  unfold NoWrap at hnwF
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF]
  omega

/-- **From `R0`** (`RowKit`'s `qE` of `a`, the own range's ends in ghosts 41 and 42, `used` at
least `a + 1`): `bump(a)` to its end at `X` or `W`, or a stop entry. -/
theorem from_R0 (B : r.BPre a) (hp : Under ρ k r.ctx) (hO : OverE ρ r.c.rt r.c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k R0 (r.qE a) g st) (hK : Kq w v g)
    (h41 : g 41 = BitVec.ofNat 64 r.s.seg.own.1.1) (h42 : g 42 = BitVec.ofNat 64 r.s.seg.own.1.2)
    (hua : a + 1 ≤ r.s.seg.used) :
    Eventually ρ.tr (TailGoal ρ k r a w v) st := by
  have P := B.pre
  obtain ⟨hg, -, h30g, σc, hc, tbc, hS, -⟩ := hA.p
  set EE := R0.envAt k g st.data with hEE
  have L : SegLoads EE hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  have h30 : EE.vars 30 = BitVec.ofNat 64 a := h30g
  obtain ⟨-, -, oA, oB⟩ := RowKit.own_evals_of L (v30_low h30) hacl
  have oC := Arith.Reads.below_eval (env := EE) (a := .var 41) (e := .var 30) h41 (v30_low h30)
    L.lt.1 hacl
  have oD := Arith.Reads.past_eval (env := EE) (b := .var 42) (e := .var 30) h42 (v30_low h30)
    L.lt.2.1 hacl
  have oE := Deref.Bumps.page_test L h30 hacl
  have oF := pageT_eval h30 hacl L.pages L.lt.2.2.2.2.1
  obtain ⟨ov0, ov1⟩ := ok_R0_R1
  have k2 := keep_R0
  obtain ⟨-, -, -, -, rR0, rS2, -⟩ := rsp_read
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n := B.pre.hf.ownPaged
  have rR1 : R1.S.reg .rsp = some (.ptr 0 8) := rsp_read.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hu : ∀ {S : SState} {d' : MachineData} {lim : List (Nat × Nat × Nat)}, Match EE S d' →
      writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808) →
      WordAt d'.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (a + 1)) := fun hm hwl hlim ↦ by
    rw [Nat.max_eq_left hua]
    exact used_kept B rfl hA hS hm hwl hlim
  have page : ∀ st1 : MachineState, Match EE wR0.S2 st1.data →
      st1.pc = Host.addrOf (k + 5048) → r.s.own a = true → a / pageCells < r.c.n →
      Eventually ρ.tr (TailGoal ρ k r a w v) st1 := by
    intro st1 hm hpc hown hpg
    have hP := RowKit.RC.entry_page_u B.toBLoc hiS_ok (A := R0) rfl rR0 hA hm hpc (σx := [])
      (by decide) (by decide) ok_R0_S2 (hu hm k2 fun q hq ↦ by cases hq) hown hpg
    refine hp.walk hP (hP.cut_page hp.ok hp.hin) wS2 ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    exact from_C2 B hp (RowKit.RC.page_cell B.toBLoc offS_ok rS2 hP hm2 hpc2 ok_S2_C2)
      (Kq_gOf (by decide +kernel) (Kq_gOf (by decide +kernel) hK))
  have toR1 : ∀ {S : SState}, RowKit.EdgeChk [] R0 R1 3 S [(0, 40, 48)] = true →
      ∀ st1 : MachineState, Match EE S st1.data → st1.pc = Host.addrOf (k + R1.i) →
      r.s.own a = false → Eventually ρ.tr (TailGoal ρ k r a w v) st1 := by
    intro S hok st1 hm hpc hown
    simp only [RowKit.EdgeChk, Bool.and_eq_true] at hok
    obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
    have hS1 : r.Seg σc hc r.s tbc st1.data :=
      seg_frame_leaf P rfl rR0 hA hS hm hok (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact ⟨rfl, by decide⟩) (by decide)
    have hR1 : r.At k R1 (r.qE a) (gOf [] EE) st1 :=
      RowKit.RC.next (B := R1) hA hm hpc hok hcov hhi (by decide)
        (fresh2_none (by simp [R1, RowKit.entryOf, RowKit.mkCut, rs0]))
        (fun q hq ↦ by simp [R1, RowKit.entryOf, RowKit.mkCut] at hq) rfl
        ⟨(gOf_keep (by decide)).trans h30g, σc, hc, tbc, hS1, trivial⟩
    have hK1 : Kq w v (gOf [] EE) := Kq_gOf (by decide +kernel) hK
    obtain ⟨hcall0, hkeep1⟩ := ok_R1_O2
    refine hp.walk hR1 (hR1.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wR1 ⟨rfl, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    have hok2 := hcall0
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok2
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov2⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok2
    rw [O2_eq] at hcall hcov2
    have h30' : (R1.envAt k (gOf [] EE) st1.data).vars 30 = BitVec.ofNat 64 a :=
      (gOf_keep (by decide)).trans h30
    have hx : NativeRustcX64.Sym.low .W32 (T.eval (R1.envAt k (gOf [] EE) st1.data)) =
        BitVec.ofNat 32 a := T_low h30' hacl
    have hu1 : WordAt st2.data.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (a + 1)) := by
      rw [Nat.max_eq_left hua]
      exact used_kept B rfl hR1 hS1 hm2 hkeep1 fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact ⟨rfl, by decide⟩
    have h1 := RowKit.RC.entry_over_u hp.full hp.hin B.toBLoc hO (A := R1) rfl rR1 hR1 hm2 hpc2 hcall hwl hcov2 hhb
      hrsp1 hrdi hrsi hx hu1 hown
    refine h1.bindR fun st3 h3 ↦ ?_
    rcases h3 with h3 | h3
    · rw [← O2_eq] at h3
      exact from_O2 B hp hG h3 (Kq_gC (by decide +kernel) hK1)
    · exact .done _ (.inr (.inr h3))
  -- the leaves: 5068 (`S0`, `S1`), 9665 (dead), 5048 (`S2`); again; 5048, 9665 (dead)
  refine hp.walk hA (hA.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wR0 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk EE _ at hc <;>
    simp only [CondsOk, AllOf, oA, oB, oC, oD, oE, oF, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact toR1 ov0 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact toR1 ov1 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · -- 9665: an own cell's page is one of the `n` (`ownPaged`), dead
    exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact toR1 ov0 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact toR1 ov1 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · -- 9665: an own cell's page is one of the `n` (`ownPaged`), dead
    exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · -- 9665: an own cell's page is one of the `n` (`ownPaged`), dead
    exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
