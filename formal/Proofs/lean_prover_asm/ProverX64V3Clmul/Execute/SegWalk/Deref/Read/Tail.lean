module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Copy
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Pend

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: `bump(a)` after the copy

From the copy's end `R0` (5304), a second entry of the bump kit (`RowKit.Bump`), the piece's
context any `RC` whose machine is the copy's: the own test again, then

- an own cell below the pages' count: `S2`, `C2` (the kit's `entry_page_u`, `page_cell`,
  `cell_tag`);
- any other: `Segment::over` (`entry_over_u`) to `O2`, the overlay cell's count raised, the pending
  counts' `grow_one` if full (`over_pend`, `over_grow`), the push (`pend_store`, `pend_tag_b`);
- a page past the pages' count: the bounds panic (9665), dead (`ownPaged_page_lt`);

to `bump(a)`'s end at `X` (5456, `p`'s lanes 1 and 2 zero) or `W` (9938, `p.as_base()`'s
`WildPointer`), the ghosts `o3` and `p`'s lanes kept (`Kp`). `from_R0` composes the paths.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 σPageOf σCellOf σPend σPendS)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh loads gC_keep)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The ghosts the bump keeps**: `o3` (54), `v`'s lanes (25, 26, 28). -/
def Kp (o3 : Nat) (v : LeanVM.Parameters.E) (g : Nat → BitVec 64) : Prop :=
  g 54 = BitVec.ofNat 64 o3 ∧ LanesAt g v

/-- `v`'s lanes 1 and 2 are zero: `v` is in the base field. -/
abbrev Lz (v : LeanVM.Parameters.E) : Prop := v.c2.lane.toBitVec = 0#64 ∧ v.c1.lane.toBitVec = 0#64

/-- **The bump's end**: `X` with `v`'s lanes 1, 2 zero, `W` with them not, the ghosts kept; or a
stop entry. -/
abbrev TailGoal [Host] (ρ : RunCfg) (k : Nat) (r : RC) (a o3 : Nat) (v : LeanVM.Parameters.E)
    (st : MachineState) : Prop :=
  (∃ g, r.At k X (r.qTag a) g st ∧ Kp o3 v g ∧ Lz v) ∨
    (∃ g, r.At k W (r.qTag a) g st ∧ Kp o3 v g ∧ ¬ Lz v) ∨ ρ.Stp st

end

public section

variable {o3 : Nat} {v : LeanVM.Parameters.E}

/-- The zero test of `v`'s lanes 2 and 1, from the ghosts. -/
theorem lz_eval [Kraken.Labels] {env : Env} (hK : Kp o3 v env.vars) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.var 28) (.var 26)) (.lit 0)).eval env = decide (Lz v) :=
  zero2_eval (show (Sym.var 28).eval env = _ from hK.2.2.2)
    (show (Sym.var 26).eval env = _ from hK.2.2.1)

theorem lz_not_eval [Kraken.Labels] {env : Env} (hK : Kp o3 v env.vars) :
    (SBool.not (.cmp .eq .W64 (.bin .or .W64 (.var 28) (.var 26)) (.lit 0))).eval env =
      !decide (Lz v) := by
  show (!(SBool.cmp .eq .W64 (.bin .or .W64 (.var 28) (.var 26)) (.lit 0)).eval env) = _
  rw [lz_eval hK]

/-- `O2` as the kit's constructor states it. -/
theorem O2_eq : O2 = RowKit.overOf readDirty 5432
    (keepR ++ [(.r14, T), (.rax, .ptr 3 0), (.rbx, .var 25)]) (keepW ++ laneW) 5444 := rfl

theorem fl_ok : RowKit.FrameLim [(0, 40, 41)] := RowKit.FrameLim.one (by decide)

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC} {a : Nat}

theorem Kp_gOf {σ : List (Nat × Sym)} (h54 : σ.lookup 54 = none)
    (h25 : σ.lookup 25 = none) (h26 : σ.lookup 26 = none) (h28 : σ.lookup 28 = none) {env : Env}
    (hK : Kp o3 v env.vars) : Kp o3 v (gOf σ env) :=
  ⟨(gOf_keep h54).trans hK.1, (gOf_keep h25).trans hK.2.1, (gOf_keep h26).trans hK.2.2.1,
    (gOf_keep h28).trans hK.2.2.2⟩

theorem Kp_gC {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (h54 : σ.lookup 54 = none) (h25 : σ.lookup 25 = none) (h26 : σ.lookup 26 = none)
    (h28 : σ.lookup 28 = none) (hr : ((res.map (·.2)).contains 54 || (res.map (·.2)).contains 25 ||
      (res.map (·.2)).contains 26 || (res.map (·.2)).contains 28) = false) {env : Env}
    {d : MachineData} (hK : Kp o3 v env.vars) : Kp o3 v (gC σ res [] env d) := by
  simp only [Bool.or_eq_false_iff] at hr
  obtain ⟨⟨⟨r54, r25⟩, r26⟩, r28⟩ := hr
  exact ⟨(gC_keep h54 r54).trans hK.1, (gC_keep h25 r25).trans hK.2.1,
    (gC_keep h26 r26).trans hK.2.2.1, (gC_keep h28 r28).trans hK.2.2.2⟩


/-! ## The bump's end -/

/-- **From an own cell** (`C2`): its count, `counts` and `nbump` raised; `X` or `W` by `v`'s
lanes. -/
theorem from_C2 (hR : ρ.Ok) (hI : HIn ρ r.ctx) (B : r.BPre a) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k C2 (r.qCell a) g st) (hK : Kp o3 v g) :
    Eventually ρ.tr (TailGoal ρ k r a o3 v) st := by
  obtain ⟨-, -, -, -, -, -, rC2, -⟩ := rsp_read
  obtain ⟨okX, okW⟩ := ok_C2
  obtain ⟨mc1, mc2, mc3⟩ := mem_C2
  have hK' : Kp o3 v (gOf RowKit.σCnt (C2.envAt k g st.data)) :=
    Kp_gOf (by decide) (by decide) (by decide) (by decide) hK
  refine At2.walkE hR hp hA (hA.cut_cell hR hI) wC2 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf, and_true] at hc <;>
    rw [lz_eval (env := C2.envAt k g st.data) hK] at hc
  · exact .done _ (.inl ⟨_, RowKit.RC.cell_tag B (o := 168) rC2 hA hm hpc okX mc1 mc2 mc3, hK',
      of_decide_eq_true hc⟩)
  · exact .done _ (.inr (.inl ⟨_, RowKit.RC.cell_tag B (o := 168) rC2 hA hm hpc okW mc1 mc2 mc3,
      hK', of_decide_eq_false hc⟩))

/-- **From the push's slot** (`H`): the pending count pushed, `nbump` raised; `X` or `W` by `v`'s
lanes. -/
theorem from_H (hR : ρ.Ok) (hI : HIn ρ r.ctx) (B : r.BPre a) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k H (r.qPendS a) g st) (hK : Kp o3 v g) :
    Eventually ρ.tr (TailGoal ρ k r a o3 v) st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, rH, -⟩ := rsp_read
  obtain ⟨okX, okW⟩ := ok_H
  obtain ⟨mh1, mh2, mh3, mh4⟩ := mem_H
  obtain ⟨-, -, h30, -⟩ := hA.p
  have hx : NativeRustcX64.Sym.low .W32 ((Sym.var 30).eval (H.envAt k g st.data)) =
      BitVec.ofNat 32 a := v30_low h30
  have hK' : Kp o3 v (gOf [(40, .bin .add .W64 (.var 36) (.lit 1))] (H.envAt k g st.data)) :=
    Kp_gOf (by decide) (by decide) (by decide) (by decide) hK
  refine At2.walkE hR hp hA (hA.cut_pendS hR hI) wH ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf, and_true] at hc <;>
    rw [lz_not_eval (env := H.envAt k g st.data) hK] at hc
  · -- 9938, the `WildPointer`
    exact .done _ (.inr (.inl ⟨_, RowKit.RC.pend_tag_b B rH hA hm hpc okW mh1 (nb := nbH) mh2
      (fun _ h hb ↦ nbH_eval h hb) mh3 hx mh4, hK', of_decide_eq_false (by simpa only [Bool.not_eq_true'] using hc)⟩))
  · exact .done _ (.inl ⟨_, RowKit.RC.pend_tag_b B rH hA hm hpc okX mh1 (nb := nbH) mh2
      (fun _ h hb ↦ nbH_eval h hb) mh3 hx mh4, hK', of_decide_eq_true (by simpa only [Bool.not_eq_false'] using hc)⟩)

/-- **From the push's room** (`G`) to its slot. -/
theorem from_G (hR : ρ.Ok) (hI : HIn ρ r.ctx) (B : r.BPre a) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k G (r.qPend a) g st) (hK : Kp o3 v g) :
    Eventually ρ.tr (TailGoal ρ k r a o3 v) st := by
  obtain ⟨-, -, -, -, -, -, -, -, rG, -⟩ := rsp_read
  refine At2.walkE hR hp hA (hA.cut0 hR hI rfl RowKit.ro2_mkCut) wG ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact from_H hR hI B hp (RowKit.RC.pend_store B rG hA hm hpc ok_G_H)
    (Kp_gOf (by decide) (by decide) (by decide) (by decide) hK)

/-- **From the overlay cell** (`O2`): its count raised, `grow_one` if the pending counts are full,
to the push. -/
theorem from_O2 (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ r.ctx) (B : r.BPre a) (hp : Placed code k)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k O2 (r.qOver a) g st) (hK : Kp o3 v g) :
    Eventually ρ.tr (TailGoal ρ k r a o3 v) st := by
  obtain ⟨-, -, -, -, -, -, -, rO2, -⟩ := rsp_read
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok_O2_grow
  obtain ⟨mo0, mo1⟩ := mem_O2
  have hok := ok_O2_G
  rw [O2_eq] at hok cg cc ch
  rw [O2_eq] at hA
  refine At2.walkE hR hp hA (hA.cut_over hR hI) wO2 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact from_G hR hI B hp (RowKit.RC.over_pend B (o := 168) (fl := [(0, 40, 41)]) rO2 hA hm hc hpc hok
      mo0 (by decide) fl_ok) (Kp_gOf (by decide) (by decide) (by decide) (by decide) hK)
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (RowKit.RC.over_grow hF hI B (o := 168) (fl := [(0, 40, 41)]) hG rO2 hA hm hc hpc cg cw cc ch crd
      crs mo1 (by decide) fl_ok).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact from_G hR hI B hp h2 (Kp_gC (by decide) (by decide) (by decide) (by decide) rfl hK)
    · exact .done _ (.inr (.inr h2))

/-! ## From `R0` -/

/-- **`used`'s word kept** across a leaf that writes at most the return slot. -/
theorem used_kept (B : r.BPre a) {A : Cut2} (hrs : A.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k A Q g st) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hwl : writesWithin S lim = true) (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 8) :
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
theorem from_R0 (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ r.ctx) (B : r.BPre a) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k R0 (r.qE a) g st) (hK : Kp o3 v g)
    (h41 : g 41 = BitVec.ofNat 64 r.s.seg.own.1.1) (h42 : g 42 = BitVec.ofNat 64 r.s.seg.own.1.2)
    (hua : a + 1 ≤ r.s.seg.used) :
    Eventually ρ.tr (TailGoal ρ k r a o3 v) st := by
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
  obtain ⟨ov0, ov1⟩ := ok_R0_O2
  obtain ⟨k0, k1, k2⟩ := keep_R0
  obtain ⟨-, -, -, -, rR0, rS2, -, -, -, -, -, -, -, -, -⟩ := rsp_read
  have hu : ∀ {S : SState} {d' : MachineData} {lim : List (Nat × Nat × Nat)}, Match EE S d' →
      writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 8) →
      WordAt d'.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (a + 1)) := fun hm hwl hlim ↦ by
    rw [Nat.max_eq_left hua]
    exact used_kept B rfl hA hS hm hwl hlim
  have page : ∀ st1 : MachineState, Match EE wR0.S2 st1.data →
      st1.pc = Host.addrOf (k + 5324) → r.s.own a = true → a / pageCells < r.c.n →
      Eventually ρ.tr (TailGoal ρ k r a o3 v) st1 := by
    intro st1 hm hpc hown hpg
    have hP := RowKit.RC.entry_page_u B hiS_ok (A := R0) rfl rR0 hA hm hpc (σx := [])
      (by decide) (by decide) ok_R0_S2 (hu hm k2 fun q hq ↦ by cases hq) hown hpg
    refine At2.walkE hR hp hP (hP.cut_page hR hI) wS2 ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    exact from_C2 hR hI B hp (RowKit.RC.page_cell B offS_ok rS2 hP hm2 hpc2 ok_S2_C2)
      (Kp_gOf (by decide) (by decide) (by decide) (by decide)
        (Kp_gOf (by decide) (by decide) (by decide) (by decide) hK))
  have over : ∀ {S : SState}, overLeafOk [(0, 0, 8), (1, 248, 256)] R0 O2 T S = true →
      writesWithin S [(0, 0, 8)] = true →
      ∀ st1 : MachineState, Match EE S st1.data → Stop.Ok EE k st1 (.call overLabel 5432) →
      r.s.own a = false → Eventually ρ.tr (TailGoal ρ k r a o3 v) st1 := by
    intro S hok hw0 st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    rw [O2_eq] at hcall hcov
    have hx : NativeRustcX64.Sym.low .W32 (T.eval EE) = BitVec.ofNat 32 a := T_low h30 hacl
    have h1 := RowKit.RC.entry_over_u hF hI B hO (A := R0) rfl rR0 hA hm hpc hcall hwl hcov hhb hrsp1
      hrdi hrsi hx (hu hm hw0 fun q hq ↦ by simp at hq; subst hq; exact ⟨rfl, le_rfl⟩) hown
    refine h1.bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · rw [← O2_eq] at h2
      exact from_O2 hR hF hI B hp hG h2 (Kp_gC (by decide) (by decide) (by decide) (by decide) rfl hK)
    · exact .done _ (.inr (.inr h2))
  -- The page past the table (the bounds panic) is dead: an own cell's page is one of the `n`.
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n := B.pre.hf.ownPaged
  -- the leaves: `over` (`S0`, `S1`), 9665, 5324 (`S2`); again; 5324, 9665
  refine At2.walkE hR hp hA (hA.cut0 hR hI rfl RowKit.ro2_mkCut) wR0 ⟨rfl, rfl, trivial, trivial, rfl, rfl, trivial, trivial, trivial, trivial,
    trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk EE _ at hc <;>
    simp only [CondsOk, AllOf, oA, oB, oC, oD, oE, oF, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact over ov0 k0 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact over ov1 k1 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 k0 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact over ov1 k1 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
