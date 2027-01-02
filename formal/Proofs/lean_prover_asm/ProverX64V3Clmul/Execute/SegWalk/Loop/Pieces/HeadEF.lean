module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadStage
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s loop head: the step limit and the hint list (x86-64)

The head's last two stages:

- `head_e` (`hwE`, 175): the step limit or the segment given up through `ExecError::new` to the
  error exit (the model's step fails the same way, `step_checks`); else the iteration's locals
  (`IterLocals`), then the dispatch without a list, or on to the list (208, `At208`);
- `head_f` (`hwF`, 208): the pc's list (`ListAt`), its count `min(streams - first, len)` (the list
  fits: `len`) to slot `792`, none to the dispatch, else its hints' pointers (`c.lp`) to slots
  `472` and `512` and on to the hint loop's body. The streams' bound (`.LBB520_1675`) is ruled out
  by the list fitting.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (walkHead maxSteps)
open ProverAsm.Model.Segments (segInterp Walk reached)
open ProverX64V3Clmul.Execute.WalkMem (PlanAt ListAt)
open ProverX64V3Clmul.Execute.LoopEnv (toNat_ofNat64)

@[expose] public section

/-- **At the list** (`.LBB520_...`, 208): the pass from the loop's state `s` (`Pass`), the
iteration's locals, the pc's list (`at[pc] ≠ 0`, in RAX), R10 the segment. -/
def At208 [Host] (k : Nat) (c : Ctx) (a : Start) (n : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 208) ∧ ∃ s : LS, LoopInv c a s st.data ∧ s.r.steps = n ∧
    reg st.data .r10 = c.sa ∧ Pass c a s ∧ s.r.pc < c.plan.prog.size ∧
    IterLocals c s.r.pc s.r.fp st.data.dmem ∧
    reg st.data .rax = BitVec.ofNat 64 (c.ph.atv s.r.pc) ∧ c.ph.atv s.r.pc ≠ 0

end

public section

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

omit [Host] in
/-- The alignment bound of `hwE`'s state: `R + 96` 16-aligned. -/
theorem al104_ok {R : BitVec 64} (h : R.toNat % 16 = 0) :
    ((R - 8#64 + BitVec.ofInt 64 104) &&& BitVec.ofNat 64 15).toNat < 1 := by
  have e : R - 8#64 + BitVec.ofInt 64 104 = R + 96#64 := by
    rw [show BitVec.ofInt 64 104 = 8#64 + 96#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_and, BitVec.toNat_add, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 64), Nat.add_mod,
    show R.toNat % 2 ^ 4 = 0 from h]
  decide

omit [Host] in
/-- No hint list at the pc: none to run. -/
theorem hints_none {s : LS} (hl : c.plan.lists s.r.pc = none) :
    (c.plan.hintsAt s.r.pc).foldlM hintStepS s.r s.mem = .ok (s.r, s.mem) := by
  unfold ProverAsm.Model.Execute.Plan.hintsAt
  rw [hl]
  rfl

/-! ## Stage E: the step limit (`hwE`) -/

/-- **The step limit** (`hwE`, 175): the step limit or the segment given up to the error exit, else
the iteration's locals, then the dispatch without a list or on to the list (208). -/
theorem head_e (hR : E.Ok) (hF : E.Full) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} (hE : HeadFails c a n → ExecErrorNewE E c.rt c.hS)
    {st : MachineState}
    (h : HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st) :
    Eventually E.tr (fun st ↦ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
      (∃ s0 : LS, s0.r.steps = n ∧ c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st) ∨ At208 k c a n st) st := by
  obtain ⟨hpc, s, hI, hn, hr10, hhead, hpcLt, w12, w184, hrax, hnr⟩ := h
  have hon := hI.on
  have hL := hI.loopIn hCI
  have hM := hI.model
  have hfits := hon.held.plan.fits
  have hpc32 := hM.pcLt
  have hfp32 := hM.fpLt
  set pc := s.r.pc with hpcd
  set env := c.env st.data [] [] (Host.addrOf (k + 10477)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf0
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) := LoopEnv.env_fixed c.loopRegs_frame
  have hb0 : env.base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hb4 : env.base 4 = c.sa := c.env_base (j := 4) rfl
  have hatLt : c.ph.atv pc < 2 ^ 32 := by
    have := LoopEnv.lt_of_wordAt (hon.held.plan.atEntry pc hpcLt).1; simpa using this
  have hm : Match env hSE st.data := by
    refine hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    · rw [List.mem_singleton.1 hq]
      show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 104) (BitVec.ofNat 64 15)).toNat < 1
      rw [hb0]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact al104_ok hon.align
    · rw [List.mem_singleton.1 hq]
      show st.data.regs.get64 .r10 = env.base 4 + BitVec.ofInt 64 0
      rw [hb4]
      simpa using hr10
  -- The conditions.
  have hrax' : (Sym.reg .rax).eval env = BitVec.ofNat 64 (c.ph.atv pc) := hrax
  have cEA : hcEA.eval env = decide (c.ph.atv pc = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.reg .rax).eval env)
      ((Sym.reg .rax).eval env)) (BitVec.ofNat 64 0) = _
    rw [LoopEnv.eq32_apply, LoopEnv.and32_self_toNat, Nat.mod_mod, hrax',
      toNat_ofNat64 (by omega), Nat.mod_eq_of_lt hatLt]
    rfl
  have cEM : hcEM.eval env = false := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 ((Sym.reg .rcx).eval env) (BitVec.ofNat 64 1))
      (BinOp.apply .merge .W8 ((Sym.reg .rcx).eval env) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = _
    rw [LoopEnv.eq8_apply, LoopEnv.and8_self_toNat, Nat.mod_mod, LoopEnv.merge8_toNat]
    rfl
  have hstLt : s.r.steps < 2 ^ 64 := by
    have := LoopEnv.lt_of_wordAt hon.held.steps; simpa using this
  have cEL : hcEL.eval env = decide (134217727 < s.r.steps) := by
    show (!CmpOp.apply .ult .W64 (env.load 0 1392 8) (BitVec.ofNat 64 134217727) &&
      !CmpOp.apply .eq .W64 (env.load 0 1392 8) (BitVec.ofNat 64 134217727)) = _
    rw [LoopEnv.gt64_apply, show env.load 0 1392 8 = _ from c.load_slot hon.held.steps,
      toNat_ofNat64 hstLt, toNat_ofNat64 (by decide)]
  have hAb : env.load 4 264 1 = BitVec.ofNat 64 (if s.mem.seg.abandoned then 1 else 0) :=
    LoopEnv.load_of_wordAt (o := 264) hb4 (Scalars.of_full hon.on.held.full).abandoned
  have cEB : hcEB.eval env = s.mem.seg.abandoned := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (UnOp.apply (.zext .W8) .W32 (env.load 4 264 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 4 264 1))) (BitVec.ofNat 64 0)) = _
    rw [LoopEnv.eq8_apply, LoopEnv.and8_self_toNat, Nat.mod_mod, hAb]
    rcases Bool.eq_false_or_eq_true s.mem.seg.abandoned with hb | hb <;> rw [hb] <;> rfl
  -- The errors: the model's step fails (`step_checks`), `ExecError::new` with the tag `8`.
  have hfail : (maxSteps ≤ s.r.steps ∨ s.mem.seg.abandoned = true) →
      ∃ e, Walk (segInterp c.plan) c.stop a.x0 (.error e) := fun hc ↦ by
    obtain ⟨e, he⟩ := step_checks (c := c) (a := a) (s := s) hc
    exact ⟨e, hM.rel.2 _ (Walk.fail (s := xOf a s) hhead hnr he)⟩
  have herr : ∀ {S S' : SState} {st' : MachineState}, ErrCallS S 8 [(0, 0, 8), (0, 536, 540)] →
      (maxSteps ≤ s.r.steps ∨ s.mem.seg.abandoned = true) → Match env S st'.data →
      Stop.Ok env k st' (.call execErrorNewLabel 10477) →
      run code headJt [10251] 10477 hSA = some [⟨[], S', .at 10251⟩] → CopyS S' →
      Eventually E.tr (fun st ↦ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
        (∃ s0 : LS, s0.r.steps = n ∧ c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st) ∨ At208 k c a n st) st' :=
    fun hS hc hm' hpc' hret hS' ↦
      have hf : HeadFails c a n := ⟨s, hM.rel, hn, .inr hc⟩
      (head_err hR hF hpl (hE hf) hL hon hI.acc.toAcc hM.own (hfail hc) hm' hpc' hS (by decide) (by decide) hret
        hS').monoR fun _ h ↦ h.elim (fun h ↦ .inl ⟨hf, h⟩) fun h ↦ .inr (.inl ⟨hf, h⟩)
  -- On: the iteration's locals.
  have hgo : ∀ {st' : MachineState}, Match env hwE.S0 st'.data →
      LoopInv c a s st'.data ∧ IterLocals c pc s.r.fp st'.data.dmem ∧
        reg st'.data .r10 = c.sa ∧ reg st'.data .rax = BitVec.ofNat 64 (c.ph.atv pc) := by
    intro st' hm'
    obtain ⟨hmem, hraxS, hr10S, hrsp, hr15, hww, hff⟩ := hwE_S0
    obtain ⟨hI', hs⟩ := hI.leaf hwf hm' hrsp hr15 hww hff
    have hnwF : NoWrap (c.R - 8#64) frameRegBytes :=
      (hon.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
    have hfw : ∀ {o : Nat} {v : Sym}, (∀ j < 8, findWrite 0 (o + 8 + j) hwE.S0.mem = some (v, j)) →
        o + 16 ≤ frameRegBytes → WordAt st'.data.dmem (c.slot o) 8 (v.eval env).toNat :=
      fun h ho ↦ slot_written hr0 hm' h ho
    have w104 := hfw (o := 104) (v := .lit 0) (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl)
      (by decide)
    have w96 := hfw (o := 96) (v := .lit 27) (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl)
      (by decide)
    have w64 := hfw (o := 64) (v := .load 0 132 4)
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
    have w128 := hfw (o := 128) (v := .load 0 96 8)
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
    have hPcL : (Sym.load 0 20 4).eval env = BitVec.ofNat 64 pc := c.load_slot w12
    have w136 := slot_written4 (c := c) hr0 hm' (o := 136) (v := .load 0 20 4)
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
      (by rw [hPcL, toNat_ofNat64 (by omega)]; exact hpc32)
    have hFpL : (Sym.load 0 132 4).eval env = BitVec.ofNat 64 s.r.fp := c.load_slot hon.held.fp
    have hPgL : (Sym.load 0 96 8).eval env = BitVec.ofNat 64 c.ph.program.toNat :=
      c.load_slot (hon.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords]))
    rw [hPcL, toNat_ofNat64 (by omega)] at w136
    rw [hFpL, toNat_ofNat64 (by omega)] at w64
    rw [hPgL, toNat_ofNat64 c.ph.program.isLt] at w128
    have hkeep : ∀ {o n v : Nat}, hELim.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) ||
        decide (o + 8 + n ≤ q.2.1))) = true → o + 8 + n ≤ frameRegBytes →
        WordAt st.data.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
      fun hl ho hw ↦ slot_kept hr0 hs hl ho hnwF hw
    refine ⟨hI', ⟨hkeep (by decide) (by decide) w12, hkeep (by decide) (by decide) w184, w136, w64,
      w128, w96, w104⟩, ?_, ?_⟩
    · rw [show reg st'.data .r10 = _ from hm'.regs _ _ hr10S]
      show env.base 4 + BitVec.ofInt 64 0 = _
      rw [hb4]; simp
    · rw [show reg st'.data .rax = _ from hm'.regs _ _ hraxS]; exact hrax'
  have hpass : s.r.steps < maxSteps → s.mem.seg.abandoned = false → Pass c a s := fun hl hab ↦
    ⟨hM.rel, hM.own, hM.mem, hhead, hnr, hl, hab, hM.rows, hM.drained, hM.pcLt, hM.fpLt, hM.counts,
      hM.room, hM.ownPaged⟩
  have hlim : ∀ {b : Bool}, hcEL.eval env = b → (b = true → maxSteps ≤ s.r.steps) ∧
      (b = false → s.r.steps < maxSteps) := fun {b} hb ↦ by
    rw [cEL] at hb
    subst hb
    rw [maxSteps_eq]
    constructor <;> intro h
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_false h; omega
  refine (hL.fixed hR).walk hR hpl hwE_leaves hwf ⟨trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨_, h2, _, _⟩, _⟩ ↦ ?_, fun st' ⟨_, ⟨_, h2, _, _⟩, _⟩ ↦ ?_,
      fun st' ⟨hm', ⟨_, h2, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, h2, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', ⟨h1, h2, h3, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, h2, h3, _⟩, hpc'⟩ ↦ ?_,
      trivial⟩
  · dsimp only at h2; rw [cEM] at h2; cases h2
  · dsimp only at h2; rw [cEM] at h2; cases h2
  · -- The step limit.
    exact herr hwE_S1 (.inl ((hlim h2).1 rfl)) hm' hpc' hwE2_leaves hwE2_S0
  · -- The segment given up.
    dsimp only at h1; rw [cEB] at h1
    exact herr hwE_S2 (.inr h1) hm' hpc' hwE2_leaves hwE2_S0
  · -- No list: the dispatch.
    dsimp only at h1 h2; rw [cEA] at h1; rw [cEB] at h2
    obtain ⟨hI', hiter, hr10', -⟩ := hgo hm'
    have hl : c.plan.lists pc = none :=
      (atv_eq_zero hon.held.plan hpcLt).1 (of_decide_eq_true h1)
    exact .done _ (.inr (.inr (.inl ⟨s, hn, by simp only [ProverAsm.Model.Execute.Plan.hintsAt]; rw [hl], hpc', s, hpass ((hlim h3).2 rfl) h2,
      hints_none hl, rfl, ⟨rfl, rfl, rfl⟩, hI'.on, hI'.acc, hiter, hr10'⟩)))
  · -- The list: on to 208.
    dsimp only at h1 h2; rw [cEA] at h1; rw [cEB] at h2
    obtain ⟨hI', hiter, hr10', hrax2⟩ := hgo hm'
    exact .done _ (.inr (.inr (.inr ⟨hpc', s, hI', hn, hr10', hpass ((hlim h3).2 rfl) h2, hpcLt,
      hiter, hrax2, of_decide_eq_false h1⟩)))

/-! ## Stage F: the hint list (`hwF`) -/

/-- **The hint list** (`hwF`, 208): its count `min(streams - first, len)` (`len`: the list fits) to
slot `792`; none to the dispatch, else its hints' pointers to slots `472` and `512`, RSI `0`, to
the hint loop's body. -/
theorem head_f (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} {st : MachineState} (h : At208 k c a n st) :
    Eventually E.tr (fun st ↦ False ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ (c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st))) st := by
  obtain ⟨hpc, s, hI, hn, hr10, pass, hpcLt, hiter, hrax, hat0⟩ := h
  have hon := hI.on
  have hL := hI.loopIn hCI
  have H := hon.held
  have hP := H.plan
  set pc := s.r.pc with hpcd
  obtain ⟨l, hl⟩ : ∃ l, c.plan.lists pc = some l :=
    Option.ne_none_iff_exists'.mp fun hn ↦ hat0 ((atv_eq_zero hP hpcLt).2 hn)
  obtain ⟨hj0, hjn, e1, e2, hLA⟩ := H.listAt hpcLt hl
  have hatLt : c.ph.atv pc < 2 ^ 32 := by
    have := LoopEnv.lt_of_wordAt (hP.atEntry pc hpcLt).1; simpa using this
  set j := c.ph.atv pc with hjd
  set first := c.ph.lfirst (j - 1) with hfd
  set LA := c.ph.lists + BitVec.ofNat 64 (32 * (j - 1)) with hLAd
  have hq : PlanRange c (LA, 28) := .inr (.inr (.inr (.inl ⟨j - 1, by omega, rfl⟩)))
  set env := c.env st.data [(LA, 28)] [5] (Host.addrOf (k + 10686)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wfP hq (by simp)
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) := LoopEnv.env_fixed c.loopRegs_frame
  have hb5 : env.base 5 = LA :=
    c.env_base_ex (m := st.data) (ro := [5]) (ret := (Host.addrOf (k + 10686)).toBitVec) (n := 5)
      (j := 0) (r := (LA, 28)) rfl
  have add0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- The words the walk loads.
  have hNsW : WordAt st.data.dmem (c.slot 1464) 8 c.ph.nStreams :=
    hon.slot (w := (1464, 8, c.ph.nStreams)) (by simp [slotWords])
  have hns64 : c.ph.nStreams < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt hNsW; simpa using this
  have hNs : env.load 0 1472 8 = BitVec.ofNat 64 c.ph.nStreams := c.load_slot hNsW
  have hLists : env.load 0 1480 8 = c.ph.lists := by
    rw [show env.load 0 1480 8 = _ from
      c.load_slot (hon.slot (w := (1472, 8, c.ph.lists.toNat)) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hStr : env.load 0 1856 8 = c.ph.streams := by
    rw [show env.load 0 1856 8 = _ from
      c.load_slot (hon.slot (w := (1848, 8, c.ph.streams.toNat)) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hfits := hLA.fits
  have hFirst : env.load 5 16 8 = BitVec.ofNat 64 first := LoopEnv.load_of_wordAt hb5 hLA.firstW
  have hLen : env.load 5 8 8 = BitVec.ofNat 64 l.hints.length := LoopEnv.load_of_wordAt hb5 hLA.len
  have hHp : env.load 5 0 8 = (c.lp pc).1 := by
    rw [LoopEnv.load_of_wordAt hb5 (by rw [add0]; exact hLA.ptr), BitVec.ofNat_toNat,
      BitVec.setWidth_eq, e1]
  have hrax' : (Sym.reg .rax).eval env = BitVec.ofNat 64 j := hrax
  have hLsIv : hLsI.eval env = BitVec.ofNat 64 (32 * (j - 1)) := by
    show BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (UnOp.apply .trunc .W32 ((Sym.reg .rax).eval env))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 5) = _
    rw [hrax', LoopEnv.trunc32_eval, toNat_ofNat64 (by omega), Nat.mod_eq_of_lt hatLt,
      LoopEnv.pred_eval (by omega) (by omega), LoopEnv.shl5_eval]
  have hm : Match env hSF st.data := by
    refine hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (env.load 0 1480 8) (hLsI.eval env) = env.base 5 + BitVec.ofInt 64 0
      rw [hLists, hLsIv, hb5]
      simp only [BinOp.apply, low_W64, ext_W64]
      simp [hLAd]
    · show BinOp.apply .add .W64 (hLsI.eval env) (env.load 0 1480 8) = env.base 5 + BitVec.ofInt 64 0
      rw [hLists, hLsIv, hb5]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      simp [hLAd]
  -- The conditions.
  have hlen64 : l.hints.length < 2 ^ 64 := by omega
  have cFF : hcFF.eval env = decide (c.ph.nStreams < first) := by
    show CmpOp.apply .ult .W64 (env.load 0 1472 8) (env.load 5 16 8) = _
    rw [LoopEnv.ult64_apply, hNs, hFirst, toNat_ofNat64 hns64, toNat_ofNat64 (by omega)]
  have hCnt : hFCnt.eval env = BitVec.ofNat 64 l.hints.length := by
    show (if CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (env.load 0 1472 8) (env.load 5 16 8))
        (env.load 5 8 8) = true then BinOp.apply .sub .W64 (env.load 0 1472 8) (env.load 5 16 8)
      else env.load 5 8 8) = _
    rw [hNs, hFirst, hLen, LoopEnv.sub_eval (by omega) hns64, LoopEnv.ult64_apply,
      toNat_ofNat64 (by omega), toNat_ofNat64 hlen64,
      decide_eq_false (show ¬ c.ph.nStreams - first < l.hints.length by omega)]
    rfl
  have cFZ : hcFZ.eval env = decide (l.hints.length = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (hFCnt.eval env) (hFCnt.eval env))
      (BitVec.ofNat 64 0) = _
    rw [LoopEnv.and64_self, LoopEnv.eq64_apply, hCnt, toNat_ofNat64 hlen64]
    rfl
  have hSp : hFSp.eval env = (c.lp pc).2 := by
    show BinOp.apply .add .W64 (env.load 0 1856 8)
      (BinOp.apply .mul .W64 (env.load 5 16 8) (BitVec.ofNat 64 4)) = _
    rw [hStr, hFirst]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [LoopEnv.mul4, e2]
  -- A leaf: the loop's invariant, the iteration's locals kept.
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes :=
    (hon.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hff := hwF_S2.2.2.2.2.2
  have hleaf : ∀ {S : SState} {st' : MachineState}, Match env S st'.data →
      S.reg .rsp = some (.ptr 0 8) → S.reg .r15 = some (.reg .r15) →
      S.reg .r10 = some (.reg .r10) → writesWithin S hFLim = true →
      LoopInv c a s st'.data ∧ IterLocals c pc s.r.fp st'.data.dmem ∧ reg st'.data .r10 = c.sa ∧
        SameOutside st.data.dmem st'.data.dmem (limW env hFLim) := by
    intro S st' hm' hrsp hr15 hr10S hww
    obtain ⟨hI', hs⟩ := hI.leaf hwf hm' hrsp hr15 hww hff
    have hkeep : ∀ {o n v : Nat}, hFLim.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) ||
        decide (o + 8 + n ≤ q.2.1))) = true → o + 8 + n ≤ frameRegBytes →
        WordAt st.data.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
      fun hl ho hw ↦ slot_kept hr0 hs hl ho hnwF hw
    obtain ⟨i12, i184, i136, i64, i128, i96, i104⟩ := hiter
    refine ⟨hI', ⟨hkeep (by decide) (by decide) i12, hkeep (by decide) (by decide) i184,
      hkeep (by decide) (by decide) i136, hkeep (by decide) (by decide) i64,
      hkeep (by decide) (by decide) i128, hkeep (by decide) (by decide) i96,
      hkeep (by decide) (by decide) i104⟩, ?_, hs⟩
    rw [show reg st'.data .r10 = _ from hm'.regs _ _ hr10S]
    exact hr10
  have hnlW : WordAt st.data.dmem (c.slot 1096) 8 c.ph.nLists := hon.slot (w := (1096, 8, c.ph.nLists)) (by simp [slotWords])
  have hnl64 : c.ph.nLists < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt hnlW; simpa using this
  have cJ : hcFJ.eval env = !decide (j - 1 < c.ph.nLists) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (UnOp.apply .trunc .W32 ((Sym.reg .rax).eval env)) (BitVec.ofNat 64 1)) (env.load 0 1104 8)) = _
    rw [LoopEnv.ult64_apply, hrax', LoopEnv.trunc32_eval, toNat_ofNat64 (by omega), Nat.mod_eq_of_lt hatLt, LoopEnv.pred_eval (by omega) (by omega),
      show env.load 0 1104 8 = _ from c.load_slot hnlW, toNat_ofNat64 (by omega), toNat_ofNat64 hnl64]
  refine (hL.fixed hR).walk1 hR (hL.plan hon.held hq) hpl hwF_leaves hwf ⟨rfl, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨h1, _⟩, _⟩ ↦ by dsimp only at h1; rw [cJ] at h1; exact absurd (show j - 1 < c.ph.nLists by omega) (by simpa using h1),
      fun st' ⟨_, ⟨h1, _, _⟩, _⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, _, _, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', ⟨h1, _, _, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · -- The streams' bound: the list fits.
    exfalso
    dsimp only at h1; rw [cFF] at h1
    have := of_decide_eq_true h1
    omega
  · -- No hints: the dispatch.
    dsimp only at h1; rw [cFZ] at h1
    have h0 : l.hints = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true h1)
    obtain ⟨-, hr10S, hrsp, hr15, hww, -⟩ := hwF_S2
    obtain ⟨hI', hiter', hr10', -⟩ := hleaf hm' hrsp hr15 hr10S hww
    have hfold : (c.plan.hintsAt pc).foldlM hintStepS s.r s.mem = .ok (s.r, s.mem) := by
      unfold ProverAsm.Model.Execute.Plan.hintsAt
      simp only [hl, h0, List.foldlM_nil]
      rfl
    have hnil : c.plan.hintsAt pc = [] := by
      unfold ProverAsm.Model.Execute.Plan.hintsAt
      simp only [hl, h0]
    exact .done _ (.inr ⟨s, hn, .inr ⟨hnil, hpc', s, pass, hfold, rfl, ⟨rfl, rfl, rfl⟩, hI'.on, hI'.acc,
      hiter', hr10'⟩⟩)
  · -- The hints: the hint loop's body.
    dsimp only at h1; rw [cFZ] at h1
    have hpos : 0 < l.hints.length := Nat.pos_of_ne_zero (of_decide_eq_false h1)
    obtain ⟨hmem, hrsiS, hr10S, hrsp, hr15, hww⟩ := hwF_S3
    obtain ⟨hI', hiter', hr10', -⟩ := hleaf hm' hrsp hr15 hr10S hww
    have hfw : ∀ {o : Nat} {v : Sym}, (∀ j < 8, findWrite 0 (o + 8 + j) hwF.S3.mem = some (v, j)) →
        o + 16 ≤ frameRegBytes → WordAt st'.data.dmem (c.slot o) 8 (v.eval env).toNat :=
      fun h ho ↦ slot_written hr0 hm' h ho
    have w792 := hfw (o := 792) (v := hFCnt) (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl)
      (by decide)
    have w472 := hfw (o := 472) (v := .load 5 0 8)
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
    have w512 := hfw (o := 512) (v := hFSp) (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl)
      (by decide)
    rw [hCnt, toNat_ofNat64 hlen64] at w792
    rw [show (Sym.load 5 0 8).eval env = (c.lp pc).1 from hHp] at w472
    rw [hSp] at w512
    refine .done _ (.inr ⟨s, hn, .inl ⟨hpc', s, l, hpos, pass, hl, hintsUpTo_zero _ _ _, rfl,
      ⟨rfl, rfl, rfl⟩, hI'.on, hI'.acc, hiter', w792, w472, w512, ?_, hr10'⟩⟩)
    rw [show reg st'.data .rsi = _ from hm'.regs _ _ hrsiS]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
