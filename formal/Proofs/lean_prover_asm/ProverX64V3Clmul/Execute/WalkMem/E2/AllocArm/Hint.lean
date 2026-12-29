module

public import ProverX64V3Clmul.Execute.WalkMem.E2.AllocArm.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.DlogStep
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model
public import ProverX64V3Clmul.Execute.HeapBaseMiss
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `AllocArm` handler (x86-64): `HintOk`

`hintOk_allocArm`: `RHint::AllocArm { ptr, sel, sizes }` (tag `4`) enters at `.LBB484_28` (270), the
shared dispatch (`disp_step`) to `.LBB484_93` (597), then (`AllocArm.Walks`):

- `E2.cell_step`: the cell `fp + sel`; past `MAX_CELLS`, `OutOfMemory` (`oom_step`);
- `Mem::get` (`get_wordK`, R15 `ptr` kept);
- `log_step`: `in_k` (`NotInK`), then `g_log_below(x, MAX_CELLS)`: the index's probe (`probeP`) or
  `GPow::log_miss` (`PutSt.logMiss`); none is `NotAGPower`, else `AtSz` at 1556;
- `size_step`: `sizes[k]`, past the sizes `NotAGPower`, else the allocation (`alloc_step`).

The model: `runHint_allocArm_*`, one per outcome.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.AllocArm

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverX64V3Clmul.Execute.WalkMem.E2.Alloc (AtDisp AllocAt disp_step alloc_step)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet notKC_eval)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf boundC_false homeR_eval shR_eval
  small2C_eval none2C_eval gLogBelow_found gLogBelow_miss gLogOr_some gLogOr_none)
open ProverX64V3Clmul.Hints.FindProof (kOf kOf_eq)
open ProverX64V3Clmul.Execute.HeapBase (logMiss_lt)
open ProverAsm.Model.Execute (RHint Mem Run Fault GPowTable maxCells runHint allocate inK)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

/-! ## The model -/

section
variable {T : Type} [GPowTable T] (m : Mem T) (r : Run) {ptr sel : Nat} {sizes : List Nat}
  (sid : Nat) {x : K}

/-- **`AllocArm`, the selector's cell past `MAX_CELLS`**: `OutOfMemory`. -/
public theorem runHint_allocArm_oom (h : ¬ r.fp + sel < maxCells) :
    runHint m r (.allocArm ptr sel sizes) sid = .error .outOfMemory := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.errB]

/-- **`AllocArm`, the selector's word not in `K`**: `in_k`'s fault. -/
public theorem runHint_allocArm_inK (h : r.fp + sel < maxCells) {f : Fault}
    (hk : inK (m.word (r.fp + sel)) = .error f) :
    runHint m r (.allocArm ptr sel sizes) sid = .error f := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, E2.errB]

/-- **`AllocArm`, no logarithm below `MAX_CELLS`**: `NotAGPower`. -/
public theorem runHint_allocArm_log (h : r.fp + sel < maxCells)
    (hk : inK (m.word (r.fp + sel)) = .ok x)
    (hl : m.gLogOr x maxCells (.notAGPower x) = .error (.notAGPower x)) :
    runHint m r (.allocArm ptr sel sizes) sid = .error (.notAGPower x) := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hl, E2.errB]

/-- **`AllocArm`, the logarithm `e` past the sizes**: `NotAGPower`. -/
public theorem runHint_allocArm_none (h : r.fp + sel < maxCells)
    (hk : inK (m.word (r.fp + sel)) = .ok x) {e : Nat} {m' : Mem T}
    (hl : m.gLogOr x maxCells (.notAGPower x) = .ok (e, m')) (hs : sizes[e]? = none) :
    runHint m r (.allocArm ptr sel sizes) sid = .error (.notAGPower x) := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hl, hs]
  rfl

/-- **`AllocArm`, the size `n` the logarithm `e` selects**: the allocation of `n` cells. -/
public theorem runHint_allocArm_ok (h : r.fp + sel < maxCells)
    (hk : inK (m.word (r.fp + sel)) = .ok x) {e n : Nat} {m' : Mem T}
    (hl : m.gLogOr x maxCells (.notAGPower x) = .ok (e, m')) (hs : sizes[e]? = some n) :
    runHint m r (.allocArm ptr sel sizes) sid = allocate m' r ptr n := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hl, hs]

end

/-! ## The handler -/

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {ptr sel : Nat} {sizes : List Nat}

/-! ### The cell -/

/-- **The cell past `MAX_CELLS`** (602): `OutOfMemory` at the result and the error exit. -/
theorem oom_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocArm ptr sel sizes) sid m) {st0 : MachineState}
    (hA : AtCellAt k 614 602 m (s.r.fp + sel) st0) (hpc : st0.pc = Host.addrOf (k + 602))
    (hge : maxCells ≤ s.r.fp + sel) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocArm ptr sel sizes) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.allocArm ptr sel sizes) sid = .error .outOfMemory := by
    exact runHint_allocArm_oom _ _ _ (by omega)
  refine (oom_exit hpl hE babyBlocksPos aO o_leaf or_eq or_leaf hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 80 8 = _
      rw [E3.slot_load (o := 72) (by rw [hd0]; exact H.iter.2.2.2.2.2.1)]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

/-! ### The logarithm -/

/-- **At the size's lookup** (1556), from the entry `m` at `s`: `PutSt` at `s'` (the `Mem` past
`g_log_below(x, MAX_CELLS)`, its logarithm `e` in EDX), R14 the hint, R15 `ptr`, RBP the `Mem`. -/
def AtSz (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x : K) (ptr : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1556) ∧ ∃ (s' : LS) (e : Nat),
    PutSt c true s L m [] st.data s' st.data ∧
    s.mem.gLogOr x maxCells (.notAGPower x) = .ok (e, s'.mem) ∧ e < maxCells ∧
    (reg st.data .rdx).setWidth 32 = BitVec.ofNat 32 e ∧ reg st.data .r14 = reg m .r14 ∧
    reg st.data .r15 = BitVec.ofNat 64 ptr ∧ reg st.data .rbp = c.ma

/-- **`in_k` and `g_log_below`**: from `GotWord` at 1508 of the selector's word `v` (R15 `ptr`),
`HintPost` with `NotInK` or `NotAGPower`; or `v` in `K` (`x`) and `AtSz`. -/
theorem log_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocArm ptr sel sizes) sid m)
    (hlt : s.r.fp + sel < maxCells) {st : MachineState}
    (hG : GotWord c k 1508 m (s.mem.word (s.r.fp + sel)) st)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 ptr) :
    Eventually (step1 Host.exe) (fun st' ↦
      HintPost c k s L (.allocArm ptr sel sizes) sid m st' ∨
        ∃ x, inK (s.mem.word (s.r.fp + sel)) = .ok x ∧ AtSz c k s L m x ptr st') st := by
  set v := s.mem.word (s.r.fp + sel) with hv
  obtain ⟨hpc, hd, hrsp0, hdf0, hrbp0, hr140, hwE, hok⟩ := hG
  have hon : On c s L st.data := H.on.congr hd hrsp0 hdf0
  have P0 : PutSt c true s L m [] st.data s st.data :=
    PutSt.start H.on hon (Step.of_fixed H.on (fun p hp ↦ by rw [hd]; exact hp)
      (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)) (fun p _ ↦ by rw [hd])
  have hco := hon.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  set a := reg st.data .rax with ha
  set env := c.env st.data [(a, 24)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; rw [hd]; exact hok)
    (fun j hj ↦ by simp at hj; subst hj; simp)
  have hm : Match env sWordA st.data := by
    refine hon.handler_match (regs := [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)])
      (ws := []) (al := []) (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact hrbp0.trans (H.rbp.trans ((eval_ptr (c.env_base_fixed st.data _ [5] _ (j := 2) rfl)
        0).trans (BitVec.add_zero _)).symm)
  have hl : ∀ {o w : Nat}, WordAt m.dmem (a + BitVec.ofNat 64 o) 8 w →
      env.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦
    load_of_wordAt (Env.base_eq hb5) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat :=
    hl (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hwE.1)
  have h8 : env.load 5 8 8 = BitVec.ofNat 64 v.c1.lane.toNat := hl hwE.2.1
  have h16 : env.load 5 16 8 = BitVec.ofNat 64 v.c2.lane.toNat := hl hwE.2.2
  have hkc := notKC_eval h8 h16
  have hn : env.load 2 88 8 = BitVec.ofNat 64 co.n := hon.l88
  obtain ⟨hw, h0mem, h0rsp, ⟨q2mem, q2rsp, q2keep⟩, h2bp, h2bx, h2ax, h2cx, h2dx, h2si, h2r12⟩ :=
    w_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨_, hc1, _⟩ ↦ ?_,
      fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- `NotInK`.
    have h' : (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not.eval
      env = true := hc1.1
    rw [hkc] at h'
    have hnk : ¬ (v.c1 = 0 ∧ v.c2 = 0) := fun hh ↦ by
      rw [decide_eq_true hh] at h'; exact absurd h' (by decide)
    obtain ⟨P1, -⟩ := P0.quietD hwf hm1 h0mem h0rsp
    have hi : inK v = .error (.notInK v) := by simp only [inK, hnk, ↓reduceIte]; rfl
    exact (P1.fault hpl hE (.inr rfl) aN n_leaf aNr nr_leaf (by decide) (by decide) hpc1
      (f := .notInK v) (runHint_allocArm_inK _ _ _ hlt hi)).mono
      fun _ h ↦ .inl h
  · -- The home slot's bounds panic: excluded.
    exact absurd (show (E4.Deref.boundC (.load 5 0 8)).eval env = true from hc1.1)
      (by rw [boundC_false hco hn hon.l112]; decide)
  -- In `K`: the probe from the tag byte (1528).
  have h' : (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not.eval
    env = false := hc1.2.1
  rw [hkc] at h'
  have hk : v.c1 = 0 ∧ v.c2 = 0 := by
    by_contra hh; rw [decide_eq_false hh] at h'; exact absurd h' (by decide)
  have hinK : inK v = .ok v.c0 := by simp only [inK, hk, and_self, ↓reduceIte]; rfl
  set y := v.c0.lane.toBitVec with hyd
  have hky : kOf y = v.c0 := (kOf_eq rfl).symm
  have hyE : (Sym.load 5 0 8).eval env = y := h0.trans (E4.Deref.Modes.lane_ofNat _)
  obtain ⟨P2, hd2⟩ := P0.quietD hwf hm1 q2mem q2rsp
  have hmask : E4.Deref.Modes.maskS.eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [E4.Deref.Modes.maskS_eval (e := co.e) (hn.trans (by rw [hco.pow])), hco.pow]
  have h1bp : reg st1.data .rbp = c.ma :=
    (hm1.regs .rbp _ h2bp).trans ((eval_ptr (c.env_base_fixed st.data _ [5] _ (j := 2) rfl)
      0).trans (BitVec.add_zero _))
  have h1r14 : reg st1.data .r14 = reg m .r14 :=
    (hm1.regs .r14 _ (q2keep .r14 (by simp))).trans hr140
  have h1r15 : reg st1.data .r15 = BitVec.ofNat 64 ptr :=
    (hm1.regs .r15 _ (q2keep .r15 (by simp))).trans h15
  have hnap : ∀ {st' : MachineState} {m1 : MachineData} {s' : LS},
      PutSt c true s L m [] m1 s' st'.data → st'.pc = Host.addrOf (k + 7240) →
      s.mem.gLogOr v.c0 maxCells (.notAGPower v.c0) = .error (.notAGPower v.c0) →
      Eventually (step1 Host.exe) (fun st'' ↦
        HintPost c k s L (.allocArm ptr sel sizes) sid m st'' ∨
          ∃ x, inK v = .ok x ∧ AtSz c k s L m x ptr st'') st' := fun P hpc hres ↦
    (P.fault hpl hE (.inl rfl) aX x_leaf aXr xr_leaf (by decide) (by decide) hpc
      (runHint_allocArm_log _ _ _ hlt hinK hres)).mono fun _ h ↦ .inl h
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := t_leaves
  obtain ⟨hwL, hL0, hL1, hL3, hL3r⟩ := l_leaves
  refine probeP hpl (tR := .rsi) (kR := .rbx) (exR := .rdx) (ks := ks) hwT hwL hT0 ⟨hT2, hT2cx⟩
    hL0 hL1 hL1 ⟨hL3, hL3r⟩ (fun _ _ h he ↦ small2C_eval h he) (by simp [ks]) P2 hpc1
    ((hm1.regs .rax _ h2ax).trans hmask) ((hm1.regs .rcx _ h2cx).trans hn)
    ((hm1.regs .rdx _ h2dx).trans ((shR_eval hco hn _).trans (by rw [hyE])))
    ((hm1.regs .rsi _ h2si).trans hon.l104)
    ((hm1.regs .r12 _ h2r12).trans ((homeR_eval hco hn _).trans (by rw [hyE])))
    ((hm1.regs .rbx _ h2bx).trans hyE)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      exact h1bp.trans ((eval_ptr (c.env_base_fixed st1.data _ [5] _ (j := 2) rfl) 0).trans
        (BitVec.add_zero _)).symm) ?_ ?_
  · -- A miss (1547): `GPow::log_miss(g, x, MAX_CELLS)`.
    intro st3 hpc3 P3 hd3 hk3 hfind
    have hlog := gLogBelow_miss (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    obtain ⟨hwM, mrdi, mrsi, mrdx⟩ := m_walk
    refine P3.logMiss hpl hlm (kr := [.rbx, .r14, .r15]) (by decide)
      (fun _ hx ↦ absurd hx List.not_mem_nil) hwM hpc3 mrdi mrsi (b := maxCells) mrdx (by decide)
      (y := y)
      ((hk3 .rbx (by simp [ks])).trans ((hm1.regs .rbx _ h2bx).trans hyE))
      (fun st h ↦ .done _ (.inl (.inr h))) fun st4 hpc4 s' P4 hmem4 hret hk4 ↦ ?_
    rw [hky] at hmem4 hret
    set env4 := c.env st4.data [] [] 0 with henv4
    have hwf4 : env4.WFRo := P4.on.env_wf (by simp) (by simp) (by simp)
    have hm4 : Match env4 sNone st4.data :=
      P4.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hnone := none2C_eval (env := env4) hret.1
    obtain ⟨hwR, ⟨r0mem, r0rsp, r0keep⟩, r0bp⟩ := r_leaves
    refine walk_then hpl hwR hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
      ⟨fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨P5, -⟩ := P4.quietD hwf4 hm5 r0mem r0rsp
      have hc' : E4.Deref.none2C.eval env4 = _ := hc.1
      rw [hnone] at hc'
    · -- `None`: `NotAGPower`.
      have h0' : (s.mem.g.logMiss v.c0 maxCells).1 = none := Option.isNone_iff_eq_none.mp hc'
      rw [h0'] at hlog
      exact hnap P5 hpc5 (gLogOr_none hlog)
    · -- `Some b`: on at 1556.
      obtain ⟨b, hb⟩ : ∃ b, (s.mem.g.logMiss v.c0 maxCells).1 = some b := by
        cases h1 : (s.mem.g.logMiss v.c0 maxCells).1 with
        | none => rw [h1] at hc'; cases hc'
        | some b => exact ⟨b, rfl⟩
      rw [hb] at hlog
      have hk5 : ∀ r ∈ [Reg64.rbx, .rdx, .r14, .r15], reg st5.data r = reg st4.data r :=
        fun r hr ↦ hm5.regs r _ (r0keep r hr)
      refine .done _ (.inr ⟨v.c0, hinK, hpc5, s', b, P5.rebase, ?_, logMiss_lt hb, ?_, ?_, ?_, ?_⟩)
      · rw [hmem4]; exact gLogOr_some hlog
      · rw [hk5 .rdx (by simp)]; exact hret.2 b hb
      · rw [hk5 .r14 (by simp), hk4 .r14 (by simp), hk3 .r14 (by simp [ks])]; exact h1r14
      · rw [hk5 .r15 (by simp), hk4 .r15 (by simp), hk3 .r15 (by simp [ks])]; exact h1r15
      · exact (hm5.regs .rbp _ r0bp).trans (ptr2_add _ _ _ _ 0 |>.trans (BitVec.add_zero _))
  · -- Found: its exponent `e`, below `MAX_CELLS` (1556) or not (7240).
    intro st3 e hpe P3 hd3 hk3 h3dx hfind
    have hlog := gLogBelow_found (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    rcases hpe with ⟨hpc3, he⟩ | ⟨hpc3, he⟩
    · have he' : e < maxCells := he
      simp only [he', ↓reduceIte] at hlog
      refine .done _ (.inr ⟨v.c0, hinK, hpc3, s, e, P3.rebase, gLogOr_some hlog, he', ?_,
        by rw [hk3 .r14 (by simp [ks])]; exact h1r14, by rw [hk3 .r15 (by simp [ks])]; exact h1r15,
        by rw [hk3 .rbp (by simp [ks])]; exact h1bp⟩)
      rw [h3dx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : e < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
      omega
    · have he' : ¬ e < maxCells := by show ¬ e < 268435456; omega
      simp only [he', ↓reduceIte] at hlog
      exact hnap P3 hpc3 (gLogOr_none hlog)

/-! ### The size -/

omit [Host] in
/-- `jbe`'s test: the sizes' length at most `k`. -/
theorem lenC_eval [Kraken.Labels] {env : Env} {len e : Nat}
    (hl : env.load 5 32 8 = BitVec.ofNat 64 len) (hlen : len < 2 ^ 64)
    (hk : kS.eval env = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    lenC.eval env = decide (len ≤ e) := by
  show (CmpOp.apply .ult .W64 (env.load 5 32 8) (kS.eval env) ||
    CmpOp.apply .eq .W64 (env.load 5 32 8) (kS.eval env)) = _
  rw [hl, hk]
  have he' : e < 2 ^ 64 := by omega
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
    Nat.mod_eq_of_lt he']
  by_cases h : len = e
  · subst h; simp
  · have hne : (BitVec.ofNat 64 len == BitVec.ofNat 64 e) = false := by
      rw [beq_eq_false_iff_ne]
      intro q
      have := congrArg BitVec.toNat q
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt he'] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- **The size** (1556): from `AtSz` with the logarithm `e`, past the sizes `NotAGPower`; else
`sizes[e]` and the allocation (`alloc_step`). -/
theorem size_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocArm ptr sel sizes) sid m) (hptr : ptr < 2 ^ 32)
    (hlt : s.r.fp + sel < maxCells) {x : K} (hx : inK (s.mem.word (s.r.fp + sel)) = .ok x)
    {st : MachineState} (hA : AtSz c k s L m x ptr st) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocArm ptr sel sizes) sid m) st := by
  obtain ⟨hpc, s', e, P, hlog, he, hdx, h14, h15, hbp⟩ := hA
  obtain ⟨-, -, p, hw24, hw32, hmap, hnw, hsz⟩ : allocArmFields m.dmem (hintAt hp i) ptr sel sizes :=
    H.hint.1
  have he32 : e < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
  have hlenLt : sizes.length < 2 ^ 64 := by have := lt_of_wordAt hw32; simpa using this
  set env := c.env st.data (hintEx hp i) [5] 0 with henv
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := P.on.env_wf_ro (H.ex_ok P.step P.on)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env sHint st.data := by
    refine P.on.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact h14.trans (H.r14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm)
  have hkS : kS.eval env = BitVec.ofNat 64 e := by
    show UnOp.apply .trunc .W32 (env.regs .rdx) = _
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hdx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show env.regs .rdx = reg st.data .rdx from rfl]
    omega
  have hlen : env.load 5 32 8 = BitVec.ofNat 64 sizes.length :=
    load_of_wordAt (Env.base_eq hb5) (H.word_kept P.step P.on (o := 32) hw32 (by decide))
  have hc := lenC_eval hlen hlenLt hkS he32
  obtain ⟨hw, ⟨s0mem, s0rsp, s0keep⟩, s0ax, s0r14⟩ := s_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨P1, hd1⟩ := P.quietD hwf hm1 s0mem s0rsp
    have hc1' : lenC.eval env = _ := hc1.1
    rw [hc] at hc1'
  · -- Past the sizes: `NotAGPower`.
    have hge : sizes.length ≤ e := of_decide_eq_true hc1'
    have hnone : sizes[e]? = none := List.getElem?_eq_none hge
    exact P1.fault hpl hE (.inl rfl) aY y_leaf aYr yr_leaf (by decide) (by decide) hpc1
      (runHint_allocArm_none _ _ _ hlt hx hlog hnone)
  -- `sizes[e]`: the size's region.
  have hle : e < sizes.length := Nat.lt_of_not_le (of_decide_eq_false hc1')
  set q := p + BitVec.ofNat 64 (4 * e) with hqd
  have hsz4 : WordAt m.dmem q 4 sizes[e] := hsz e hle
  have hnwP := hnw
  unfold NoWrap at hnwP
  have hqN : ∀ j < 4, q + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (4 * e + j) := fun j _ ↦ by
    rw [hqd, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hreadsQ : ∀ j < 4, c.K.reads (q + BitVec.ofNat 64 j) := fun j hj ↦ by
    refine H.refReads _ ⟨p.toNat, sizes.length, hw24, hw32, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hqN j hj]
    unfold InRange
    rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hkeptQ : ∀ j < 4, st1.data.dmem.get? (q + BitVec.ofNat 64 j) =
      m.dmem.get? (q + BitVec.ofNat 64 j) := fun j hj ↦
    P1.step.reads_kept H.on P1.on (hreadsQ j hj)
  have hqNat : q.toNat = p.toNat + 4 * e := by
    rw [hqd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * e) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hqok : (Mapped st1.data.dmem q 4 ∧ NoWrap q 4) ∧
      ∀ r ∈ c.fixedRegs, Apart q 4 r.1 r.2 := by
    refine ⟨⟨fun j hj ↦ ?_, by unfold NoWrap; omega⟩, fun r hr ↦ ?_⟩
    · rw [hkeptQ j hj, hqN j hj]
      exact hmap _ (by omega)
    · exact apart_of_forall (by unfold NoWrap; omega) (H.on.fixed_noWrap hr) (by decide)
        (c.fixedRegs_pos r hr) fun j hj hin ↦
          H.on.held.reads _ ⟨r, List.mem_append_left _ hr, hin⟩ (hreadsQ j hj)
  set env1 := c.env st1.data (hintEx hp i ++ [(q, 4)]) [5, 6] 0 with henv1
  have hb15 : env1.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb16 : env1.regions[6]? = some (q, 4) := rfl
  have hwf1 : env1.WFRo := P1.on.env_wf_ro (fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · exact H.ex_ok P1.step P1.on r hr
      · rw [List.mem_singleton] at hr; subst hr; exact hqok)
    (fun j hj ↦ by simp [hintEx] at hj; interval_cases j <;> simp)
  have h1ax : reg st1.data .rax = BitVec.ofNat 64 e := (hm1.regs .rax _ s0ax).trans hkS
  have hp24 : env1.load 5 24 8 = BitVec.ofNat 64 p.toNat :=
    load_of_wordAt (Env.base_eq hb15) (H.word_kept P1.step P1.on (o := 24) hw24 (by decide))
  have hm1' : Match env1 sSz st1.data := by
    refine P1.on.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := [(szA, 6, 0)])
      (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) ?_
    · intro q' hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ((hm1.regs .r14 _ s0r14).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _))).trans
        ((eval_ptr hb15 0).trans (BitVec.add_zero _)).symm
    · intro q' hq
      simp only [List.mem_singleton] at hq
      subst hq
      show szA.eval env1 = env1.base 6 + BitVec.ofInt 64 0
      rw [Env.base_eq hb16, show q + BitVec.ofInt 64 0 = q from BitVec.add_zero q]
      show BinOp.apply .add .W64 (env1.load 5 24 8)
        (BinOp.apply .mul .W64 (env1.regs .rax) (BitVec.ofNat 64 4)) = _
      rw [hp24, show env1.regs .rax = reg st1.data .rax from rfl, h1ax]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hqd, ← BitVec.ofNat_mul, Nat.mul_comm]
  obtain ⟨hwZ, ⟨z0mem, z0rsp, z0keep⟩, z13⟩ := z_leaves
  refine walk_then hpl hwZ hwf1 ⟨trivial, trivial⟩ hpc1 hm1'
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨P2, -⟩ := P1.quietD hwf1 hm2 z0mem z0rsp
  have hsz1 : WordAt st1.data.dmem (q + BitVec.ofNat 64 0) 4 sizes[e] := by
    rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero q]
    exact hsz4.of_agree hkeptQ
  have h13 : reg st2.data .r13 = BitVec.ofNat 64 sizes[e] :=
    (hm2.regs .r13 _ z13).trans (load_of_wordAt (Env.base_eq hb16) hsz1)
  have hszLt : sizes[e] < 2 ^ 32 := by have := lt_of_wordAt hsz4; simpa using this
  refine alloc_step hpl hE hX hN hG hC hSp H (s := s') (ptr := ptr) (size := sizes[e])
    ⟨P2.rebase, (hm2.regs .r15 _ (z0keep .r15 (by simp))).trans ((hm1.regs .r15 _
      (s0keep .r15 (by simp))).trans h15), h13, (hm2.regs .rbp _ (z0keep .rbp (by simp))).trans
      ((hm1.regs .rbp _ (s0keep .rbp (by simp))).trans hbp), hptr, hszLt⟩
    ((runHint_allocArm_ok _ _ _ hlt hx hlog (List.getElem?_eq_getElem hle)).trans
      (by rw [P.same.1])) hpc2

/-! ### The handler -/

/-- **`AllocArm`'s handler** (`RHint`'s tag `4`), given the callees' contracts. -/
theorem hintOk_allocArm {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hX : MemExtendSpec rt S) (hN : MemNoteSpec rt S)
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hlm : MemLogMissSpec rt S) : HintOk K rt S 4 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hrt hS
  obtain ⟨ptr, sel, sizes, rfl⟩ : ∃ ptr sel sizes, h = .allocArm ptr sel sizes := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, rfl⟩
  have hF : allocArmFields m.dmem (hintAt hp i) ptr sel sizes := H.hint.1
  have hpLt : ptr < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hsLt : sel < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  refine (disp_step hpl H (by simp [ht]) (by simp [ht]) hF.1 hF.2.1).bind fun st hD ↦ ?_
  rw [ht] at hD
  have h15 : reg st.data .r15 = BitVec.ofNat 64 ptr := hD.2.2.2.2.2.2.2.1
  obtain ⟨hwE, hSE⟩ := e_leaves
  refine (cell_step hpl H hD rfl (.inl ⟨rfl, rfl, rfl⟩) hwE hSE hsLt).bind
    fun st0 ⟨h0, h015⟩ ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id h0
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_wordK hpl get_walks H h0 hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | ⟨hG1, hk1⟩
    · exact .done _ (.inr hstop)
    have h115 : reg st1.data .r15 = BitVec.ofNat 64 ptr :=
      (hk1 .r15 (by simp)).trans (h015.trans h15)
    refine (log_step hpl hE hlm H hlt hG1 h115).bind fun st2 h2 ↦ ?_
    rcases h2 with hpost | ⟨x, hx, hA2⟩
    · exact .done _ hpost
    exact size_step hpl hE hX hN hG hC hSp H hpLt hlt hx hA2
  · exact oom_step hpl hE H h0 hpc0 hge

#guard_axioms runHint_allocArm_oom
#guard_axioms runHint_allocArm_inK
#guard_axioms runHint_allocArm_log
#guard_axioms runHint_allocArm_none
#guard_axioms runHint_allocArm_ok
#guard_axioms oom_step
#guard_axioms log_step
#guard_axioms size_step
#guard_axioms hintOk_allocArm

end

end ProverX64V3Clmul.Execute.WalkMem.E2.AllocArm
