module

public import ProverX64V3Clmul.Execute.WalkMem.E2.AllocDyn.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.DlogStep
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model
public import ProverX64V3Clmul.Execute.HeapBaseMiss
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `AllocDyn` handler (x86-64): `HintOk`

`hintOk_allocDyn`: `RHint::AllocDyn { ptr, size }` (tag `3`) enters at `.LBB484_28` (270), the
shared dispatch (`disp_step`) to `.LBB484_79` (517), then (`AllocDyn.Walks`):

- `E2.cell_step`: the cell `fp + size`; past `MAX_CELLS`, `OutOfMemory` (`oom_step`);
- `Mem::get` (`get_wordK`, `wide`, R15 `ptr` kept);
- `log_step`: `in_k` (`NotInK`), then `g_log_below(sz, MAX_CELLS)`: the index's probe (`probeP`) or
  `GPow::log_miss` (`PutSt.logMiss`); none is `NotAGPower`, else the allocation of that many
  cells (`alloc_step`, from `at_alloc`).

The faults leave through `fault_exitG` (`PutSt.faultG`). The model:
`runHint_allocDyn_*`, one per outcome.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.AllocDyn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverX64V3Clmul.Execute.WalkMem.E2.Alloc (AtDisp AllocAt disp_step alloc_step)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (notKC_eval)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf boundC_false homeR_eval shR_eval
  small2C_eval none2C_eval gLogBelow_found gLogBelow_miss gLogOr_some gLogOr_none)
open ProverX64V3Clmul.Hints.FindProof (kOf kOf_eq)
open ProverX64V3Clmul.Execute.HeapBase (logMiss_lt)
open ProverAsm.Model.Execute (RHint Mem Run Fault GPowTable maxCells runHint allocate inK)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

/-! ## The model -/

section
variable {T : Type} [GPowTable T] (m : Mem T) (r : Run) {ptr size : Nat} (sid : Nat) {x : K}

/-- **`AllocDyn`, the size's cell past `MAX_CELLS`**: `OutOfMemory`. -/
public theorem runHint_allocDyn_oom (h : ¬ r.fp + size < maxCells) :
    runHint m r (.allocDyn ptr size) sid = .error .outOfMemory := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.errB]

/-- **`AllocDyn`, the size's word not in `K`**: `in_k`'s fault. -/
public theorem runHint_allocDyn_inK (h : r.fp + size < maxCells) {f : Fault}
    (hk : inK (m.word (r.fp + size)) = .error f) :
    runHint m r (.allocDyn ptr size) sid = .error f := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, E2.errB]

/-- **`AllocDyn`, no logarithm below `MAX_CELLS`**: `NotAGPower`. -/
public theorem runHint_allocDyn_log (h : r.fp + size < maxCells)
    (hk : inK (m.word (r.fp + size)) = .ok x)
    (hl : m.gLogOr x maxCells (.notAGPower x) = .error (.notAGPower x)) :
    runHint m r (.allocDyn ptr size) sid = .error (.notAGPower x) := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hl, E2.errB]

/-- **`AllocDyn`, the logarithm `e`**: the allocation of `e` cells. -/
public theorem runHint_allocDyn_ok (h : r.fp + size < maxCells)
    (hk : inK (m.word (r.fp + size)) = .ok x) {e : Nat} {m' : Mem T}
    (hl : m.gLogOr x maxCells (.notAGPower x) = .ok (e, m')) :
    runHint m r (.allocDyn ptr size) sid = allocate m' r ptr e := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hl]

end

/-! ## The handler -/

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {ptr size : Nat}

/-- **The cell past `MAX_CELLS`** (1213): `OutOfMemory` into slot `464` and the error exit. -/
theorem oom_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocDyn ptr size) sid m) {st0 : MachineState}
    (hA : AtCellAt k 522 1213 m (s.r.fp + size) st0) (hpc : st0.pc = Host.addrOf (k + 1213))
    (hge : maxCells ≤ s.r.fp + size) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocDyn ptr size) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  obtain ⟨hw, h1⟩ := o_leaf
  exact (putSt_at H hd0 hrsp0 hdf0).faultG hpl hE (oo := 464) (of := 1024) (op := 72)
    (by decide) (by decide) (by decide) (by decide) hw h1
    (by rw [hd0]; exact H.iter.2.2.2.2.2.1) (by decide) (by decide) (.inl rfl) or_leaves hpc
    (runHint_allocDyn_oom _ _ _ (by omega))

/-- **On to the allocation** (2450) from a state of the handler: `AllocAt` with the `Mem` past
the logarithm `e` (R13), the allocation of `e` cells. -/
theorem at_alloc (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocDyn ptr size) sid m) (hptr : ptr < 2 ^ 32)
    (hlt : s.r.fp + size < maxCells) {x : K} (hx : inK (s.mem.word (s.r.fp + size)) = .ok x)
    {s' : LS} {e : Nat} (hlog : s.mem.gLogOr x maxCells (.notAGPower x) = .ok (e, s'.mem))
    (he : e < maxCells) {m1 : MachineData} {st : MachineState}
    (P : PutSt c true s L m [] m1 s' st.data) (hpc : st.pc = Host.addrOf (k + 2450))
    (h13 : reg st.data .r13 = BitVec.ofNat 64 e) (h15 : reg st.data .r15 = BitVec.ofNat 64 ptr)
    (hbp : reg st.data .rbp = c.ma) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocDyn ptr size) sid m) st :=
  alloc_step hpl hE hX hN hG hC hSp H ⟨P.rebase, h15, h13, hbp, hptr,
    by have : maxCells = 268435456 := rfl; omega⟩
    ((runHint_allocDyn_ok _ _ _ hlt hx hlog).trans (by rw [P.same.1])) hpc

/-- **`in_k` and `g_log_below`**: from `GotWord` at 2415 of the size's word `v` (R15 `ptr`),
`HintPost`: `NotInK`, `NotAGPower`, or the allocation. -/
theorem log_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocDyn ptr size) sid m) (hptr : ptr < 2 ^ 32)
    (hlt : s.r.fp + size < maxCells) {st : MachineState}
    (hG' : GotWord c k 2415 m (s.mem.word (s.r.fp + size)) st)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 ptr) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocDyn ptr size) sid m) st := by
  set v := s.mem.word (s.r.fp + size) with hv
  obtain ⟨hpc, hd, hrsp0, hdf0, hrbp0, hr140, hwE, hok⟩ := hG'
  have hon : On c s L st.data := H.on.congr hd hrsp0 hdf0
  have P0 : PutSt c true s L m [] st.data s st.data := putSt_at H hd hrsp0 hdf0
  have hco := hon.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  set a := reg st.data .rax with ha
  set env := c.env st.data [(a, 24)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; rw [hd]; exact hok)
    (fun j hj ↦ by simp at hj; subst hj; simp)
  have hm : Match env sWordD st.data := by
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
  have hkc : inKC.eval env = decide (v.c1 = 0 ∧ v.c2 = 0) := by
    have : (!inKC.eval env) = !decide (v.c1 = 0 ∧ v.c2 = 0) := notKC_eval h8 h16
    simpa using this
  have hn : env.load 2 88 8 = BitVec.ofNat 64 co.n := hon.l88
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat := fun h ↦ h.prog
  obtain ⟨hw, h2mem, h2rsp, ⟨q1mem, q1rsp, q1keep⟩, h1bp', h1bx, h1ax, h1cx, h1dx, h1si, h1r12⟩ :=
    w_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- The home slot's bounds panic: excluded.
    exact absurd (show (E4.Deref.boundC (.load 5 0 8)).eval env = true from hc1.1)
      (by rw [boundC_false hco hn hon.l112]; decide)
  rotate_left
  · -- `NotInK` (2421): into slot `144`.
    have h' : inKC.eval env = false := hc1.1
    rw [hkc] at h'
    have hnk : ¬ (v.c1 = 0 ∧ v.c2 = 0) := of_decide_eq_false h'
    obtain ⟨P1, -⟩ := P0.quietD hwf hm1 h2mem h2rsp
    have hi : inK v = .error (.notInK v) := by simp only [inK, hnk, ↓reduceIte]; rfl
    obtain ⟨hwN, hN1⟩ := n_leaf
    exact P1.faultG hpl hE (oo := 144) (of := 1024) (op := 40) (by decide) (by decide)
      (by decide) (by decide) hwN hN1 (hprog P1.on) (by decide) (by decide) (.inl rfl) nr_leaves
      hpc1
      (runHint_allocDyn_inK _ _ _ hlt hi)
  -- In `K`: the probe from the tag byte (2842).
  have h' : inKC.eval env = true := hc1.2.1
  rw [hkc] at h'
  have hk : v.c1 = 0 ∧ v.c2 = 0 := of_decide_eq_true h'
  have hinK : inK v = .ok v.c0 := by simp only [inK, hk, and_self, ↓reduceIte]; rfl
  set y := v.c0.lane.toBitVec with hyd
  have hky : kOf y = v.c0 := (kOf_eq rfl).symm
  have hyE : (Sym.load 5 0 8).eval env = y := h0.trans (E4.Deref.Modes.lane_ofNat _)
  obtain ⟨P1, -⟩ := P0.quietD hwf hm1 q1mem q1rsp
  have hmask : E4.Deref.Modes.maskS.eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [E4.Deref.Modes.maskS_eval (e := co.e) (hn.trans (by rw [hco.pow])), hco.pow]
  have h1bp : reg st1.data .rbp = c.ma :=
    (hm1.regs .rbp _ h1bp').trans ((eval_ptr (c.env_base_fixed st.data _ [5] _ (j := 2) rfl)
      0).trans (BitVec.add_zero _))
  have h1r15 : reg st1.data .r15 = BitVec.ofNat 64 ptr :=
    (hm1.regs .r15 _ (q1keep .r15 (by simp))).trans h15
  -- `NotAGPower` (2880): into slot `752`.
  have hnap : ∀ {st' : MachineState} {m1 : MachineData} {s' : LS},
      PutSt c true s L m [] m1 s' st'.data → st'.pc = Host.addrOf (k + 2880) →
      s.mem.gLogOr v.c0 maxCells (.notAGPower v.c0) = .error (.notAGPower v.c0) →
      Eventually (step1 Host.exe) (HintPost c k s L (.allocDyn ptr size) sid m) st' :=
    fun P hpc hres ↦ by
      obtain ⟨hwX, hX1⟩ := x_leaf
      exact P.faultG hpl hE (oo := 752) (of := 1024) (op := 40) (by decide) (by decide)
        (by decide) (by decide) hwX hX1 (hprog P.on) (by decide) (by decide) (.inl rfl) xr_leaves
        hpc
        (runHint_allocDyn_log _ _ _ hlt hinK hres)
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := t_leaves
  obtain ⟨hwL, hL0, hL1, hL3, hL3r⟩ := l_leaves
  refine probeP hpl (tR := .rsi) (kR := .rbx) (exR := .r13) (ks := ks) hwT hwL hT0 ⟨hT2, hT2cx⟩
    hL0 hL1 hL1 ⟨hL3, hL3r⟩ (fun _ _ h he ↦ small2C_eval h he) (by simp [ks]) P1 hpc1
    ((hm1.regs .rax _ h1ax).trans hmask) ((hm1.regs .rcx _ h1cx).trans hn)
    ((hm1.regs .rdx _ h1dx).trans ((shR_eval hco hn _).trans (by rw [hyE])))
    ((hm1.regs .rsi _ h1si).trans hon.l104)
    ((hm1.regs .r12 _ h1r12).trans ((homeR_eval hco hn _).trans (by rw [hyE])))
    ((hm1.regs .rbx _ h1bx).trans hyE)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      exact h1bp.trans ((eval_ptr (c.env_base_fixed st1.data _ [5] _ (j := 2) rfl) 0).trans
        (BitVec.add_zero _)).symm) ?_ ?_
  · -- A miss (2870): `GPow::log_miss(g, sz, MAX_CELLS)`.
    intro st3 hpc3 P3 hd3 hk3 hfind
    have hlog := gLogBelow_miss (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    obtain ⟨hwM, mrdi, mrsi, mrdx⟩ := m_walk
    refine P3.logMiss hpl hlm (kr := [.rbx, .r14, .r15]) (by decide)
      (fun _ hx ↦ absurd hx List.not_mem_nil) hwM hpc3 mrdi mrsi (b := maxCells) mrdx (by decide)
      (y := y) ((hk3 .rbx (by simp [ks])).trans ((hm1.regs .rbx _ h1bx).trans hyE))
      (fun st h ↦ .done _ (.inr h)) fun st4 hpc4 s' P4 hmem4 hret hk4 ↦ ?_
    rw [hky] at hmem4 hret
    set env4 := c.env st4.data [] [] 0 with henv4
    have hwf4 : env4.WFRo := P4.on.env_wf (by simp) (by simp) (by simp)
    have hm4 : Match env4 sNone st4.data :=
      P4.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hsome : someC.eval env4 = (s.mem.g.logMiss v.c0 maxCells).1.isSome := by
      have : (!someC.eval env4) = (s.mem.g.logMiss v.c0 maxCells).1.isNone :=
        none2C_eval (env := env4) hret.1
      cases h1 : (s.mem.g.logMiss v.c0 maxCells).1 <;> rw [h1] at this <;> simpa using this
    obtain ⟨hwR, ⟨r0mem, r0rsp, r0keep⟩, r0bp, r013⟩ := r_leaves
    refine walk_then hpl hwR hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
      ⟨fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨P5, -⟩ := P4.quietD hwf4 hm5 r0mem r0rsp
      have hc' : someC.eval env4 = _ := hc.1
      rw [hsome] at hc'
    · -- `Some b`: the allocation of `b` cells.
      obtain ⟨b, hb⟩ : ∃ b, (s.mem.g.logMiss v.c0 maxCells).1 = some b :=
        Option.isSome_iff_exists.mp hc'
      rw [hb] at hlog
      have hbl := logMiss_lt hb
      have hk5 : ∀ r ∈ [Reg64.rbx, .r14, .r15], reg st5.data r = reg st4.data r :=
        fun r hr ↦ hm5.regs r _ (r0keep r hr)
      refine at_alloc hpl hE hX hN hG hC hSp H hptr hlt hinK (by rw [hmem4]; exact gLogOr_some hlog)
        hbl P5 hpc5 ?_ ?_ ?_
      · rw [show reg st5.data .r13 = _ from hm5.regs .r13 _ r013]
        have hdx := congrArg BitVec.toNat (hret.2 b hb)
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hdx
        have : b < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (env4.regs .rdx)).toNat = _
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [show env4.regs .rdx = reg st4.data .rdx from rfl]
        omega
      · rw [hk5 .r15 (by simp), hk4 .r15 (by simp), hk3 .r15 (by simp [ks])]; exact h1r15
      · exact (hm5.regs .rbp _ r0bp).trans (ptr2_add _ _ _ _ 0 |>.trans (BitVec.add_zero _))
    · -- `None`: `NotAGPower`.
      have h0' : (s.mem.g.logMiss v.c0 maxCells).1 = none := by
        cases h1 : (s.mem.g.logMiss v.c0 maxCells).1 with
        | none => rfl
        | some b => rw [h1] at hc'; cases hc'
      rw [h0'] at hlog
      exact hnap P5 hpc5 (gLogOr_none hlog)
  · -- Found: its exponent `e` in R13, below `MAX_CELLS` (2450) or not (2880).
    intro st3 e hpe P3 hd3 hk3 h313 hfind
    have hlog := gLogBelow_found (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    rcases hpe with ⟨hpc3, he⟩ | ⟨hpc3, he⟩
    · have he' : e < maxCells := he
      simp only [he', ↓reduceIte] at hlog
      exact at_alloc hpl hE hX hN hG hC hSp H hptr hlt hinK (gLogOr_some hlog) he' P3 hpc3 h313
        (by rw [hk3 .r15 (by simp [ks])]; exact h1r15)
        (by rw [hk3 .rbp (by simp [ks])]; exact h1bp)
    · have he' : ¬ e < maxCells := by show ¬ e < 268435456; omega
      simp only [he', ↓reduceIte] at hlog
      exact hnap P3 hpc3 (gLogOr_none hlog)

/-- **`AllocDyn`'s handler** (`RHint`'s tag `3`), given the callees' contracts. -/
theorem hintOk_allocDyn {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hX : MemExtendSpec rt S) (hN : MemNoteSpec rt S)
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hlm : MemLogMissSpec rt S) : HintOk K rt S 3 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨ptr, size, rfl⟩ : ∃ ptr size, h = .allocDyn ptr size := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, rfl⟩
  have hF : allocDynFields m.dmem (hintAt hp i) ptr size := H.hint.1
  have hpLt : ptr < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hsLt : size < 2 ^ 32 := by have := lt_of_wordAt hF.2; simpa using this
  refine (disp_step hpl H (by simp [ht]) (by simp [ht]) hF.1 hF.2).bind fun st hD ↦ ?_
  rw [ht] at hD
  have h15 : reg st.data .r15 = BitVec.ofNat 64 ptr := hD.2.2.2.2.2.2.2.1
  obtain ⟨hwE, hSE⟩ := e_leaves
  refine (cell_step hpl H hD rfl (.inr ⟨rfl, rfl, rfl⟩) hwE hSE hsLt).bind
    fun st0 ⟨h0, h015⟩ ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id h0
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_wordK hpl get_walks H h0 hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | ⟨hG1, hk1⟩
    · exact .done _ (.inr hstop)
    exact log_step hpl hE hX hN hG hC hSp hlm H hpLt hlt hG1
      ((hk1 .r15 (by simp)).trans (h015.trans h15))
  · exact oom_step hpl hE H h0 hpc0 hge

#guard_axioms runHint_allocDyn_oom
#guard_axioms runHint_allocDyn_inK
#guard_axioms runHint_allocDyn_log
#guard_axioms runHint_allocDyn_ok
#guard_axioms oom_step
#guard_axioms at_alloc
#guard_axioms log_step
#guard_axioms hintOk_allocDyn

end

end ProverX64V3Clmul.Execute.WalkMem.E2.AllocDyn
