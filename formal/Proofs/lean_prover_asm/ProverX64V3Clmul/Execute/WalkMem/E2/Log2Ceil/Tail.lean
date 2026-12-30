module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Loop

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): `cl`, `g_pow` and the put

From `cl`'s block (`AtTail`, 1116, the word in RDX:RAX): `w1116` computes `μ = max(cl, floor)` in
EBX (`muS_eval`) and the destination's cell `fp + dst` in R13; past `MAX_CELLS`, `ExecError::new`
and the error exit (1138, `WalkMem.oom_exit`); else `w1150` starts `g_pow` (`g^0` at once, or the
loop `powL`, `ExpPow.pow_run`), and at 2359 `w2359` stages `g^μ` at `1024(%rsp)` for the put
(`putL`, `put_cell`), whose continuation is the hint loop (242). `tail_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverAsm.Model.Execute (Mem Fault maxCells)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K g ofK)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (pow_run)
open ProverX64V3Clmul.Execute.GPowLoop (keeps reg_of_keeps powAcc_lane)
open ProverX64V3Clmul.Pool.GPowers (powAcc)

@[expose] public section

/-- `Log2Ceil`'s exponent `max(cl, floor)` of the `nb` cells' bits from `b`. -/
def muOf (x : Mem GPow) (b nb floor : Nat) : Nat := max (E2.ceilLog x b nb) floor

/-- **`Log2Ceil`'s result** past `bits_base` (`x0`, `b`): the put of `g^μ` at `fp + dst`, or
`OutOfMemory` past `MAX_CELLS`. -/
def tailRes (x : Mem GPow) (fp dst b nb floor : Nat) : Except Fault (Mem GPow) :=
  if fp + dst < maxCells then x.put (fp + dst) (ofK (g ^ muOf x b nb floor)) else .error .outOfMemory

section
variable [Kraken.Labels] {env : Env}

/-- `μ = 0` (EBX). -/
theorem muZ_eval {mu : Nat} (h : env.regs .rbx = BitVec.ofNat 64 mu) (hl : mu < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval env =
      decide (mu = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs .rbx) (env.regs .rbx))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h0 : mu = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- `used ≤ a`, the cell R13's `u32`. -/
theorem growL_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : env.regs .r13 = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    growL.eval env = decide (used ≤ a) := by
  have ht : (Sym.un .trunc .W32 (.reg .r13)).eval env = BitVec.ofNat 64 a := trunc_eval hc hcl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 (.reg .r13)).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 (.reg .r13)).eval env)) = _
  rw [ht, hu]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The put** (from 2359): `HintInv` at `s1`, RBP the `Mem`, R13 the cell `a`, R14 `g^μ`'s lane;
`EndAt` of `s1`'s `put`. -/
theorem put_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hon0 : On c s L m) {h : BitVec 64} {s1 : LS} {a mu : Nat} (ha : a < maxCells)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2359)) (hI : HintInv c s L m h s1 st.data)
    (hrbp : reg st.data .rbp = c.ma) (h13 : reg st.data .r13 = BitVec.ofNat 64 a)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 (ofK (g ^ mu)).c0.lane.toNat) :
    Eventually (step1 Host.exe) (EndAt c k s L m (s1.mem.put a (ofK (g ^ mu)))) st := by
  obtain ⟨hon, hstep, kl, hr, hsame, -⟩ := hI
  have Hh := hon.held
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have hul : s1.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sMem st.data := by
    refine hon.handler_match (regs := [(.rbp, .ptr 2 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hrbp.trans ptr2_eval.symm
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hgrow := growL_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul
    (show env.regs .r13 = _ from h13) ha32
  obtain ⟨hww, hff, hw0, hw8, hw16, hrsp1, hrbx1, hk1⟩ := w2359_leaf
  set v : E := ofK (g ^ mu) with hvdef
  have e1 : v.c1.lane.toNat = 0 := rfl
  have e2 : v.c2.lane.toNat = 0 := rfl
  have key : ∀ st1 : MachineState, Match env w2359.S0 st1.data →
      ((st1.pc = Host.addrOf (k + putL.iL) ∧ a < s1.mem.used) ∨
        (st1.pc = Host.addrOf (k + putL.iG) ∧ s1.mem.used ≤ a)) →
      Eventually (step1 Host.exe) (EndAt c k s L m (s1.mem.put a v)) st1 := by
    rintro ⟨d1, pc1⟩ hm1 hi
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp1 hww hff
    have hv : WordE d1.dmem (c.slot putL.q) v := by
      refine ⟨?_, ?_, ?_⟩
      · have := Match.slotWord hm1 hb0 (o := 1024) (by decide) hw0
        rwa [show (Sym.reg .r14).eval env = _ from h14, E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
          at this
      · have := Match.slotWord hm1 hb0 (o := 1032) (by decide) hw8
        rw [show putL.q = 1024 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          BitDecompose.slot_add' c 1024 8, e1]; exact this
      · have := Match.slotWord hm1 hb0 (o := 1040) (by decide) hw16
        rw [show putL.q = 1024 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          BitDecompose.slot_add' c 1024 16, e2]; exact this
    have hrbx : reg d1 .rbx = BitVec.ofNat 64 a :=
      (hm1.regs .rbx _ hrbx1).trans (trunc_eval (show env.regs .r13 = _ from h13) ha32)
    have hr13 : reg d1 .r13 = BitVec.ofNat 64 a := (reg_of_keeps hm1 hk1 (by simp)).trans h13
    have hr14 : reg d1 .r14 = BitVec.ofNat 64 v.c0.lane.toNat :=
      (reg_of_keeps hm1 hk1 (by simp)).trans h14
    have hPS : PutSt c true s L m putL.rs d1 s1 d1 :=
      ⟨hon0, hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1,
        ⟨hr, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hput1 : ∀ {i : Nat}, (i = putL.iL ∧ a < s1.mem.used) ∨
        (i = putL.iG ∧ s1.mem.used ≤ a) →
        Eventually (step1 Host.exe) (PutPost c k true s L m putL d1 s1 a v)
          ⟨d1, Host.addrOf (k + i)⟩ := fun hi' ↦
      hputc k hpl c hG hC hSp putL true putL_walks.toPutLookWalks s s1 L m d1 hPS a v ha
        hrbx hr13 (fun h ↦ absurd h (by decide)) hv hv hr14 (by rw [e1]; rfl) (by rw [e2]; rfl) _
        (hi'.imp_right fun h ↦ ⟨h.1, h.2, putL_walks⟩)
    have hrun : Eventually (step1 Host.exe) (PutPost c k true s L m putL d1 s1 a v) ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    refine hrun.mono fun st2 hpost ↦ ?_
    rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨hpc2, s'', hPS2, hputO, -, -, -⟩
    · exact .inr hstop
    · exact .inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩⟩
    · obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      exact .inl ⟨hPS2.keeps, .inl ⟨hpc2.elim id id, s'', hPS2.on, hPS2.step, hputO, hr2,
        ⟨hks2, hes2, hrh2, hhk2⟩⟩⟩
  refine walk_then hpl w2359 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, by
        have h' : growL.eval env = true := hc1
        rw [hgrow] at h'
        simpa using h'⟩),
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, by
        have h' : growL.eval env = false := hc1
        rw [hgrow] at h'
        simpa using h'⟩), trivial⟩

/-- **`cl`, `g_pow` and the put**: from `cl`'s block (1116) past `bits_base` (`x0`, `b`) of the
hint's `nbits` cells, `EndAt` of `tailRes`. -/
theorem tail_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hE : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos) {bits : LeanVM.Prover.Exec.BitsDest}
    {dst nbits floor : Nat} (H : HintPre c s L i n hp sp (.log2Ceil bits dst nbits floor) sid m)
    {x0 : Mem GPow} {b : Nat} {st : MachineState}
    (hT : AtTail c k s L m x0 (hintAt hp i) b nbits st) :
    Eventually (step1 Host.exe) (EndAt c k s L m (tailRes x0 s.r.fp dst b nbits floor)) st := by
  have hF : log2CeilFields m.dmem (hintAt hp i) bits dst nbits floor := H.hint.1
  have hnb : nbits ≤ 128 := H.wf
  obtain ⟨hpc, ⟨s1, rfl, hI, hrbp⟩, hdx, hax, hr14⟩ := hT
  obtain ⟨hon, hstep, kl, hr, hsame, w96⟩ := id hI
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hdLt : dst < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hflLt : floor < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.1; simpa using this
  set env := c.env st.data (hintEx hp i) [5] 0 with henv
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (H.ex_ok hstep hon)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env BitDecompose.sHint st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hr14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hint : ∀ {o v : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) 4 v → o + 4 ≤ 40 →
      env.load 5 o 4 = BitVec.ofNat 64 v := fun hw ho ↦
    load_of_wordAt (Env.base_eq hb5) (H.word_kept hstep hon hw ho)
  have hDst := hint (o := 4) hF.1 (by decide)
  have hFl := hint (o := 12) hF.2.2.1 (by decide)
  have hit := IterLocals.keep H.iter kl
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp := E3.slot_load (o := 48) hit.2.2.2.2.1
  have hdstE : dstS.eval env = BitVec.ofNat 64 (s.r.fp + dst) := add_eval hFp hDst
  have hw128 : bitsWord s1.mem b nbits < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (bitsWord_lt _ _ _) (Nat.pow_le_pow_right (by decide) hnb)
  set mu := muOf s1.mem b nbits floor with hmu
  have hmuE : muS.eval env = BitVec.ofNat 64 mu := by
    rw [muS_eval (show env.regs .rdx = _ from hdx) (show env.regs .rax = _ from hax) hw128 hFl hflLt,
      hmu, muOf, ceilLog_eq]
  have hmuLt : mu < 2 ^ 32 := by
    have hc : E2.ceilLog s1.mem b nbits ≤ 128 := by
      rw [ceilLog_eq]
      split
      · omega
      · have := (Nat.log2_lt (n := bitsWord s1.mem b nbits - 1) (by omega) (k := 128)).mpr
          (by omega)
        omega
    simp only [hmu, muOf]; omega
  have hlt := ult_lit_eval (l := 268435456) hdstE (by omega) (by decide)
  obtain ⟨hmem1, hrsp1, hrbx1, hr131, hr141, hk1⟩ := w1116_leaf
  refine walk_then hpl w1116 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmem1 hrsp1
    have hI1 := hI.quiet H.on hd1 hr1 hdf1
    have hbp1 : reg st1.data .rbp = c.ma := (reg_of_keeps hm1 hk1 (by simp)).trans hrbp
    have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 mu := (hm1.regs .rbx _ hrbx1).trans hmuE
    have h131 : reg st1.data .r13 = BitVec.ofNat 64 (s.r.fp + dst) :=
      (hm1.regs .r13 _ hr131).trans hdstE
  · -- Below `MAX_CELLS`: `g_pow`, then the put.
    have hdM : s.r.fp + dst < maxCells := by
      have h' : (SBool.cmp .ult .W64 dstS (.lit 268435456)).eval env = true := hc1
      rw [hlt] at h'
      unfold maxCells; exact of_decide_eq_true h'
    have hres : tailRes s1.mem s.r.fp dst b nbits floor =
        s1.mem.put (s.r.fp + dst) (ofK (g ^ mu)) := by
      rw [hmu]; simp only [tailRes, hdM, ↓reduceIte]
    rw [hres]
    set env2 := c.env st1.data [] [] 0 with henv2
    have hwf2 : env2.WFRo := hon1.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match env2 sNone st1.data :=
      hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hz := muZ_eval (env := env2) hbx1 hmuLt
    obtain ⟨hS, hax2, hcx2, hdx2⟩ := w1150_leaf
    refine walk_then hpl w1150 hwf2 ⟨trivial, trivial, trivial⟩ hpc1 hm2
      ⟨fun st2 ⟨hm3, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm3, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, trivial⟩
    · -- `μ = 0`: `g^0`.
      obtain ⟨hmem2, hrsp2, hr142, hk2⟩ := hS w1150.S0 (by simp)
      have h0 : mu = 0 := by
        have h' : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval env2 =
          true := hc2
        rw [hz] at h'; exact of_decide_eq_true h'
      obtain ⟨hd2, hr2, hdf2, -⟩ := hon1.leaf_quiet hwf2 hm3 hmem2 hrsp2
      refine put_step hputc hpl hG hC hSp H.on hdM hpc2 (hI1.quiet H.on hd2 hr2 hdf2)
        ((reg_of_keeps hm3 hk2 (by simp)).trans hbp1)
        ((reg_of_keeps hm3 hk2 (by simp)).trans h131) ?_
      rw [show reg st2.data .r14 = _ from hm3.regs .r14 _ hr142, h0]
      rfl
    · -- `g_pow`'s loop from `1`, the base `2`.
      obtain ⟨hmem2, hrsp2, hr142, hk2⟩ := hS w1150.S1 (by simp)
      have hne0 : mu ≠ 0 := by
        have h' : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval env2 =
          false := hc2
        rw [hz] at h'; exact of_decide_eq_false h'
      obtain ⟨hd2, hr2, hdf2, hon2⟩ := hon1.leaf_quiet hwf2 hm3 hmem2 hrsp2
      have hI2 := hI1.quiet H.on hd2 hr2 hdf2
      have hit2 := IterLocals.keep H.iter hI2.2.2.1
      refine (pow_run hpl powL_walks mu st2 hon2 hit2 hpc2 hne0 (by omega)
        ((hm3.regs .rax _ hax2).trans (trunc_eval hbx1 hmuLt)) (hm3.regs .rcx _ hcx2)).bind
        fun st3 ⟨hpc3, hd3, hr3, hdf3, hres3, hks3⟩ ↦ ?_
      refine put_step hputc hpl hG hC hSp H.on hdM hpc3 (hI2.quiet H.on hd3 hr3 hdf3)
        ((hks3 .rbp (by simp [powL])).trans ((reg_of_keeps hm3 hk2 (by simp)).trans hbp1))
        ((hks3 .r13 (by simp [powL])).trans ((reg_of_keeps hm3 hk2 (by simp)).trans h131)) ?_
      have hres3' : reg st3.data .r14 = powAcc (reg st2.data .r14) (reg st2.data .rdx) mu := hres3
      rw [hres3', show reg st2.data .r14 = _ from hm3.regs .r14 _ hr142,
        show reg st2.data .rdx = _ from hm3.regs .rdx _ hdx2, powAcc_lane]
      rfl
  · -- Past `MAX_CELLS`: `ExecError::new`'s `OutOfMemory`, the error exit.
    have hge : maxCells ≤ s.r.fp + dst := by
      have h' : (SBool.cmp .ult .W64 dstS (.lit 268435456)).eval env = false := hc1
      rw [hlt] at h'
      unfold maxCells; exact Nat.le_of_not_lt (of_decide_eq_false h')
    have hres : tailRes s1.mem s.r.fp dst b nbits floor = .error .outOfMemory := by
      simp only [tailRes, show ¬ s.r.fp + dst < maxCells by omega, ↓reduceIte]
    rw [hres]
    obtain ⟨-, hstep1, kl1, -, -, -⟩ := hI1
    have hit1 := IterLocals.keep H.iter kl1
    refine (oom_exit hpl hE hbaby wErr err_leaf wErrRet errRet_leaf hon1 hpc1 (by
        show (c.env st1.data [] [] _).load 0 80 8 = _
        rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
          rw [slot_eq c 72]; exact hit1.2.2.2.2.2.1)]
        simp)).mono ?_
    rintro st' (⟨hpc', kl', s', eb, hon', hstep', herr, hfresh, hks, hes⟩ | hstop)
    · exact .inl ⟨kl1.trans kl', .inr ⟨hpc', s', eb, .outOfMemory, hon',
        Step.trans H.on hon1 hstep1 hstep', herr, hfresh, rfl, hks.trans hsame.1,
        hes.trans hsame.2.1⟩⟩
    · exact .inr (.of_alloc ⟨_, rfl⟩ hstop)

#guard_axioms put_step
#guard_axioms tail_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil
