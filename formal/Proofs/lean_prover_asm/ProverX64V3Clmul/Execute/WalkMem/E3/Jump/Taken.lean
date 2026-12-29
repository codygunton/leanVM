module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.TakenKit
public import ProverX64V3Clmul.Execute.WalkMem.Head
public import ProverX64V3Clmul.Execute.HeapBaseMiss

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the jump taken

From 4053 (`c`'s low limb nonzero, the row pushed), the model's two logarithms (`runOp_jump_taken`):

- `log_d` (4053): the program's size (`movq 16(%rdx)`, the program's ops slice, region `5`), `d`'s
  logarithm below it by the g-power index (`idx_probe`) or `GPow::log_miss`; none is `NotAGPower`
  (7872), else on to `f`'s with the new pc in EBX.
- `log_f` (4098): `f`'s logarithm below `MAX_CELLS` likewise, stored at `92(%rsp)` (the new `fp`).
- `jump_head` (4141): none is `NotAGPower` (7885); else the loop's head (126) with the new pc and
  `fp`, the step counted: `OpPost`'s second branch.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idx_probe gLogBelow_found gLogBelow_miss
  gLogOr_some gLogOr_none boundC_false homeR_eval shR_eval none2C_eval smallX_eval trunc32_eval
  idxOf keyC emptyC)
open ProverX64V3Clmul.Hints.FindProof (kOf kOf_eq)
open ProverX64V3Clmul.Execute.HeapBase (logMiss_lt)
open ProverAsm.Model.Execute (Op maxCells Mem emitOf)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {oc od of : Nat}

/-- **The jump** (4141): `f`'s logarithm `rO` (AL `1` where it is some, `92(%rsp)` its value `v`),
the `Mem` past both logarithms `s.mem`; none is `NotAGPower`, else the loop's head (126) with EDI
the new pc `pcN` (EBX). -/
theorem jump_head (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (H : JTk c s0 L m0 oc od of) {s : LS} {v pcN : Nat} {y : Mem GPow}
    {rO : Option Nat} {st : MachineState}
    (P : JSt c s0 L m0 (fJ s0 oc od of).lane.toNat { s with r := { s.r with fp := v } } st.data)
    (hpc : st.pc = Host.addrOf (k + 4141))
    (hsame : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ++ [emitOf c.prog s0.mem s0.r (.jump oc od of)])
    (hd : (xJ s0 oc od of).gLogBelow (dJ s0 oc od) c.plan.prog.size = (some pcN, y))
    (hpcN : pcN < c.plan.prog.size)
    (hf : y.gLogBelow (fJ s0 oc od of) maxCells = (rO, s.mem))
    (hv : ∀ b, rO = some b → v = b ∧ b < maxCells)
    (hrax : (reg st.data .rax).setWidth 32 = if rO.isSome then 1 else 0)
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 pcN) (hrbp : reg st.data .rbp = c.ma) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st := by
  have hon := P.on
  have hop := H.op
  have hmc : maxCells = 268435456 := rfl
  have hfits := (c.K.shared_plan _ _ _ _ _ hon.held.shared).fits
  have hrun := H.run
  rw [bind_ok (gLogOr_some hd)] at hrun
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hnone := none2C_eval (env := env) hrax
  obtain ⟨hw, ⟨h0w, h0rsp⟩, ⟨q1mem, q1rsp, q1keep⟩, h1di, h1dx, h1cx, h1ax, h14⟩ := h_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- No logarithm: `NotAGPower` for `f`.
    have hc' : E4.Deref.none2C.eval env = true := hc.1
    rw [hnone] at hc'
    have hr0 : rO = none := Option.isNone_iff_eq_none.mp hc'
    rw [hr0] at hf
    obtain ⟨hon1, hst1, hk1⟩ := P.spill hwf hm1 h0rsp h0w (by decide)
    refine jerr hpl hS hbaby H.pre.on hon1 hst1 hk1 n2_leaves.1 n2_leaves.2 jN2r n2r_leaves hpc1
      (f := .notAGPower (fJ s0 oc od of)) ?_
    rw [hrun]
    dsimp only
    rw [bind_error (gLogOr_none hf)]
  -- The logarithm `b`: the loop's head.
  have hc' : E4.Deref.none2C.eval env = false := hc.1
  rw [hnone] at hc'
  obtain ⟨b, rfl⟩ : ∃ b, rO = some b := by
    cases rO with
    | none => cases hc'
    | some b => exact ⟨b, rfl⟩
  obtain ⟨hvb, hb⟩ := hv b rfl
  subst hvb
  obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 q1mem q1rsp
  have hrun' : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.jump oc od of) =
      .ok (s.mem, { s0.r with pc := pcN, fp := v }, s.ks) := by
    rw [hrun]
    dsimp only
    rw [bind_ok (gLogOr_some hf), hsame.2.1]
    rfl
  -- The counts: the logarithms keep the `Mem`'s cells and counts.
  have hy := (Prod.mk.inj ((E4.Deref.gLogBelow_eq _ _ _).symm.trans hd)).2.symm
  have hz := (Prod.mk.inj ((E4.Deref.gLogBelow_eq _ _ _).symm.trans hf)).2.symm
  have hcnt : s.mem.counts = (xJ s0 oc od of).counts ∧ s.mem.cells = (xJ s0 oc od of).cells := by
    rw [hz, hy]; exact ⟨rfl, rfl⟩
  obtain ⟨hle', hc3⟩ := counts_read3 hop.cnt.1 (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)
  have hc3' : (xJ s0 oc od of).counts ≤ s0.mem.counts + 3 := hc3
  have hsteps : (Sym.bin .add .W64 (.load 0 1240 8) (.lit 1)).eval env =
      BitVec.ofNat 64 (s0.r.steps + 1) := by
    show BinOp.apply .add .W64 (env.load 0 1240 8) (BitVec.ofNat 64 1) = _
    rw [show env.load 0 1240 8 = _ from E3.slot_load (o := 1232) P.steps]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hrdi : (Sym.un .trunc .W32 (.reg .rbx)).eval env = BitVec.ofNat 64 pcN :=
    trunc32_eval (by
      rw [show env.regs .rbx = reg st.data .rbx from rfl, hrbx, E1.toNat_ofNat_lt (by omega)]
      omega)
  have hon2 := (P1.on.withPc pcN).withSteps (s0.r.steps + 1)
  refine .done _ (.inl ⟨P1.keeps, .inr (.inl ⟨_, { s0.r with pc := pcN, fp := v }, hon2,
    P1.step.withR _, hrun', ?_, hsame.2.2, hpc1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by show pcN < 2 ^ 32; omega,
    by show v < 2 ^ 32; rw [hmc] at hb; omega, ?_⟩)⟩)
  · show { { { s.r with fp := v } with pc := pcN } with steps := s0.r.steps + 1 } = _
    rw [hsame.1]
  · exact (hm1.regs .rdi _ h1di).trans hrdi
  · exact (hm1.regs .rdx _ h1dx).trans (E3.slot_load (o := 444)
      (hon.slot (w := (444, 4, c.plan.prog.size - 1)) (by simp [slotWords])))
  · exact (hm1.regs .rcx _ h1cx).trans hsteps
  · exact (hm1.regs .rax _ h1ax).trans (E3.slot_load (o := 992)
      (hon.slot (w := (992, 8, c.ph.nLists)) (by simp [slotWords])))
  · exact (hm1.regs .rbp _ (q1keep .rbp (by simp))).trans hrbp
  · exact (hm1.regs .r14 _ h14).trans (ptr3_eval _ _ _ _)
  · -- `CountsIn`, the step counted.
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · show (s.mem.cells i).count ≤ s.mem.counts
      rw [hcnt.1, hcnt.2]; exact hle' i
    · show s.mem.counts ≤ 30 * (s0.r.steps + 1)
      rw [hcnt.1]
      have := hop.cnt.2.1
      omega
    · show s.r.bytecodeCount i ≤ s0.r.steps + 1
      rw [hsame.1]; exact hop.cnt.2.2.1 i

/-- **`f`'s logarithm** (4098): from the new pc `pcN` in EBX (`d`'s logarithm below the program's
size, the `Mem` `s.mem` past it), `f`'s probe of the g-power index or `GPow::log_miss`, the value at
`92(%rsp)`, to the jump (4141). -/
theorem log_f (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S) (hbaby : BabyBlocksPos) (H : JTk c s0 L m0 oc od of)
    {s : LS} {pcN : Nat} {st : MachineState}
    (P : JSt c s0 L m0 (fJ s0 oc od of).lane.toNat s st.data)
    (hpc : st.pc = Host.addrOf (k + 4098))
    (hsame : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ++ [emitOf c.prog s0.mem s0.r (.jump oc od of)])
    (hd : (xJ s0 oc od of).gLogBelow (dJ s0 oc od) c.plan.prog.size = (some pcN, s.mem))
    (hpcN : pcN < c.plan.prog.size) (hrbx : reg st.data .rbx = BitVec.ofNat 64 pcN) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st := by
  have hon := P.on
  have hco := hon.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  have hmc : maxCells = 268435456 := rfl
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hn : env.load 2 88 8 = BitVec.ofNat 64 co.n := hon.l88
  have hmask : E4.Deref.Modes.maskS.eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [E4.Deref.Modes.maskS_eval (e := co.e) (hn.trans (by rw [hco.pow])), hco.pow]
  set y := (fJ s0 oc od of).lane.toBitVec with hyd
  have hky : kOf y = fJ s0 oc od of := (kOf_eq rfl).symm
  have hfS : ∀ {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64},
      m.dmem = st.data.dmem → fS.eval (c.env m ex ro ret) = y := fun hd' ↦
    (E3.slot_load (o := 128) (by rw [hd']; exact P.f128)).trans (E4.Deref.Modes.lane_ofNat _)
  obtain ⟨hw, ⟨b1mem, b1rsp, b1keep⟩, b1ax, b1cx, b1dx, b1si, b1bp, b1r12⟩ := b_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · exact absurd (show (E4.Deref.boundC fS).eval env = true from hc.1)
      (by rw [boundC_false hco hn hon.l112]; decide)
  obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 b1mem b1rsp
  have hk1bx : reg st1.data .rbx = reg st.data .rbx := hm1.regs _ _ (b1keep .rbx (by simp))
  have hrbp1 : reg st1.data .rbp = c.ma := (hm1.regs _ _ b1bp).trans (ptr2_eval _ _ _ _)
  have hfE : fS.eval env = y := hfS rfl
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := t2_leaves
  obtain ⟨hwL, hL0, hL3, hL3r, hL1w, hL1rsp, hL1fp, hL1ax, hL1bx, hL1bp⟩ := l2_leaves
  refine idx_probe hpl (I := fun m ↦ JSt c s0 L m0 _ s m) (fun P ↦ P.on)
    (fun P hwf hm hmem hrsp ↦ (P.quiet hwf hm hmem hrsp).1)
    (fs := [⟨[(keyC fS, true), (emptyC, false)], jL2.S1, .at 4141⟩]) hwT hwL
    (fun lf hlf ↦ ?_) hT0 ⟨hT2, hT2cx⟩ hL0 ⟨hL3, hL3r⟩ P1 hpc1 (y := y)
    (fun m _ hd' _ ↦ hfS (hd'.trans hd1)) ((hm1.regs .rax _ b1ax).trans hmask)
    ((hm1.regs .rcx _ b1cx).trans hn)
    ((hm1.regs .rdx _ b1dx).trans ((shR_eval hco hn _).trans (by rw [hfE])))
    ((hm1.regs .rsi _ b1si).trans hon.l104)
    ((hm1.regs .r12 _ b1r12).trans ((homeR_eval hco hn _).trans (by rw [hfE])))
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      exact hrbp1.trans (ptr2_eval _ _ _ _).symm) ?_ ?_
  · simp only [List.mem_singleton] at hlf
    subst hlf
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl⟩
  · -- A miss (4133): `GPow::log_miss(g, f, MAX_CELLS)`.
    intro st2 hpc2 P2 hd2 hk2 hfind
    have hlog := gLogBelow_miss (x := s.mem) (bound := maxCells) hfind
    obtain ⟨hwM, mw, mrsp, mrdi, mrsi, mrdx, mbx, hwR, r0w, r0rsp, r0fp, r0ax, r0bx, r0bp⟩ :=
      m2_leaves
    set env2 := c.env st2.data [] [] (Host.addrOf (k + 4139)).toBitVec with henv2
    have hwf2 : env2.WFRo := P2.on.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match env2 sNone st2.data :=
      P2.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl hwM hwf2 ⟨rfl, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have hb2 : env2.regions[2]? = some (c.ma, memBytes) := rfl
    have hrdi : reg st3.data .rdi = c.ma + 48#64 := (hm3.regs .rdi _ mrdi).trans (eval_ptr hb2 48)
    have hrsi : reg st3.data .rsi = y := (hm3.regs .rsi _ mrsi).trans (hfS (hd2.trans hd1))
    have hrdx : (reg st3.data .rdx).toNat = maxCells := by
      rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ mrdx]; rfl
    refine P2.memCall hwf2 hm3 mrsp mw hpc3 ((hlm s.σ s.hm s.mem s.tb c.ma).at _)
      (fun hP ↦ ⟨hP, hrdi, by rw [hrdx]; decide⟩)
      (x' := { s.mem with g := (s.mem.g.logMiss (kOf y) maxCells).2 })
      (ret' := fun _ m' ↦ ProverX64V3Clmul.Hints.OptU32 m' (s.mem.g.logMiss (kOf y) maxCells).1)
      (fun m' hQ ↦ by rw [hrsi, hrdx] at hQ; exact hQ) hbaby (fun st h ↦ .done _ (.inr h))
      fun st4 hpc4 σ' hm' tb' P4 hret hsv ↦ ?_
    set env4 := c.env st4.data [] [] 0 with henv4
    have hwf4 : env4.WFRo := P4.on.env_wf (by simp) (by simp) (by simp)
    have hm4 : Match env4 sNone st4.data :=
      P4.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl hwR hwf4 ⟨trivial, trivial⟩ hpc4 hm4
      ⟨fun st5 ⟨hm5, _, hpc5⟩ ↦ ?_, trivial⟩
    -- The value at `92(%rsp)`: EDX's low 32 bits.
    have hfp := E3.wordAt_of_write hm5 (show env4.regions[0]? = some (c.R - 8#64, frameBytes) from rfl)
      (o := 100) (n := 4) (by decide) r0fp (by
        have := trunc32_lt (env := env4) (.reg .rdx); norm_num at this ⊢; exact this)
    rw [show c.R - 8#64 + BitVec.ofNat 64 100 = c.slot 92 by simpa using (c.slot_add 92 0).symm]
      at hfp
    refine jump_head hpl hS hbaby H (rO := (s.mem.g.logMiss (kOf y) maxCells).1)
      (P4.fpWrite hwf4 hm5 r0rsp r0w hfp) hpc5 hsame hd hpcN (by rw [← hky]; exact hlog) (fun b hb ↦ ⟨?_, logMiss_lt hb⟩) ?_ ?_ ?_
    · have hdx := congrArg BitVec.toNat (hret.2 b hb)
      have hbl : b < 2 ^ 32 := by have := logMiss_lt hb; rw [hmc] at this; omega
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hdx
      show (UnOp.apply .trunc .W32 (env4.regs .rdx)).toNat = b
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
      rw [show env4.regs .rdx = reg st4.data .rdx from rfl]
      omega
    · rw [show reg st5.data .rax = reg st4.data .rax from hm5.regs .rax _ r0ax]; exact hret.1
    · exact (hm5.regs .rbx _ r0bx).trans ((hsv.1 .rbx rfl).trans ((hm3.regs .rbx _ mbx).trans
        ((hk2 .rbx (by simp)).trans (hk1bx.trans hrbx))))
    · exact (hm5.regs .rbp _ r0bp).trans (ptr2_eval _ _ _ _)
  · -- Found (4141): its exponent `e` at `92(%rsp)`, AL its test against `MAX_CELLS`.
    intro lf hlf m ex st' e Pm hdm hkm hwfm hH hexp he32 hfind
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm3, -, hpc3⟩ := hH
    have hlog := gLogBelow_found (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    have hfp := E3.wordAt_of_write hm3 (show (c.env m ex [5] 0).regions[0]? =
      some (c.R - 8#64, frameBytes) from rfl) (o := 100) (n := 4) (by decide) hL1fp
      (by rw [show (Sym.load 5 8 4).eval (c.env m ex [5] 0) = _ from hexp,
        E1.toNat_ofNat_lt (by omega)]; norm_num; omega)
    rw [show c.R - 8#64 + BitVec.ofNat 64 100 = c.slot 92 by simpa using (c.slot_add 92 0).symm,
      show (Sym.load 5 8 4).eval (c.env m ex [5] 0) = _ from hexp, E1.toNat_ofNat_lt (by omega)]
      at hfp
    refine jump_head hpl hS hbaby H (Pm.fpWrite hwfm hm3 hL1rsp hL1w hfp) hpc3 hsame hd hpcN hlog
      (fun b hb ↦ ?_) ?_ ((hm3.regs .rbx _ hL1bx).trans ((hkm .rbx (by simp)).trans
        (hk1bx.trans hrbx))) ((hm3.regs .rbp _ hL1bp).trans ((hkm .rbp (by simp)).trans hrbp1))
    · split at hb
      · cases hb; exact ⟨rfl, by assumption⟩
      · cases hb
    · rw [show reg st'.data .rax = _ from hm3.regs .rax _ hL1ax, smallX_eval hexp he32, hmc]
      by_cases h : e < 268435456 <;> simp only [h, ↓reduceIte, Option.isSome_some,
        Option.isSome_none] <;> rfl

/-- **`d`'s logarithm** (4053): the program's size (the ops slice's length, `16(%rdx)`, RDX the
program), `d`'s probe of the g-power index or `GPow::log_miss`, below the size, to `f`'s (4098);
else `NotAGPower` (7872). -/
theorem log_d (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S) (hbaby : BabyBlocksPos) (H : JTk c s0 L m0 oc od of)
    {s : LS} {st : MachineState} (P : JSt c s0 L m0 (fJ s0 oc od of).lane.toNat s st.data)
    (hpc : st.pc = Host.addrOf (k + 4053))
    (hsame : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ++ [emitOf c.prog s0.mem s0.r (.jump oc od of)])
    (hmem : s.mem = xJ s0 oc od of)
    (hrbp : reg st.data .rbp = BitVec.ofNat 64 (dJ s0 oc od).lane.toNat) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st := by
  have hon := P.on
  have hco := hon.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  have hop := H.op
  have hsh := hon.held.shared
  obtain ⟨hnwP, hrdP⟩ := c.K.shared_prog _ _ _ _ _ hsh
  have hPA := c.K.shared_plan _ _ _ _ _ hsh
  have hfits := hPA.fits
  have hrun := H.run
  -- The program's ops slice: region `5`, read-only.
  set ex : List Region := [(c.ph.program + 8#64, 16)] with hex
  set env := c.env st.data ex [5] 0 with henv
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) (fun j j' e e' hne _ hj hj' ↦ ?_)
    · simp only [hex, List.mem_singleton] at he; subst he
      exact ⟨fun i hi ↦ (hon.held.readsOk _ (hrdP i hi)).2.1, hnwP⟩
    · simp only [hex, List.mem_singleton] at he; subst he
      exact hon.reads_apart hnwP (by simp) hrdP
    · have h1 := (List.getElem?_eq_some_iff.mp hj).1
      have h2 := (List.getElem?_eq_some_iff.mp hj').1
      simp [hex] at h1 h2; omega
  have hb5 : env.base 5 = c.ph.program + 8#64 :=
    Env.base_eq (show (c.fixedRegs ++ ex)[5]? = some _ from rfl)
  have hprog : WordAt st.data.dmem (c.slot 40) 8 c.ph.program.toNat :=
    hon.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords])
  have hm : Match env sProg st.data := by
    refine hon.handler_match (ex := ex) (regs := []) (ws := []) (labs := []) (bd := [])
      (al := [(.load 0 48 8, 5, -8)]) (by simp) (by simp) (by simp) (by simp) fun p hp ↦ ?_
    simp only [List.mem_singleton] at hp
    subst hp
    show env.load 0 48 8 = env.base 5 + BitVec.ofInt 64 (-8)
    rw [show env.load 0 48 8 = _ from E3.slot_load (o := 40) hprog, hb5, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.add_assoc,
      show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  have hsize : env.load 5 8 8 = BitVec.ofNat 64 c.plan.prog.size :=
    E1.load_of_wordAt (by
      rw [hb5, BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 8 = 16#64 by decide]
      exact hPA.opsLen)
  have hn : ∀ {ex' : List Region} {ro : List Nat} {ret : BitVec 64} {m : MachineData}
      {s' : LS}, On c s' L m → (c.env m ex' ro ret).load 2 88 8 =
        BitVec.ofNat 64 (idxOf s'.hm.gh s'.mem.g).n := fun h ↦ h.l88
  have hmask : E4.Deref.Modes.maskS.eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [E4.Deref.Modes.maskS_eval (e := co.e) ((hn hon).trans (by rw [hco.pow])), hco.pow]
  set y := (dJ s0 oc od).lane.toBitVec with hyd
  have hky : kOf y = dJ s0 oc od := (kOf_eq rfl).symm
  have hy : reg st.data .rbp = y := hrbp.trans (E4.Deref.Modes.lane_ofNat _)
  have hyE : (Sym.reg .rbp).eval env = y := hy
  obtain ⟨hwA, ⟨a1mem, a1rsp, a1keep⟩, a1ax, a1cx, a1dx, a1si, a1di, a1r12⟩ := a_leaves
  refine walk_then hpl hwA hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · exact absurd (show (E4.Deref.boundC (.reg .rbp)).eval env = true from hc.1)
      (by rw [boundC_false hco (hn hon) hon.l112]; decide)
  obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 a1mem a1rsp
  have h1bp : reg st1.data .rbp = y := (hm1.regs _ _ (a1keep .rbp (by simp))).trans hy
  have h1dx : reg st1.data .rdx = BitVec.ofNat 64 c.plan.prog.size :=
    (hm1.regs _ _ a1dx).trans hsize
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := t1_leaves
  obtain ⟨hwL, hL0, hL3, hL3r, ⟨hL1q, hL1bx⟩, hL2w, hL2rsp⟩ := l1_leaves
  -- `d` found with exponent `e`: the model's `g_log_below`.
  have hfound : ∀ {e : Nat}, s.mem.g.index.find (kOf y) = some e →
      (xJ s0 oc od of).gLogBelow (dJ s0 oc od) c.plan.prog.size =
        (if e < c.plan.prog.size then some e else none, s.mem) := fun hfind ↦ by
    rw [← hmem, ← hky]; exact gLogBelow_found hfind
  -- No logarithm below the size: `NotAGPower` for `d`.
  have herr : ∀ {s' : LS} {st' : MachineState}, On c s' L st'.data →
      Step c s0 s' [] m0 st'.data → KeepsSlots c m0 st'.data →
      st'.pc = Host.addrOf (k + 7872) → ∀ x' : Mem GPow,
      (xJ s0 oc od of).gLogBelow (dJ s0 oc od) c.plan.prog.size = (none, x') →
      Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st' :=
    fun hon' hst' hk' hpc' _ hlog ↦ jerr hpl hS hbaby H.pre.on hon' hst' hk' n1_leaves.1
      n1_leaves.2 jN1r n1r_leaves hpc' (by rw [hrun, bind_error (gLogOr_none hlog)])
  have hl : ∀ {bd : Nat}, (xJ s0 oc od of).gLogBelow (dJ s0 oc od) bd = s.mem.gLogBelow (kOf y) bd :=
    by intro bd; rw [hmem, hky]
  refine idx_probe hpl (I := fun m ↦ JSt c s0 L m0 _ s m) (fun P ↦ P.on)
    (fun P hwf hm hmem hrsp ↦ (P.quiet hwf hm hmem hrsp).1)
    (fs := [⟨[(ltC, true), (keyC (.reg .rbp), true), (emptyC, false)], jL1.S1, .at 4098⟩,
      ⟨[(ltC, false), (keyC (.reg .rbp), true), (emptyC, false)], jL1.S2, .at 7872⟩]) hwT hwL
    (fun lf hlf ↦ ?_) hT0 ⟨hT2, hT2cx⟩ hL0 ⟨hL3, hL3r⟩ P1 hpc1 (y := y)
    (fun m _ _ hk ↦ (hk .rbp (by simp)).trans h1bp) ((hm1.regs .rax _ a1ax).trans hmask)
    ((hm1.regs .rcx _ a1cx).trans (hn hon))
    ((hm1.regs .rsi _ a1si).trans ((shR_eval hco (hn hon) _).trans (by rw [hyE])))
    ((hm1.regs .rdi _ a1di).trans hon.l104)
    ((hm1.regs .r12 _ a1r12).trans ((homeR_eval hco (hn hon) _).trans (by rw [hyE])))
    (by simp) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  · -- A miss (4090): `GPow::log_miss(g, d, size)`.
    intro st2 hpc2 P2 hd2 hk2 hfind
    have hlog := gLogBelow_miss (x := s.mem) (bound := c.plan.prog.size) hfind
    obtain ⟨hwM, mw, mrsp, mrdi, mrsi, mrdx, hwR, ⟨r0w, r0rsp⟩, ⟨r1mem, r1rsp, -⟩, r1bx⟩ :=
      m1_leaves
    set env2 := c.env st2.data [] [] (Host.addrOf (k + 4095)).toBitVec with henv2
    have hwf2 : env2.WFRo := P2.on.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match env2 sNone st2.data :=
      P2.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl hwM hwf2 ⟨rfl, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have hb2 : env2.regions[2]? = some (c.ma, memBytes) := rfl
    have hrdi : reg st3.data .rdi = c.ma + 48#64 := (hm3.regs .rdi _ mrdi).trans (eval_ptr hb2 48)
    have hrsi : reg st3.data .rsi = y :=
      (hm3.regs .rsi _ mrsi).trans ((hk2 .rbp (by simp)).trans h1bp)
    have hrdx : (reg st3.data .rdx).toNat = c.plan.prog.size := by
      rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ mrdx]
      show (reg st2.data .rdx).toNat = _
      rw [hk2 .rdx (by simp), h1dx, E1.toNat_ofNat_lt (by omega)]
    have hmax := c.K.shared_size _ _ _ _ _ hsh
    refine P2.memCall hwf2 hm3 mrsp mw hpc3 ((hlm s.σ s.hm s.mem s.tb c.ma).at _)
      (fun hP ↦ ⟨hP, hrdi, by rw [hrdx]; omega⟩)
      (x' := { s.mem with g := (s.mem.g.logMiss (kOf y) c.plan.prog.size).2 })
      (ret' := fun _ m' ↦
        ProverX64V3Clmul.Hints.OptU32 m' (s.mem.g.logMiss (kOf y) c.plan.prog.size).1)
      (fun m' hQ ↦ by rw [hrsi, hrdx] at hQ; exact hQ) hbaby (fun st h ↦ .done _ (.inr h))
      fun st4 hpc4 σ' hm' tb' P4 hret hsv ↦ ?_
    set env4 := c.env st4.data [] [] 0 with henv4
    have hwf4 : env4.WFRo := P4.on.env_wf (by simp) (by simp) (by simp)
    have hm4 : Match env4 sNone st4.data :=
      P4.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hnone := none2C_eval (env := env4) hret.1
    refine walk_then hpl hwR hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
      ⟨fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, trivial⟩
    · -- `None`: `NotAGPower`.
      have hc' : E4.Deref.none2C.eval env4 = true := hc.1
      rw [hnone] at hc'
      obtain ⟨hon5, hst5, hk5⟩ := P4.spill hwf4 hm5 r0rsp r0w (by decide)
      exact herr hon5 hst5 hk5 hpc5 _ (by rw [hl, hlog, Option.isNone_iff_eq_none.mp hc'])
    · -- `Some b`: on to `f`'s, EBX `b`.
      have hc' : E4.Deref.none2C.eval env4 = false := hc.1
      rw [hnone] at hc'
      obtain ⟨b, hb⟩ : ∃ b, (s.mem.g.logMiss (kOf y) c.plan.prog.size).1 = some b := by
        cases h1 : (s.mem.g.logMiss (kOf y) c.plan.prog.size).1 with
        | none => rw [h1] at hc'; cases hc'
        | some b => exact ⟨b, rfl⟩
      have hbl : b < c.plan.prog.size := logMiss_lt hb
      have hd : (xJ s0 oc od of).gLogBelow (dJ s0 oc od) c.plan.prog.size =
          (some b, { s.mem with g := (s.mem.g.logMiss (kOf y) c.plan.prog.size).2 }) := by
        rw [hl, hlog, hb]
      have hdxN : (env4.regs .rdx).toNat % 2 ^ 32 = b := by
        have := congrArg BitVec.toNat (hret.2 b hb)
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        rw [show env4.regs .rdx = reg st4.data .rdx from rfl, this]
        omega
      exact log_f hpl hS hlm hbaby H (P4.quiet hwf4 hm5 r1mem r1rsp).1 hpc5 hsame hd hbl
        ((hm5.regs .rbx _ r1bx).trans (trunc32_eval hdxN))
  · -- Found: its exponent `e` below the size (4098) or not (7872).
    intro lf hlf m ex' st' e Pm hdm hkm hwfm hH hexp he32 hfind
    obtain ⟨hm3, hc, hpc3⟩ := hH
    have hlog := hfound hfind
    have hlt := ltC_eval (env := c.env m ex' [5] 0) ((hkm .rdx (by simp)).trans h1dx) (by omega)
      hexp he32
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · have hc' : ltC.eval (c.env m ex' [5] 0) = true := hc.1
      rw [hlt] at hc'
      have h := of_decide_eq_true hc'
      rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hlog
      obtain ⟨hL1mem, hL1rsp, -⟩ := hL1q
      exact log_f hpl hS hlm hbaby H (Pm.quiet hwfm hm3 hL1mem hL1rsp).1 hpc3 hsame hlog h
        ((hm3.regs .rbx _ hL1bx).trans hexp)
    · have hc' : ltC.eval (c.env m ex' [5] 0) = false := hc.1
      rw [hlt] at hc'
      have h := of_decide_eq_false hc'
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hlog
      obtain ⟨hon5, hst5, hk5⟩ := Pm.spill hwfm hm3 hL2rsp hL2w (by decide)
      exact herr hon5 hst5 hk5 hpc3 _ hlog

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
