module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Value

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): the start

From `AtDlogG` at 1465 (`bounded_dlog(x, nbits)` at slot `752`): `w1465` reads its tag (`None`:
`NotAGPower`), stores `n`'s words at slots `112` and `720`, and reads `start_cell`: `None`, the
start `start` (`AtBits`); else its cell's check (past `MAX_CELLS`: `OutOfMemory`), `Mem::get`,
`in_k` and `bounded_dlog(y, 7)` (`start_cell_step`), whose tag `w2625` reads (`None`:
`NotAGPower`; else `AtBits` with the start the result's low `u32`). `start_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame)
open ProverAsm.Model.Execute (RHint Mem maxCells runHint inK)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt sHint sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverX64V3Clmul.Execute.GPowLoop (keeps reg_of_keeps)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

omit [Host] in
/-- `bounded_dlog`'s result in `nbits < 81` bits is the model's. -/
theorem dlog_model {x : K} {nb : Nat} (hn : nb < 81) :
    LeanVM.Prover.Exec.boundedDlog x nb = ProverAsm.Model.Hints.boundedDlog x nb :=
  (ProverAsm.Model.Hints.boundedDlog_eq x hn).symm

omit [Host] in
/-- `bounded_dlog(y, 7)`'s result is below `2^17`. -/
theorem dlog7_lt {y : K} {sv : Nat} (h : LeanVM.Prover.Exec.boundedDlog y 7 = some sv) :
    sv < 2 ^ 17 := by
  have := (ProverAsm.Model.Execute.boundedDlog_sound h).2
  simpa using this

/-- **A `NotAGPower` fault from a leaf that wrote nothing**: its call (`FaultCall`, tag `3`) and
return (`FaultRet`), the loop at `s1` (a `Step` from `m`), to the handler's end. -/
theorem notPow_exit (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 i1 : Nat} {S1 S3 : SState}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : FaultCall S1 (.lit 3))
    (hw2 : run ExecuteMem.code jt [7658] i1 sNone = some [⟨[], S3, .at 7658⟩])
    (h3 : FaultRet S3 [(0, 472, 552)]) (hon0 : On c s L m) {s1 : LS} {d : MachineData}
    (hon : On c s1 L d) (hstep : Step c s s1 [] m d) (kl : KeepsLocals c true m d)
    (hsame : s1.ks = s.ks ∧ s1.es = s.es) {st : MachineState} (hd : st.data.dmem = d.dmem)
    (hr : rspOf st.data = rspOf d) (hdf : st.data.df = d.df) (hpc : st.pc = Host.addrOf (k + i0))
    {f : ProverAsm.Model.Execute.Fault} (htf : 3 = SegWalk.faultTag f := by rfl) :
    Eventually (step1 Host.exe) (EndAt c k s L m (.error f)) st := by
  have hon1 : On c s1 L st.data := hon.congr hd hr hdf
  have hprog : WordAt st.data.dmem (c.slot 40) 8 c.ph.program.toNat :=
    hon1.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact (BitsBase.fault_exit_at (tv := .lit 3) (ft := 3) hpl hE hbaby hw1
    (by unfold FaultCall at h1; exact h1) hon1 hpc (fun _ ↦ rfl) (by decide) (by decide) hprog
    (.inl rfl) hw2 (by unfold FaultRet at h3; exact h3)).mono fun st' hf ↦
      EndAt.of_fault hon0 hon hstep kl hsame hf hd.symm hr.symm htf

#guard_axioms dlog_model
#guard_axioms dlog7_lt
#guard_axioms notPow_exit

omit [Host] in
/-- The model's runs past the value's logarithm `nv`, the start `sv` or its error. -/
theorem runHint_start {T : Type} [ProverAsm.Model.Execute.GPowTable T] {x : Mem T} {r : ProverAsm.Model.Execute.Run}
    {value nbits ndigits digitBits start : Nat} {dst : Exec.BitsDest} {startCell : Option Nat}
    {sid : Nat} {xv : K} {nv : Nat} (hlt : r.fp + value < maxCells)
    (hx : inK (x.word (r.fp + value)) = .ok xv)
    (hN : LeanVM.Prover.Exec.boundedDlog xv nbits = some nv) {f : ProverAsm.Model.Execute.Fault}
    (hs : E2.digitStart x r.fp start startCell = .error f) :
    runHint x r (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid =
      (Except.error f).map (·, r) := by
  rw [E2.runHint_digitDecomposeExp]
  simp only [hlt, ↓reduceIte, hx, hN, hs]
  rfl

/-- **The start's cell's logarithm** (from 1487, the cell `fp + c` below `MAX_CELLS` in RAX):
`Mem::get`, `in_k`, `bounded_dlog(y, 7)` and its tag (2625): `HintPost` on `NotInK`,
`NotAGPower` or a stop, or `AtBits` with the start `y`'s logarithm. -/
theorem cell_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {Sd : Nat} (hSd : Sd + dlogFrame = c.S) (hD : DlogSpec c.rt Sd)
    {value : Nat} {dst : Exec.BitsDest} {nbits ndigits digitBits start cc : Nat}
    (H : HintPre c s L i n hp sp (.digitDecomposeExp value dst nbits ndigits digitBits start
      (some cc)) sid m)
    (hlt : s.r.fp + value < maxCells) {x : K} (hx : inK (s.mem.word (s.r.fp + value)) = .ok x)
    {nv : Nat} (hN : LeanVM.Prover.Exec.boundedDlog x nbits = some nv) {s1 : LS}
    (hs1 : s1.mem = s.mem) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1487))
    (hI : HintInv c s L m (hintAt hp i) s1 st.data) (hr14 : reg st.data .r14 = hintAt hp i)
    (hrbp : reg st.data .rbp = c.ma) (hrax : reg st.data .rax = BitVec.ofNat 64 (s.r.fp + cc))
    (hclt : s.r.fp + cc < maxCells) (h112 : WordAt st.data.dmem (c.slot 112) 8 (nv % 2 ^ 64))
    (h720 : WordAt st.data.dmem (c.slot 720) 8 (nv / 2 ^ 64)) :
    Eventually (step1 Host.exe) (fun st' ↦
      HintPost c k s L (.digitDecomposeExp value dst nbits ndigits digitBits start (some cc)) sid
        m st' ∨
      ∃ sv, E2.digitStart s.mem s.r.fp start (some cc) = .ok sv ∧ sv < 2 ^ 32 ∧
        AtBits c k s L m (hintAt hp i) nv sv st') st := by
  obtain ⟨hon, hstep, kl, hr, hsame, w96⟩ := id hI
  have hnw := hon.frame_noWrap
  have hhint : (Mapped st.data.dmem (hintAt hp i) 40 ∧ NoWrap (hintAt hp i) 40) ∧
      ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 :=
    H.ex_ok hstep hon _ List.mem_cons_self
  have hA : E2.AtCellAt k 1487 1477 st.data (s.r.fp + cc) st :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hrax, .inl ⟨hpc, hclt⟩⟩
  have hrunE : ∀ {f}, E2.digitStart s.mem s.r.fp start (some cc) = .error f →
      runHint s.mem s.r (.digitDecomposeExp value dst nbits ndigits digitBits start (some cc)) sid
        = (Except.error f).map (·, s.r) := runHint_start hlt hx hN
  refine (E2.get_word' hpl get2_walks hon hr14 hrbp hhint hA hpc hclt).bind fun st2 h2 ↦ ?_
  rcases h2 with hstop | ⟨hpc2, hd2, hrsp2, hdf2, hrbp2, hr142, hwE, hok⟩
  · exact .done _ (.inl (.inr hstop))
  have hon2 : On c s1 L st2.data := hon.congr hd2 hrsp2 hdf2
  have hst2 : Step c s s1 [] m st2.data := Step.trans H.on hon hstep (Step.of_fixed hon
    (fun p hp ↦ by rw [hd2]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd2])
    (fun _ hp ↦ hp.elim))
  have kl2 : KeepsLocals c true m st2.data := fun p hp ↦ by rw [hd2]; exact kl p hp
  rw [hs1] at hwE
  refine (dlog_call hpl hE hbaby hSd hD dlog2_walk H.on hpc2 hon2 hst2 kl2 ⟨hsame.1, hsame.2.1⟩
    (hr142.trans hr14) (hrbp2.trans hrbp) (by rw [hd2]; exact hhint) (by rw [hd2]; exact hwE)
    (by rw [hd2]; exact hok) (nb := 7) (fun _ ↦ rfl) (by decide)).bind fun st3 h3 ↦ ?_
  rcases h3 with hstop | ⟨hik, hend⟩ | ⟨y, hy, hA3⟩
  · exact .done _ (.inl (.inr hstop))
  · refine .done _ (.inl (hend.post (hrunE ?_)))
    rw [E2.digitStart_some]
    simp only [hclt, ↓reduceIte, hik]
  obtain ⟨hpc3, σ', tb', hon3, hstep3, kl3, hdo, hr143, hrbp3, hfr3⟩ := hA3
  set env := c.env st3.data (hintEx hp i) [5] 0 with henv
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon3.env_wf_ro (H.ex_ok hstep3 hon3)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env sHint st3.data := by
    refine hon3.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hr143.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hnone := noneC_eval (tag_load (ex := hintEx hp i) (ro := [5]) (ret := 0) hdo)
  rw [← dlog_model (by decide)] at hnone hdo
  obtain ⟨hm0, hrsp0, hm1, hrsp1, hbx1, hr141, hbp1⟩ := w2625_leaf
  -- The slots past the second `bounded_dlog`.
  have k3 : ∀ {o w : Nat}, o + 8 ≤ 752 → WordAt st.data.dmem (c.slot o) 8 w →
      WordAt st3.data.dmem (c.slot o) 8 w := fun ho hw ↦
    word_off752 hnw (by have : frameBytes = 2696 := rfl; omega) (by decide) (.inl ho) hfr3
      (by rw [hd2]; exact hw)
  refine walk_then hpl w2625 hwf ⟨trivial, trivial, trivial⟩ hpc3 hm
    ⟨fun st4 ⟨hm4, ⟨hc4, _⟩, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, ⟨hc4, _⟩, hpc4⟩ ↦ ?_, trivial⟩
  · -- `None`: `NotAGPower`.
    have h' : noneC.eval env = true := hc4
    rw [hnone] at h'
    have hn : LeanVM.Prover.Exec.boundedDlog y 7 = none := by simpa using h'
    obtain ⟨hd4, hr4, hdf4, -⟩ := hon3.leaf_quiet hwf hm4 hm0 hrsp0
    refine (notPow_exit (f := .notAGPower y) hpl hE hbaby w7629 notPow2_leaf w7640 notPow2Ret_leaf
      H.on hon3 hstep3 kl3 ⟨hsame.1, hsame.2.1⟩ hd4 hr4 hdf4 hpc4).mono fun st' h' ↦ .inl (h'.post (hrunE ?_))
    rw [E2.digitStart_some]
    simp only [hclt, ↓reduceIte, hy, hn]
  · -- `Some sv`: the start.
    have h' : noneC.eval env = false := hc4
    rw [hnone] at h'
    obtain ⟨sv, hsv⟩ : ∃ sv, LeanVM.Prover.Exec.boundedDlog y 7 = some sv :=
      Option.isSome_iff_exists.mp (by simpa using h')
    have hsv17 := dlog7_lt hsv
    obtain ⟨-, hlo, -⟩ := some_words hdo hsv
    have hlo4 := (WordAt.split (p := 4) (q := 4) hlo).1
    rw [show sv % 2 ^ 64 % 256 ^ 4 = sv by omega] at hlo4
    obtain ⟨hd4, hr4, hdf4, hon4⟩ := hon3.leaf_quiet hwf hm4 hm1 hrsp1
    refine .done _ (.inr ⟨sv, ?_, by omega, hpc4, { s1 with σ := σ', tb := tb' }, hs1,
      ⟨hon4, Step.trans H.on hon3 hstep3 (Step.of_fixed hon3 (fun p hp ↦ by rw [hd4]; exact hp)
        (W := fun _ ↦ False) (fun p _ ↦ by rw [hd4]) (fun _ hp ↦ hp.elim)),
        fun p hp ↦ by rw [hd4]; exact kl3 p hp, hr, hsame, by rw [hd4]; exact k3 (by decide) w96⟩,
      (hm4.regs .r14 _ hr141).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)),
      (hm4.regs .rbp _ hbp1).trans hrbp3,
      (hm4.regs .rbx _ hbx1).trans (E3.slot_load (o := 768) hlo4),
      by rw [hd4]; exact k3 (by decide) h112, by rw [hd4]; exact k3 (by decide) h720⟩)
    rw [E2.digitStart_some]
    simp only [hclt, ↓reduceIte, hy, hsv]

#guard_axioms runHint_start
#guard_axioms cell_step

/-- **The start** (from `AtDlogG` at 1465 past the value's `bounded_dlog`): `HintPost` on
`NotAGPower`, the start's errors or a stop, or `AtBits` with `n` and the start `sv`. -/
theorem start_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {Sd : Nat} (hSd : Sd + dlogFrame = c.S) (hD : DlogSpec c.rt Sd)
    {value : Nat} {dst : Exec.BitsDest} {nbits ndigits digitBits start : Nat}
    {startCell : Option Nat}
    (H : HintPre c s L i n hp sp (.digitDecomposeExp value dst nbits ndigits digitBits start
      startCell) sid m)
    (hlt : s.r.fp + value < maxCells) {x : K} (hx : inK (s.mem.word (s.r.fp + value)) = .ok x)
    {d0 : MachineData} (hd0 : d0.dmem = m.dmem) {st : MachineState}
    (hA : AtDlogG c k 1465 s L m s (hintAt hp i) x nbits d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦
      HintPost c k s L (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid
        m st' ∨
      ∃ nv sv, LeanVM.Prover.Exec.boundedDlog x nbits = some nv ∧
        E2.digitStart s.mem s.r.fp start startCell = .ok sv ∧ sv < 2 ^ 32 ∧
        AtBits c k s L m (hintAt hp i) nv sv st') st := by
  obtain ⟨hpc, σ', tb', hon, hstep, kl, hdo, hr14, hrbp, hfr⟩ := hA
  have hF : digitDecomposeExpFields m.dmem (hintAt hp i) value dst nbits ndigits digitBits start
    startCell := H.hint.1
  have hn81 : nbits < 81 := H.wf.1
  have hnw := hon.frame_noWrap
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hsLt : start < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.1; simpa using this
  set env := c.env st.data (hintEx hp i) [5] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (H.ex_ok hstep hon)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env sHint st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hr14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hint : ∀ {o w v : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) w v → o + w ≤ 40 →
      env.load 5 o w = BitVec.ofNat 64 v := fun hw ho ↦
    load_of_wordAt (Env.base_eq hb5) (H.word_kept hstep hon hw ho)
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (IterLocals.keep H.iter kl).2.2.2.2.1
  have hnone := noneC_eval (tag_load (ex := hintEx hp i) (ro := [5]) (ret := 0) hdo)
  rw [← dlog_model hn81] at hnone hdo
  have w96 : WordAt st.data.dmem (c.slot 96) 8 (hintAt hp i).toNat :=
    word_off752 hnw (by decide) (by decide) (.inl (by decide)) hfr (by rw [hd0]; exact H.w96)
  have hrunE : ∀ {f}, E2.digitStart s.mem s.r.fp start startCell = .error f →
      ∀ nv, LeanVM.Prover.Exec.boundedDlog x nbits = some nv →
      runHint s.mem s.r (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid
        = (Except.error f).map (·, s.r) := fun hs _ hN ↦ runHint_start hlt hx hN hs
  obtain ⟨hm0, hrsp0, hS12, hff, hbx1, hax2⟩ := w1465_leaf
  -- `Some n`: the leaves past the tag, `n` at slots `112`, `720`, the loop at `s1`.
  have nleaf : ∀ S ∈ [w1465.S1, w1465.S2], ∀ {st1 : MachineState} {nv : Nat},
      LeanVM.Prover.Exec.boundedDlog x nbits = some nv → Match env S st1.data →
      HintInv c s L m (hintAt hp i) { s with σ := σ', tb := tb' } st1.data ∧
        reg st1.data .r14 = hintAt hp i ∧ reg st1.data .rbp = c.ma ∧
        WordAt st1.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
        WordAt st1.data.dmem (c.slot 720) 8 (nv / 2 ^ 64) := by
    intro S hS st1 nv hsome hm1
    obtain ⟨hww, h120, h728, hrsp, hr14S, hbpS⟩ := hS12 S hS
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    obtain ⟨-, hlo, hhi⟩ := some_words hdo hsome
    refine ⟨⟨hon1, Step.trans H.on hon hstep hst1, kl.trans kl1, rfl, ⟨rfl, rfl, rfl, rfl⟩,
      hon.slot_kept hwf hm1 hww (by simp) (by decide) (by decide) (by simp [nLim]) w96⟩,
      (hm1.regs .r14 _ hr14S).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)),
      (hm1.regs .rbp _ hbpS).trans hrbp, ?_, ?_⟩
    · have := Match.slotWord hm1 hb0 (o := 112) (by decide) h120
      rwa [show (Sym.load 0 776 8).eval env = _ from E3.slot_load (o := 768) hlo,
        E1.toNat_ofNat_lt (Nat.mod_lt _ (by decide))] at this
    · have hnv := (some_words hdo hsome).1
      have := Match.slotWord hm1 hb0 (o := 720) (by decide) h728
      rwa [show (Sym.load 0 784 8).eval env = _ from E3.slot_load (o := 776) hhi,
        E1.toNat_ofNat_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hnv))] at this
  have someOf : ∀ {b : Bool}, noneC.eval env = b → b = false →
      ∃ nv, LeanVM.Prover.Exec.boundedDlog x nbits = some nv := by
    intro b hb hbf
    rw [hnone, hbf] at hb
    exact Option.isSome_iff_exists.mp (by simpa using hb)
  -- `None`: `NotAGPower`.
  have noneLeaf : ∀ st1 : MachineState, Match env w1465.S0 st1.data →
      st1.pc = Host.addrOf (k + 7228) → noneC.eval env = true →
      Eventually (step1 Host.exe) (fun st' ↦ HintPost c k s L
        (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid m st' ∨
        ∃ nv sv, LeanVM.Prover.Exec.boundedDlog x nbits = some nv ∧
          E2.digitStart s.mem s.r.fp start startCell = .ok sv ∧ sv < 2 ^ 32 ∧
          AtBits c k s L m (hintAt hp i) nv sv st') st1 := by
    intro st1 hm1 hpc1 hc
    rw [hnone] at hc
    have hn : LeanVM.Prover.Exec.boundedDlog x nbits = none := by simpa using hc
    obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1 hm0 hrsp0
    refine (notPow_exit (f := .notAGPower x) hpl hE hbaby w7228 notPow_leaf w7239 notPowRet_leaf
      H.on hon hstep kl ⟨rfl, rfl⟩ hd1 hr1 hdf1 hpc1).mono fun st' h' ↦ .inl (h'.post ?_)
    rw [E2.runHint_digitDecomposeExp]
    simp only [hlt, ↓reduceIte, hx, hn]
    rfl
  cases startCell with
  | none =>
    have hopt : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 32) 1 0 := hF.2.2.2.2.2.2
    have hnc := noCellC_eval (hint hopt (by decide)) (by decide)
    refine walk_then hpl w1465 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ noneLeaf st1 hm1 hpc1 hc,
        fun st1 ⟨hm1, ⟨_, hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨_, hnc1, _⟩, _⟩ ↦ ?_,
        fun st1 ⟨_, ⟨_, hnc1, _⟩, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨nv, hsome⟩ := someOf hc rfl
      obtain ⟨hI1, h14, hbp, h112, h720⟩ := nleaf _ (by simp) hsome hm1
      exact .done _ (.inr ⟨nv, start, hsome, rfl, hsLt, hpc1, { s with σ := σ', tb := tb' }, rfl,
        hI1, h14, hbp,
        (hm1.regs .rbx _ hbx1).trans (hint hF.2.2.2.2.1 (by decide)), h112, h720⟩)
    all_goals
      have h' : noCellC.eval env = false := hnc1
      rw [hnc] at h'
      exact absurd h' (by decide)
  | some cc =>
    have hopt : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 32) 1 1 ∧
        WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 32 + 4#64) 4 cc := hF.2.2.2.2.2.2
    have hnc := noCellC_eval (hint hopt.1 (by decide)) (by decide)
    have hcLt : cc < 2 ^ 32 := by have := lt_of_wordAt hopt.2; simpa using this
    have hcc : env.load 5 36 4 = BitVec.ofNat 64 cc :=
      hint (o := 36) (by have := hopt.2; rw [BitVec.add_assoc] at this; exact this) (by decide)
    have hcellE : startCellS.eval env = BitVec.ofNat 64 (s.r.fp + cc) := add_eval hFp hcc
    have hcl := ult_lit_eval (l := 268435456) hcellE (by omega) (by decide)
    refine walk_then hpl w1465 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ noneLeaf st1 hm1 hpc1 hc,
        fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcl1, _, hc, _⟩, hpc1⟩ ↦ ?_,
        fun st1 ⟨hm1, ⟨hcl1, _, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
    · have h' : noCellC.eval env = true := hc
      rw [hnc] at h'
      exact absurd h' (by decide)
    · -- The start's cell below `MAX_CELLS`.
      obtain ⟨nv, hsome⟩ := someOf hc rfl
      have hlt2 : s.r.fp + cc < maxCells := by
        have h' : (SBool.cmp .ult .W64 startCellS (.lit 268435456)).eval env = true := hcl1
        rw [hcl] at h'; unfold maxCells; exact of_decide_eq_true h'
      obtain ⟨hI1, h14, hbp, h112, h720⟩ := nleaf _ (by simp) hsome hm1
      refine (cell_step hpl hE hbaby hSd hD H hlt hx hsome (s1 := { s with σ := σ', tb := tb' }) rfl
        hpc1 hI1 h14 hbp
        ((hm1.regs .rax _ hax2).trans hcellE) hlt2 h112 h720).mono fun st' h' ↦ ?_
      rcases h' with h' | ⟨sv, hs, hsv, hB⟩
      · exact .inl h'
      · exact .inr ⟨nv, sv, hsome, hs, hsv, hB⟩
    · -- The start's cell past `MAX_CELLS`.
      obtain ⟨nv, hsome⟩ := someOf hc rfl
      have hge : maxCells ≤ s.r.fp + cc := by
        have h' : (SBool.cmp .ult .W64 startCellS (.lit 268435456)).eval env = false := hcl1
        rw [hcl] at h'; unfold maxCells; exact Nat.le_of_not_lt (of_decide_eq_false h')
      obtain ⟨hI1, -⟩ := nleaf _ (by simp) hsome hm1
      obtain ⟨hon1, hst1, kl1, -⟩ := hI1
      have hit1 := IterLocals.keep H.iter kl1
      have hrunO : runHint s.mem s.r (.digitDecomposeExp value dst nbits ndigits digitBits start (some cc)) sid =
          .error .outOfMemory := by
        refine (hrunE ?_ nv hsome).trans rfl
        rw [E2.digitStart_some]
        simp only [show ¬ s.r.fp + cc < maxCells by omega, ↓reduceIte]
      refine (oom_exit hpl hE hbaby wErr2 err2_leaf wErr2Ret err2Ret_leaf hon1 hpc1 (by
          show (c.env st1.data [] [] _).load 0 80 8 = _
          rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
            rw [slot_eq c 72]; exact hit1.2.2.2.2.2.1)]
          simp)).mono ?_
      rintro st' (⟨hpc', kl', s', eb, hon', hstep', herr, hfresh, hks, hes⟩ | hstop)
      · refine .inl (.inl ⟨kl1.trans kl', .inr ⟨hpc', s', eb, .outOfMemory, hon',
          Step.trans H.on hon1 hst1 hstep', herr, hfresh, ?_, hks, hes⟩⟩)
        exact hrunO
      · exact .inl (.inr (.of_alloc ⟨_, hrunO⟩ hstop))

#guard_axioms start_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
