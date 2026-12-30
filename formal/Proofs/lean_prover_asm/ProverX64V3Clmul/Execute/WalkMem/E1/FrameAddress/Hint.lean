module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E1.Model
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `FrameAddress` handler (x86-64): `HintOk`

`hintOk_frameAddress`: from `HintPre` at the handler's entry (`.LBB484_50`, `jtTarget 0 0 = 374`),
`HintPost`. `K = fp + offset` past `MAX_CELLS`: `ExecError::new` and the error exit (`oom_exit`);
else `Machine::g_note(K)`: `K`'s stride covered (`GPow::extend` first if not, `ext_step`), then
`g^K` (`prod_step`) and `GPow::note`'s probe (`E1.note_step`), back at the hint loop with the `Mem`
`gNote K` (`frameAddress_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (PutSt)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Hints.FindProof (homeOf)
open ProverAsm.Model.Execute (Mem Fault maxCells runHint)
open ProverAsm.Model.Hints (GPow)

/-! ## Arithmetic -/

section
variable [Kraken.Labels] {env : Env}

/-- `K >> 6` in 32 bits, `K` below `2^32`. -/
theorem shr6_eval {e : Sym} {K : Nat} (h : e.eval env = BitVec.ofNat 64 K) (hK : K < 2 ^ 32) :
    (Sym.bin .shr .W32 e (.lit 6)).eval env = BitVec.ofNat 64 (K / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hs : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := by decide
  show ((((e.eval env).setWidth 32).ushiftRight
    (shiftCount .W32 (BitVec.ofNat 64 6))).setWidth 64).toNat = _
  rw [h, hs]
  simp only [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- `K`'s stride against the strides' count. -/
theorem strideC_eval {K n : Nat} (hk : kS.eval env = BitVec.ofNat 64 K) (hK : K < 2 ^ 32)
    (hn : env.load 2 64 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) :
    strideC.eval env = decide (n ≤ K / 64) := by
  show (!CmpOp.apply .ult .W64 ((Sym.bin .shr .W32 kS (.lit 6)).eval env) (env.load 2 64 8)) = _
  rw [shr6_eval hk hK, hn, ult64 (by omega) hn64]
  by_cases h : n ≤ K / 64
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

end

/-! ## The model -/

theorem stride_eq : ProverAsm.Model.Hints.stride = 64 := rfl

theorem covers_iff {t : GPow} {K : Nat} : t.covers K = true ↔ K / 64 < t.strides.size := by
  unfold GPow.covers
  rw [stride_eq]
  exact decide_eq_true_iff

theorem maxCells_lt : maxCells < ProverAsm.Model.Hints.maxIndex := by
  show 2 ^ 28 < 2 ^ 30
  decide

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {o : Nat}

/-- **The probe and its end** (from `427`), `g^K` at the tag test: `EndAt` of `gNote K`. -/
theorem note_end (hpl : Placed ExecuteMem.code k) (hN : MemNoteSpec c.rt c.S) {s1 : LS}
    {st : MachineState} (h : PutSt c true s L m [] m s1 st.data)
    (hpc : st.pc = Host.addrOf (k + 427)) {K : Nat} (hK : K < maxCells)
    (hT : E1.TagAt noteF c s1.hm.gh s1.mem.g K st.data) (hcov : s1.mem.g.covers K = true)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 K) :
    Eventually (step1 Host.exe) (EndAt c k s L m (.ok (s1.mem.gNote K))) st := by
  have hK32 : K < 2 ^ 32 := by unfold maxCells at hK; omega
  refine E1.note_step hpl noteF_walks h (fun _ hx ↦ absurd hx List.not_mem_nil) hpc hT hcov
    (Nat.lt_trans hK maxCells_lt) (fun {m'} {_ _ _} _ hk ↦ ?_) hN (fun st hs ↦ .done _ (.inr hs))
    fun st' hpc' s' H' hx _ ↦ .done _ (H'.endAt hpc' (by rw [hx]))
  show (reg m' .rdx).setWidth 32 = _
  rw [hk .rdx (by simp [noteF, kp]), hrdx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **`g^K` and its home slot** (from `399`), `K` covered: R15 `K / 64`, EDX `K`, RBP the `Mem`;
`EndAt` of `gNote K`. -/
theorem prod_step (hpl : Placed ExecuteMem.code k) (hN : MemNoteSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.frameAddress o) sid m) {s1 : LS} {st : MachineState}
    (h : PutSt c true s L m [] m s1 st.data) (hpc : st.pc = Host.addrOf (k + 399)) {K : Nat}
    (hK : K < maxCells) (hcov : s1.mem.g.covers K = true)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 K) (hr15 : reg st.data .r15 = BitVec.ofNat 64 (K / 64))
    (hrbp : reg st.data .rbp = c.ma) :
    Eventually (step1 Host.exe) (EndAt c k s L m (.ok (s1.mem.gNote K))) st := by
  have hK32 : K < 2 ^ 32 := by unfold maxCells at hK; omega
  have hon := h.on
  have hco := hon.held.co
  have hc' : K / 64 < s1.mem.g.strides.size := covers_iff.mp hcov
  have hit := IterLocals.keep H.iter h.keeps
  have hiS : ∀ ex ro ret, kLo.eval (c.env st.data ex ro ret) = BitVec.ofNat 64 (K % 64) :=
    fun _ _ _ ↦ E4.Deref.Modes.kLo_eval (trunc_eval (show (Sym.reg .rdx).eval _ = _ from hrdx) hK32)
  obtain ⟨hwf, hm⟩ := hon.powG_env hit hc' hrbp hr15 (ex := []) (rsX := []) (bdX := [])
    (Host.addrOf (k + 8290)).toBitVec (hiS _ _ _) (by simp) (by simp) (by simp)
  set env := c.env st.data (E1.powEx s1.hm.gh K ++ []) (E1.powRo ([] : List Region).length)
    (Host.addrOf (k + 8290)).toBitVec
  have hy := hon.powG_at hc' (hiS _ _ _) (ex := []) (ret := (Host.addrOf (k + 8290)).toBitVec)
  have hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ (E4.Deref.idxOf s1.hm.gh s1.mem.g).e) := by
    rw [hon.l88, ← hco.pow]; rfl
  have he := hco.e_lt
  have hnle := hco.n_le
  have hhl := hco.home_lt (s1.mem.g.pow K).lane.toBitVec
  obtain ⟨hq, hrax, hr8, hr15', hrcx, hrsi, hrdi, hrbp'⟩ := prod_leaf
  refine walk_then hpl wProd hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E4.Deref.Modes.home_dead hc he hn (by rw [hon.l112, ← hco.pow]; rfl)).elim,
      fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨H1, hreg1⟩ := h.quiet hwf hm1 hq (fun _ hx ↦ absurd hx List.not_mem_nil)
  refine note_end hpl hN H1 hpc1 hK ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hcov
    ((hreg1 .rdx (by simp [kp])).trans hrdx)
  · exact (hm1.regs _ _ hrax).trans hy
  · rw [show reg st1.data .rcx = _ from hm1.regs _ _ hrcx, E4.Deref.Modes.maskS_eval hn, ← hco.pow]
  · show reg st1.data .rdi = _
    exact (hm1.regs _ _ hrdi).trans hon.l88
  · show reg st1.data .r15 = _
    rw [show reg st1.data .r15 = _ from hm1.regs _ _ hr15']
    apply BitVec.eq_of_toNat_eq
    rw [E4.Deref.Modes.homeS_eval he hn, hy, ← hco.home_eq, E1.toNat_ofNat_lt (by omega)]
  · show reg st1.data .r8 = _
    rw [show reg st1.data .r8 = _ from hm1.regs _ _ hr8, E4.Deref.Modes.tagShS_eval he hn, hy]
  · show reg st1.data .rsi = _
    exact (hm1.regs _ _ hrsi).trans hon.l104
  · show reg st1.data .rbp = _
    exact (hm1.regs _ _ hrbp').trans (E4.Deref.Modes.ptr2_eval _ _ _ _)

/-- **`K`'s stride not covered** (from `3095`): `GPow::extend(&mut m.g, K)`, then the bounds check
again (`3101`) to `g^K`. -/
theorem ext_step (hpl : Placed ExecuteMem.code k) (hX : MemExtendSpec c.rt c.S)
    (hN : MemNoteSpec c.rt c.S) (H : HintPre c s L i n hp sp (.frameAddress o) sid m) {s1 : LS}
    {st : MachineState} (h : PutSt c true s L m [] m s1 st.data)
    (hpc : st.pc = Host.addrOf (k + 3095)) {K : Nat} (hK : K < maxCells)
    (hnc : s1.mem.g.strides.size ≤ K / 64) (hrdx : reg st.data .rdx = BitVec.ofNat 64 K)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 (K / 64)) :
    Eventually (step1 Host.exe) (EndAt c k s L m (.ok (s1.mem.gNote K))) st := by
  obtain ⟨hcw, hrdi, hrsi, hrbx⟩ := ext_leaf
  refine h.extend hpl (kr := [.r15]) (by decide) (fun _ hx ↦ absurd hx List.not_mem_nil) hcw hpc hX
    hrdi hrsi (K := K) (Nat.lt_of_lt_of_le hK ProverAsm.Model.Execute.maxCells_le_maxIndex) hrdx
    (by rw [stride_eq]; exact hnc)
    (fun st hs ↦ .done _ (.inr hs)) fun st2 hpc2 s2 H2 hx hk2 hsv ↦ ?_
  have hbx : reg st2.data .rbx = BitVec.ofNat 64 K := (hsv .rbx _ rfl hrbx).trans hrdx
  have h15 : reg st2.data .r15 = BitVec.ofNat 64 (K / 64) := (hk2 .r15 (by simp)).trans hr15
  obtain ⟨hwf2, hm2⟩ := H2.on.none_match (Host.addrOf (k + 8290)).toBitVec
  obtain ⟨hq, hrdx', hrbp'⟩ := extRet_leaf
  refine walk_then hpl wExtRet hwf2 ⟨trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E1.ult_dead hc (i := .reg .r15) h15 H2.on.l64
      (by rw [hx]; exact covers_iff.mp (E1.gGrow_covers _ _))
      (Nat.lt_of_le_of_lt H2.on.held.gp.1.2.2.2 s2.hm.gh.cap.isLt)).elim, trivial⟩
  obtain ⟨H3, hreg3⟩ := H2.quiet hwf2 hm3 hq (fun _ hx ↦ absurd hx List.not_mem_nil)
  have hres := prod_step hpl hN H H3 hpc3 hK (by rw [hx]; exact E1.gGrow_covers _ _)
    ((hm3.regs _ _ hrdx').trans hbx) ((hreg3 .r15 (by simp)).trans h15)
    ((hm3.regs _ _ hrbp').trans (E4.Deref.Modes.ptr2_eval _ _ _ _))
  rwa [hx, E1.gNote_gGrow] at hres

/-- **`FrameAddress`' handler**, from its entry: `EndAt` of the model's `Mem`. -/
theorem fa_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.frameAddress o) sid m) :
    Eventually (step1 Host.exe) (EndAt c k s L m
      (if s.r.fp + o < maxCells then .ok (s.mem.gNote (s.r.fp + o)) else .error .outOfMemory))
      ⟨m, Host.addrOf (k + 374)⟩ := by
  have hval : WordAt m.dmem (hintAt hp i + 4#64) 4 o := H.hint.1
  set env := c.env m (hintEx hp i) [5] (Host.addrOf (k + 8290)).toBitVec with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq (show env.regions[5]? = some _ from rfl)
  have hfpLt : s.r.fp < 2 ^ 32 := by
    have := lt_of_wordAt H.on.held.fp; simpa using this
  have hvLt : o < 2 ^ 32 := by
    have := lt_of_wordAt hval; simpa using this
  set K := s.r.fp + o with hKdef
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    WalkMem.load_of_wordAt (o := 56) hb0 (by
      have e : c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 := by
        simpa using (c.slot_add 48 0).symm
      rw [e]; exact H.iter.2.2.2.2.1)
  have hVal : env.load 5 4 4 = BitVec.ofNat 64 o := WalkMem.load_of_wordAt (o := 4) hb5 hval
  have hk : kS.eval env = BitVec.ofNat 64 K := E2.FieldLimbs.add_eval hFp hVal
  have hlt : kC.eval env = decide (K < maxCells) := by
    rw [kC, E2.FieldLimbs.ult_lit_eval hk (by omega) (by decide)]
    rfl
  have P0 : PutSt c true s L m [] m s m := E2.PutSt.init H.on
  have hn := H.on.held.gp.1.2.2.2
  have hn64 : s.mem.g.strides.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hn s.hm.gh.cap.isLt
  obtain ⟨hq0, hrdx0, hr150, hrbp0, hq2⟩ := ent_leaf
  -- The registers at `3095` and `399`.
  have regs : ∀ st1 : MachineState, Match env wEnt.S0 st1.data → K < maxCells →
      reg st1.data .rdx = BitVec.ofNat 64 K ∧ reg st1.data .r15 = BitVec.ofNat 64 (K / 64) ∧
        reg st1.data .rbp = c.ma := by
    intro st1 hm1 hKlt
    have hK32 : K < 2 ^ 32 := by unfold maxCells at hKlt; omega
    exact ⟨(hm1.regs _ _ hrdx0).trans (trunc_eval hk hK32),
      (hm1.regs _ _ hr150).trans (shr6_eval hk hK32),
      (hm1.regs _ _ hrbp0).trans (E4.Deref.Modes.ptr2_eval _ _ _ _)⟩
  have hsc := strideC_eval (env := env) hk (K := K) (n := s.mem.g.strides.size)
  refine walk_then hpl wEnt hwf ⟨trivial, rfl, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, ⟨hc1, hc2, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, hc', _⟩, _⟩ ↦
      Bool.noConfusion (hc.symm.trans hc'),
      fun st1 ⟨hm1, ⟨hc1, _, hc2, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `K` below `MAX_CELLS`, its stride not covered: `GPow::extend`.
    have hKlt : K < maxCells := by
      have h' : kC.eval env = true := hc2
      rw [hlt] at h'; exact of_decide_eq_true h'
    have hK32 : K < 2 ^ 32 := by unfold maxCells at hKlt; omega
    have hnc : s.mem.g.strides.size ≤ K / 64 := by
      have h' : strideC.eval env = true := hc1
      rw [hsc hK32 (H.on.l64) hn64] at h'; exact of_decide_eq_true h'
    obtain ⟨hrdx, hr15, -⟩ := regs st1 hm1 hKlt
    obtain ⟨P1, -⟩ := P0.quiet hwf hm1 hq0 (fun _ hx ↦ hx)
    simp only [hKlt, ↓reduceIte]
    exact ext_step hpl hX hN H P1 hpc1 hKlt hnc hrdx hr15
  · -- `K` below `MAX_CELLS`, covered: `g^K`.
    have hKlt : K < maxCells := by
      have h' : kC.eval env = true := hc2
      rw [hlt] at h'; exact of_decide_eq_true h'
    have hK32 : K < 2 ^ 32 := by unfold maxCells at hKlt; omega
    have hcov : s.mem.g.covers K = true := by
      have h' : strideC.eval env = false := hc1
      rw [hsc hK32 (H.on.l64) hn64] at h'
      exact covers_iff.mpr (by have := of_decide_eq_false h'; omega)
    obtain ⟨hrdx, hr15, hrbp⟩ := regs st1 hm1 hKlt
    obtain ⟨P1, -⟩ := P0.quiet hwf hm1 hq0 (fun _ hx ↦ hx)
    simp only [hKlt, ↓reduceIte]
    exact prod_step hpl hN H P1 hpc1 hKlt hcov hrdx hr15 hrbp
  · -- `K` past `MAX_CELLS`: `ExecError::new`'s `OutOfMemory`, the error exit.
    have hge : ¬ K < maxCells := by
      have h' : kC.eval env = false := hc1
      rw [hlt] at h'; exact of_decide_eq_false h'
    simp only [hge, ↓reduceIte]
    obtain ⟨P1, -⟩ := P0.quiet hwf hm1 hq2 (fun _ hx ↦ hx)
    have hit1 := IterLocals.keep H.iter P1.keeps
    refine (oom_exit hpl hE babyBlocksPos wErr err_leaf wErrRet errRet_leaf P1.on hpc1 (by
        show (c.env st1.data [] [] _).load 0 80 8 = _
        rw [WalkMem.load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
          rw [slot_eq c 72]; exact hit1.2.2.2.2.2.1)]
        simp)).mono ?_
    rintro st' (⟨hpc', kl', s', eb, hon', hstep', herr, hfresh, hks, hes⟩ | hstop)
    · exact .inl ⟨P1.keeps.trans kl', .inr ⟨hpc', s', eb, .outOfMemory, hon',
        Step.trans H.on P1.on P1.step hstep', herr, hfresh, rfl, hks.trans P1.same.2.1,
        hes.trans P1.same.2.2.1⟩⟩
    · exact .inr (.of_alloc ⟨_, rfl⟩ hstop)

end

/-- **`FrameAddress`' handler** (`RHint`'s tag `0`), given the callees' contracts. -/
public theorem hintOk_frameAddress [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hX : MemExtendSpec rt S) (hN : MemNoteSpec rt S) :
    HintOk K rt S 0 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hrt hS
  obtain ⟨o, rfl⟩ : ∃ o, h = .frameAddress o := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, rfl⟩
  have hrun : runHint s.mem s.r (.frameAddress o) sid =
      (if s.r.fp + o < maxCells then (.ok (s.mem.gNote (s.r.fp + o)) : Except Fault (Mem GPow))
        else .error .outOfMemory).map (·, s.r) := by
    rw [E1.frameAddress_step]
    split <;> rfl
  exact (fa_step hpl hE hX hN H).mono fun st h' ↦ h'.post hrun

#guard_axioms hintOk_frameAddress

end ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress
