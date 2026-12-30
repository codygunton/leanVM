module

public import ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E1.Model
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `CellAddress` handler (x86-64): `HintOk`

`hintOk_cellAddress`: from `HintPre` at the handler's entry (`.LBB484_128`, `jtTarget 0 5 = 779`),
`HintPost`. `cell = fp + cell` past `MAX_CELLS`: `ExecError::new` and the error exit (`oom_exit`);
else `Machine::g_grow(cell)` (`GPow::extend` if `cell`'s stride is not covered, `ext_step`), then
`g^cell` and `ptr = fp + ptr` (`prod_step`): past `MAX_CELLS`, the error exit; else the put of
`g^cell` at `ptr` (`putC`, `put_cell`), back at the hint loop (`ca_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (PutSt PutCellOk)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverAsm.Model.Execute (Mem Fault maxCells runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E ofK)

/-! ## The model -/

/-- **`CellAddress`' result** past `cell`'s check and `g_grow`, the `Mem` `x` covering `K`:
`g^K` put at `fp + p`, or `OutOfMemory` past `MAX_CELLS`. -/
@[expose] public def resOf (x : Mem GPow) (fp p K : Nat) : Except Fault (Mem GPow) :=
  if fp + p < maxCells then x.put (fp + p) (ofK (x.gPow K)) else .error .outOfMemory

theorem bind_pure_map {ε α β : Type} (e : Except ε α) (r : β) :
    (do let a ← e; pure (a, r)) = e.map (·, r) := by
  cases e <;> rfl

theorem if_pos_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem if_neg_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem stride_eq : ProverAsm.Model.Hints.stride = 64 := rfl

theorem covers_iff {t : GPow} {K : Nat} : t.covers K = true ↔ K / 64 < t.strides.size := by
  unfold GPow.covers
  rw [stride_eq]
  exact decide_eq_true_iff

theorem gGrow_of_covers {x : Mem GPow} {K : Nat} (h : x.g.covers K = true) : x.gGrow K = x := by
  show ({ x with g := x.g.growTo K } : Mem GPow) = x
  rw [E4.Deref.Modes.growTo_of_covers h]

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

/-- `cell`'s stride against the strides' count. -/
theorem strideC_eval {K n : Nat} (hk : kS.eval env = BitVec.ofNat 64 K) (hK : K < 2 ^ 32)
    (hn : env.load 2 64 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) :
    strideC.eval env = decide (n ≤ K / 64) := by
  show (!CmpOp.apply .ult .W64 ((Sym.bin .shr .W32 kS (.lit 6)).eval env) (env.load 2 64 8)) = _
  rw [shr6_eval hk hK, hn, ult64 (by omega) hn64]
  by_cases h : n ≤ K / 64
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-- `used ≤ ptr`, `ptr` below `2^32`. -/
theorem growC_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : pS.eval env = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    growC.eval env = decide (used ≤ a) := by
  have ht : (Sym.un .trunc .W32 pS).eval env = BitVec.ofNat 64 a := trunc_eval hc hcl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 pS).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 pS).eval env)) = _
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

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {p o : Nat}

/-- **`g^K`, `ptr`'s check and the put** (from `804`), `K` covered: RBX `K`, R12 `K / 64`, RBP the
`Mem`, R14 the hint; `EndAt` of `resOf`. -/
theorem prod_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.cellAddress p o) sid m) {s1 : LS} {st : MachineState}
    (h : PutSt c true s L m [] m s1 st.data) (hpc : st.pc = Host.addrOf (k + 804)) {K : Nat}
    (hK : K < maxCells) (hcov : s1.mem.g.covers K = true)
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 K) (hr12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64))
    (hrbp : reg st.data .rbp = c.ma) (hr14 : reg st.data .r14 = hintAt hp i) :
    Eventually (step1 Host.exe) (EndAt c k s L m (resOf s1.mem s.r.fp p K)) st := by
  have hK32 : K < 2 ^ 32 := by unfold maxCells at hK; omega
  have hon := h.on
  have Hh := hon.held
  have hc' : K / 64 < s1.mem.g.strides.size := covers_iff.mp hcov
  have hit := IterLocals.keep H.iter h.keeps
  have hiS : ∀ ex ro ret, kLo.eval (c.env st.data ex ro ret) = BitVec.ofNat 64 (K % 64) :=
    fun _ _ _ ↦ E4.Deref.Modes.kLo_eval (show (Sym.reg .rbx).eval _ = _ from hrbx)
  have hex := H.ex_ok h.step hon
  obtain ⟨hwf, hm⟩ := hon.powG_env hit hc' hrbp hr12 (ex := hintEx hp i)
    (rsX := [(.r14, .ptr 7 0)]) (bdX := [alignFactAt 0 104 16, alignFactAt 0 120 16]) 0
    (hiS _ _ _) hex (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hr14.trans ((eval_ptr (show (c.env st.data (E1.powEx s1.hm.gh K ++ hintEx hp i)
        (E1.powRo (hintEx hp i).length) 0).regions[7]? = some (hintAt hp i, 40) from rfl) 0).trans
        (BitVec.add_zero _)).symm)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hon.alignAt (by decide) (by decide)
      · exact hon.alignAt (by decide) (by decide))
  set env := c.env st.data (E1.powEx s1.hm.gh K ++ hintEx hp i) (E1.powRo (hintEx hp i).length) 0
    with henv
  have hy : (E4.Deref.Modes.powS kLo).eval env = (s1.mem.g.pow K).lane.toBitVec :=
    hon.powG_at hc' (hiS _ _ _) (ex := hintEx hp i) (ret := 0)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb7 : env.regions[7]? = some (hintAt hp i, 40) := rfl
  have hF : WordAt m.dmem (hintAt hp i + 4#64) 4 p := H.hint.1.1
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hpLt : p < 2 ^ 32 := by have := lt_of_wordAt hF; simpa using this
  have hP : env.load 7 4 4 = BitVec.ofNat 64 p :=
    WalkMem.load_of_wordAt (o := 4) (Env.base_eq hb7) (H.word_kept h.step hon hF (by decide))
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp := E3.slot_load (o := 48) hit.2.2.2.2.1
  have hpS : pS.eval env = BitVec.ofNat 64 (s.r.fp + p) := E2.FieldLimbs.add_eval hFp hP
  have hlt : ptrC.eval env = decide (s.r.fp + p < maxCells) := by
    rw [ptrC, E2.FieldLimbs.ult_lit_eval hpS (by omega) (by decide)]
    rfl
  have hul : s1.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  obtain ⟨hww, hff, hw0, hw8, hw16, hrsp1, hrbx1, hr141, hww2, hff2, hrsp2⟩ := prod_leaf
  set a := s.r.fp + p with ha
  set v : E := ofK (s1.mem.gPow K) with hvdef
  have e1 : v.c1.lane.toNat = 0 := rfl
  have e2 : v.c2.lane.toNat = 0 := rfl
  have hv0 : (E4.Deref.Modes.powS kLo).eval env = BitVec.ofNat 64 v.c0.lane.toNat := by
    rw [hy]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    rfl
  -- The put, from its lookup or `Mem::grow`'s block.
  have key : ∀ st1 : MachineState, Match env wProd.S0 st1.data → a < maxCells →
      ((st1.pc = Host.addrOf (k + putC.iL) ∧ a < s1.mem.used) ∨
        (st1.pc = Host.addrOf (k + putC.iG) ∧ s1.mem.used ≤ a)) →
      Eventually (step1 Host.exe) (EndAt c k s L m (resOf s1.mem s.r.fp p K)) st1 := by
    rintro ⟨d1, pc1⟩ hm1 haM hi
    have ha32 : a < 2 ^ 32 := by unfold maxCells at haM; omega
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp1 hww hff
    have hv : WordE d1.dmem (c.slot putC.q) v := by
      refine ⟨?_, ?_, ?_⟩
      · have := E2.FieldLimbs.Match.slotWord hm1 hb0 (o := 1024) (by decide) hw0
        rwa [hv0, E1.toNat_ofNat_lt (UInt64.toNat_lt _)] at this
      · have := E2.FieldLimbs.Match.slotWord hm1 hb0 (o := 1032) (by decide) hw8
        rw [show putC.q = 1024 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          E2.BitDecompose.slot_add' c 1024 8, e1]; exact this
      · have := E2.FieldLimbs.Match.slotWord hm1 hb0 (o := 1040) (by decide) hw16
        rw [show putC.q = 1024 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          E2.BitDecompose.slot_add' c 1024 16, e2]; exact this
    have hrbx' : reg d1 .rbx = BitVec.ofNat 64 a := (hm1.regs .rbx _ hrbx1).trans (trunc_eval hpS ha32)
    have hr14' : reg d1 .r14 = BitVec.ofNat 64 v.c0.lane.toNat := (hm1.regs .r14 _ hr141).trans hv0
    have hPS : PutSt c true s L m putC.rs d1 s1 d1 :=
      ⟨h.on0, hon1, Step.trans h.on0 hon h.step hst1, h.keeps.trans kl1, h.same, fun _ _ ↦ rfl,
        fun _ _ _ ↦ rfl⟩
    have hput1 : ∀ {j : Nat}, (j = putC.iL ∧ a < s1.mem.used) ∨
        (j = putC.iG ∧ s1.mem.used ≤ a) →
        Eventually (step1 Host.exe) (E2.PutPost c k true s L m putC d1 s1 a v)
          ⟨d1, Host.addrOf (k + j)⟩ := fun hi' ↦
      E2.put_cell k hpl c hG hC hSp putC true putC_walks.toPutLookWalks s s1 L m d1 hPS a v haM
        hrbx' hrbx' (fun h ↦ absurd h (by decide)) hv hv hr14' (by rw [e1]; rfl) (by rw [e2]; rfl) _
        (hi'.imp_right fun h ↦ ⟨h.1, h.2, putC_walks⟩)
    have hrun : Eventually (step1 Host.exe) (E2.PutPost c k true s L m putC d1 s1 a v)
        ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    have hres : resOf s1.mem s.r.fp p K = s1.mem.put a v := by
      unfold resOf; rw [← ha]; exact if_pos_eq haM
    rw [hres]
    refine hrun.mono fun st2 hpost ↦ ?_
    rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨hpc2, s'', hPS2, hputO, -, -, -⟩
    · exact .inr hstop
    · exact .inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩⟩
    · obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      exact .inl ⟨hPS2.keeps, .inl ⟨hpc2.elim id id, s'', hPS2.on, hPS2.step, hputO, hr2,
        ⟨hks2, hes2, hrh2, hhk2⟩⟩⟩
  have hgrow := growC_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hpS
  refine walk_then hpl wProd hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc2, hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc2, hc1, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `ptr` below `MAX_CELLS`, `used ≤ ptr`: `Mem::grow`'s block.
    have haM : a < maxCells := by
      have h' : ptrC.eval env = true := hc1
      rw [hlt] at h'; exact of_decide_eq_true h'
    have ha32 : a < 2 ^ 32 := by unfold maxCells at haM; omega
    refine key st1 hm1 haM (.inr ⟨hpc1, ?_⟩)
    have h' : growC.eval env = true := hc2
    rw [hgrow ha32] at h'
    exact of_decide_eq_true h'
  · -- `ptr` below `MAX_CELLS`, `ptr < used`: the lookup.
    have haM : a < maxCells := by
      have h' : ptrC.eval env = true := hc1
      rw [hlt] at h'; exact of_decide_eq_true h'
    have ha32 : a < 2 ^ 32 := by unfold maxCells at haM; omega
    refine key st1 hm1 haM (.inl ⟨hpc1, ?_⟩)
    have h' : growC.eval env = false := hc2
    rw [hgrow ha32] at h'
    have := of_decide_eq_false h'
    omega
  · -- `ptr` past `MAX_CELLS`: the spills, `ExecError::new`'s `OutOfMemory`, the error exit.
    have hge : ¬ a < maxCells := by
      have h' : ptrC.eval env = false := hc1
      rw [hlt] at h'; exact of_decide_eq_false h'
    have hres : resOf s1.mem s.r.fp p K = .error .outOfMemory := by
      unfold resOf; rw [← ha]; exact if_neg_eq hge
    rw [hres]
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp2 hww2 hff2
    have hit1 := IterLocals.keep H.iter (h.keeps.trans kl1)
    refine (oom_exit hpl hE babyBlocksPos wErr2 err2_leaf wErr2Ret err2Ret_leaf hon1 hpc1 (by
        show (c.env st1.data [] [] _).load 0 80 8 = _
        rw [WalkMem.load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
          rw [slot_eq c 72]; exact hit1.2.2.2.2.2.1)]
        simp)).mono ?_
    rintro st' (⟨hpc', kl', s', eb, hon', hstep', herr, hfresh, hks, hes⟩ | hstop)
    · exact .inl ⟨(h.keeps.trans kl1).trans kl', .inr ⟨hpc', s', eb, .outOfMemory, hon',
        Step.trans H.on hon1 (Step.trans h.on0 hon h.step hst1) hstep', herr, hfresh, rfl,
        hks.trans h.same.2.1, hes.trans h.same.2.2.1⟩⟩
    · exact .inr (.of_alloc ⟨_, rfl⟩ hstop)

/-- **`cell`'s stride not covered** (from `3107`): `GPow::extend(&mut m.g, K)`, then the bounds
check again (`3112`) to `g^K`. -/
theorem ext_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S)
    (hSp : MemSpreadSpec c.rt c.S) (H : HintPre c s L i n hp sp (.cellAddress p o) sid m)
    {s1 : LS} {st : MachineState} (h : PutSt c true s L m [] m s1 st.data)
    (hpc : st.pc = Host.addrOf (k + 3107)) {K : Nat} (hK : K < maxCells)
    (hnc : s1.mem.g.strides.size ≤ K / 64) (hrbx : reg st.data .rbx = BitVec.ofNat 64 K)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64)) (hr14 : reg st.data .r14 = hintAt hp i) :
    Eventually (step1 Host.exe) (EndAt c k s L m (resOf (s1.mem.gGrow K) s.r.fp p K)) st := by
  obtain ⟨hcw, hrdi, hrsi⟩ := ext_leaf
  refine h.extend hpl (kr := [.r12, .rbx, .r14]) (by decide)
    (fun _ hx ↦ absurd hx List.not_mem_nil) hcw hpc hX hrdi hrsi (K := K)
    (Nat.lt_of_lt_of_le hK ProverAsm.Model.Execute.maxCells_le_maxIndex) hrbx
    (by rw [stride_eq]; exact hnc)
    (fun st hs ↦ .done _ (.inr hs)) fun st2 hpc2 s2 H2 hx hk2 _ ↦ ?_
  obtain ⟨hwf2, hm2⟩ := H2.on.none_match (Host.addrOf (k + 8090)).toBitVec
  obtain ⟨hq, hrbp'⟩ := extRet_leaf
  refine walk_then hpl wExtRet hwf2 ⟨trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E1.ult_dead hc (i := .reg .r12) ((hk2 .r12 (by simp)).trans hr12) H2.on.l64
      (by rw [hx]; exact covers_iff.mp (E1.gGrow_covers _ _))
      (Nat.lt_of_le_of_lt H2.on.held.gp.1.2.2.2 s2.hm.gh.cap.isLt)).elim, trivial⟩
  obtain ⟨H3, hreg3⟩ := H2.quiet hwf2 hm3 hq (fun _ hx ↦ absurd hx List.not_mem_nil)
  rw [← hx]
  exact prod_step hpl hE hG hC hSp H H3 hpc3 hK (by rw [hx]; exact E1.gGrow_covers _ _)
    ((hreg3 .rbx (by simp)).trans ((hk2 .rbx (by simp)).trans hrbx))
    ((hreg3 .r12 (by simp)).trans ((hk2 .r12 (by simp)).trans hr12))
    ((hm3.regs _ _ hrbp').trans (E4.Deref.Modes.ptr2_eval _ _ _ _))
    ((hreg3 .r14 (by simp)).trans ((hk2 .r14 (by simp)).trans hr14))

/-- **`CellAddress`' handler**, from its entry: `EndAt` of the model's `Mem`. -/
theorem ca_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S)
    (hSp : MemSpreadSpec c.rt c.S) (H : HintPre c s L i n hp sp (.cellAddress p o) sid m) :
    Eventually (step1 Host.exe) (EndAt c k s L m
      (if s.r.fp + o < maxCells then resOf (s.mem.gGrow (s.r.fp + o)) s.r.fp p (s.r.fp + o)
        else .error .outOfMemory))
      ⟨m, Host.addrOf (k + 779)⟩ := by
  have hval : WordAt m.dmem (hintAt hp i + 8#64) 4 o := H.hint.1.2
  set env := c.env m (hintEx hp i) [5] (Host.addrOf (k + 8090)).toBitVec with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hb5r : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hb5r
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
  have hVal : env.load 5 8 4 = BitVec.ofNat 64 o := WalkMem.load_of_wordAt (o := 8) hb5 hval
  have hk : kS.eval env = BitVec.ofNat 64 K := E2.FieldLimbs.add_eval hFp hVal
  have hlt : kC.eval env = decide (K < maxCells) := by
    rw [kC, E2.FieldLimbs.ult_lit_eval hk (by omega) (by decide)]
    rfl
  have P0 : PutSt c true s L m [] m s m := E2.PutSt.init H.on
  have hn := H.on.held.gp.1.2.2.2
  have hn64 : s.mem.g.strides.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hn s.hm.gh.cap.isLt
  obtain ⟨hq0, hrbx0, hr120, hrbp0, hr140, hq2⟩ := ent_leaf
  -- The registers at `3107` and `804`.
  have regs : ∀ st1 : MachineState, Match env wEnt.S0 st1.data → K < maxCells →
      reg st1.data .rbx = BitVec.ofNat 64 K ∧ reg st1.data .r12 = BitVec.ofNat 64 (K / 64) ∧
        reg st1.data .rbp = c.ma ∧ reg st1.data .r14 = hintAt hp i := by
    intro st1 hm1 hKlt
    have hK32 : K < 2 ^ 32 := by unfold maxCells at hKlt; omega
    exact ⟨(hm1.regs _ _ hrbx0).trans (trunc_eval hk hK32),
      (hm1.regs _ _ hr120).trans (shr6_eval hk hK32),
      (hm1.regs _ _ hrbp0).trans (E4.Deref.Modes.ptr2_eval _ _ _ _),
      (hm1.regs _ _ hr140).trans ((eval_ptr hb5r 0).trans (BitVec.add_zero _))⟩
  have hsc := strideC_eval (env := env) hk (K := K) (n := s.mem.g.strides.size)
  refine walk_then hpl wEnt hwf ⟨trivial, rfl, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, ⟨hc1, hc2, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, hc', _⟩, _⟩ ↦
      Bool.noConfusion (hc.symm.trans hc'),
      fun st1 ⟨hm1, ⟨hc1, _, hc2, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `cell` below `MAX_CELLS`, its stride not covered: `GPow::extend`.
    have hKlt : K < maxCells := by
      have h' : kC.eval env = true := hc2
      rw [hlt] at h'; exact of_decide_eq_true h'
    have hK32 : K < 2 ^ 32 := by unfold maxCells at hKlt; omega
    have hnc : s.mem.g.strides.size ≤ K / 64 := by
      have h' : strideC.eval env = true := hc1
      rw [hsc hK32 (H.on.l64) hn64] at h'; exact of_decide_eq_true h'
    obtain ⟨hrbx, hr12, -, hr14⟩ := regs st1 hm1 hKlt
    obtain ⟨P1, -⟩ := P0.quiet hwf hm1 hq0 (fun _ hx ↦ hx)
    simp only [hKlt, ↓reduceIte]
    exact ext_step hpl hE hX hG hC hSp H P1 hpc1 hKlt hnc hrbx hr12 hr14
  · -- `cell` below `MAX_CELLS`, covered: `g^K`.
    have hKlt : K < maxCells := by
      have h' : kC.eval env = true := hc2
      rw [hlt] at h'; exact of_decide_eq_true h'
    have hK32 : K < 2 ^ 32 := by unfold maxCells at hKlt; omega
    have hcov : s.mem.g.covers K = true := by
      have h' : strideC.eval env = false := hc1
      rw [hsc hK32 (H.on.l64) hn64] at h'
      exact covers_iff.mpr (by have := of_decide_eq_false h'; omega)
    obtain ⟨hrbx, hr12, hrbp, hr14⟩ := regs st1 hm1 hKlt
    obtain ⟨P1, -⟩ := P0.quiet hwf hm1 hq0 (fun _ hx ↦ hx)
    simp only [hKlt, ↓reduceIte, gGrow_of_covers hcov]
    exact prod_step hpl hE hG hC hSp H P1 hpc1 hKlt hcov hrbx hr12 hrbp hr14
  · -- `cell` past `MAX_CELLS`: `ExecError::new`'s `OutOfMemory`, the error exit.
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

/-- **`CellAddress`' handler** (`RHint`'s tag `5`), given the callees' contracts. -/
public theorem hintOk_cellAddress [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hX : MemExtendSpec rt S) (hG : MemGrowSpec rt S)
    (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S) : HintOk K rt S 5 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hrt hS
  obtain ⟨p, o, rfl⟩ : ∃ p o, h = .cellAddress p o := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, rfl⟩
  have hrun : runHint s.mem s.r (.cellAddress p o) sid =
      (if s.r.fp + o < maxCells then resOf (s.mem.gGrow (s.r.fp + o)) s.r.fp p (s.r.fp + o)
        else .error .outOfMemory).map (·, s.r) := by
    rw [E1.cellAddress_step]
    unfold resOf
    by_cases hA : s.r.fp + o < maxCells <;> by_cases hB : s.r.fp + p < maxCells <;>
      simp only [hA, hB, ↓reduceIte]
    all_goals first | exact bind_pure_map _ _ | rfl
  exact (ca_step hpl hE hX hG hC hSp H).mono fun st h' ↦ h'.post hrun

#guard_axioms hintOk_cellAddress

end ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress
