module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Execute.WalkMem.HeadStop
public import ProverX64V3Clmul.Execute.WalkMem.HeadErr

/-!
# `walk::<Mem>`'s loop head: the pass's start, and `Pieces.head` (x86-64)

Past the stop tests (182), the head's last stages, each from its walk in `HeadWalks.lean`:

- `head_E` (182): the step limit, `ExecError::new` of `StepLimit` (`head_err`), or the pc, the
  program, the step count and the `Mem`'s pc written (198);
- `head_F` (198): `fp` and the reduction constant written; `at[pc]` zero, the dispatch with no hints
  (`DispSt`), or the pc's list (213);
- `head_G` (213): the list's hints' count, the hint loop's pointers written; no hints (`DispSt`) or
  the first hint's body (`TopSt` 0).

`head_step` chains them with stages A to D (`Head.lean`, `HeadStop.lean`), and `head_piece` is
`Pieces.head`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan HintList walk walkEmits walkHead maxSteps)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

@[expose] public section

/-- The ranges a leaf wrote miss every iteration local. -/
def iterMiss (lim : List (Nat × Nat × Nat)) : Bool :=
  limMiss lim 20 4 && limMiss lim 80 4 && limMiss lim 432 8 && limMiss lim 1232 8 &&
    limMiss lim 48 8 && limMiss lim 72 8 && limMiss lim 128 8 && limMiss lim 136 8

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **The iteration's locals stay** past a leaf whose writes miss them. -/
theorem On.iter_keep {s : LS} {m m' : MachineData} (h : On c s L m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hmiss : iterMiss lim = true) {pc st fp : Nat}
    (hi : IterLocals c pc st fp m.dmem) : IterLocals c pc st fp m'.dmem := by
  simp only [iterMiss, Bool.and_eq_true] at hmiss
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hmiss
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hi
  exact ⟨h.slot_keep hwf hm hw h1 (by decide) (by decide) i1,
    h.slot_keep hwf hm hw h2 (by decide) (by decide) i2,
    h.slot_keep hwf hm hw h3 (by decide) (by decide) i3,
    h.slot_keep hwf hm hw h4 (by decide) (by decide) i4,
    h.slot_keep hwf hm hw h5 (by decide) (by decide) i5,
    h.slot_keep hwf hm hw h6 (by decide) (by decide) i6,
    h.slot_keep hwf hm hw h7 (by decide) (by decide) i7,
    h.slot_keep hwf hm hw h8 (by decide) (by decide) i8⟩

/-- **At `.LBB484_20`** (198): a pass's tests passed; the pc, the program and the step count
written. -/
structure At198 (c : Ctx) (a : Start) (L : Nat) (s : LS) (m : MachineData) : Prop where
  core : PassCore c a L s m
  pass : Pass c a L s
  rcx : reg m .rcx = BitVec.ofNat 64 s.r.pc
  w20 : WordAt m.dmem (c.slot 20) 4 s.r.pc
  w80 : WordAt m.dmem (c.slot 80) 4 s.r.pc
  w432 : WordAt m.dmem (c.slot 432) 8 s.r.pc
  w1232 : WordAt m.dmem (c.slot 1232) 8 s.r.steps
  w72 : WordAt m.dmem (c.slot 72) 8 c.ph.program.toNat

/-- **At the list** (213): the iteration's locals written; RAX the list's offset, RDX the lists. -/
structure At213 (c : Ctx) (a : Start) (L : Nat) (s : LS) (m : MachineData) : Prop where
  core : PassCore c a L s m
  pass : Pass c a L s
  iter : IterLocals c s.r.pc s.r.steps s.r.fp m.dmem
  rax : reg m .rax = BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1))
  rdx : reg m .rdx = c.ph.lists
  some : ∃ l, c.plan.lists s.r.pc = some l

/-! ## Stage G: the list -/

/-- **The list** (213): its hints' count; none, the dispatch (`DispSt`); else the hint loop's
pointers, the first hint's body (`TopSt` 0); or `slice_index_fail`. -/
theorem head_G (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 213)) (A : At213 c a L s st.data) :
    Eventually (step1 Host.exe) (PassGoal k c a L s) st := by
  have H := A.core
  have hon := H.on
  obtain ⟨l, hl⟩ := A.some
  set env := c.env st.data ([atReg c s.r.pc, listReg c (c.ph.atv s.r.pc - 1)] ++ [])
    [5, 6] (Host.addrOf (k + 8008)).toBitVec with henv
  have hwf : env.WFRo := env_at_list_wf H hl A.pass.pcLt (ex' := []) (by simp) (by simp) rfl
  have hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * s.r.pc) := Env.base_eq rfl
  have hb6 : env.base 6 = c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) :=
    Env.base_eq rfl
  obtain ⟨hat0, -, -, hLA, -, eLsI, -, eFirst, eLen, eHp⟩ := at_list_evals H hl A.pass.pcLt hb5 hb6 rfl
  have eLists : (Sym.load 0 1816 8).eval env = c.ph.lists := by
    show env.load 0 (1808 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1808) (n := 8) (v := c.ph.lists.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have eNS : (Sym.load 0 1808 8).eval env = BitVec.ofNat 64 c.ph.nStreams :=
    load_slot' (hon.slotWord (o := 1800) (n := 8) (v := c.ph.nStreams) (by simp [slotWords]))
  have eStr : (Sym.load 0 2128 8).eval env = c.ph.streams := by
    show env.load 0 (2120 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 2120) (n := 8) (v := c.ph.streams.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have hfit := hLA.fits
  have hnS : c.ph.nStreams < 2 ^ 64 := by
    have := lt_of_wordAt (hon.slotWord (o := 1800) (n := 8) (v := c.ph.nStreams) (by simp [slotWords]))
    simpa using this
  have hlen : l.hints.length < 2 ^ 64 := by have := lt_of_wordAt hLA.len; simpa using this
  have hfst : c.ph.lfirst (c.ph.atv s.r.pc - 1) < 2 ^ 64 := by
    have := lt_of_wordAt hLA.firstW; simpa using this
  set first := c.ph.lfirst (c.ph.atv s.r.pc - 1) with hfirst
  have eNsF : nsF.eval env = BitVec.ofNat 64 (c.ph.nStreams - first) := by
    show BinOp.apply .sub .W64 ((Sym.load 0 1808 8).eval env) ((Sym.load 6 16 8).eval env) = _
    rw [eNS, eFirst, sub64 (by omega) hnS]
  have eCnt : cntS.eval env = BitVec.ofNat 64 l.hints.length := by
    have hc : (SBool.cmp .ult .W64 nsF (.load 6 8 8)).eval env = false := by
      show CmpOp.apply .ult .W64 (nsF.eval env) ((Sym.load 6 8 8).eval env) = false
      rw [eNsF, eLen, ult64 (by omega) hlen]
      simp only [decide_eq_false_iff_not]
      omega
    show (if (SBool.cmp .ult .W64 nsF (.load 6 8 8)).eval env then nsF.eval env
      else (Sym.load 6 8 8).eval env) = _
    rw [hc, eLen]
    rfl
  have eAndCnt : (Sym.bin .and .W64 cntS cntS).eval env = BitVec.ofNat 64 l.hints.length := by
    show BinOp.apply .and .W64 (cntS.eval env) (cntS.eval env) = _
    rw [eCnt, and_self64]
  have eSp : spS.eval env = c.ph.streams + BitVec.ofNat 64 (4 * first) := by
    show BinOp.apply .add .W64 ((Sym.load 0 2128 8).eval env)
      (BinOp.apply .mul .W64 ((Sym.load 6 16 8).eval env) (BitVec.ofNat 64 4)) = _
    rw [eStr, eFirst]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [mul4]
  have hm : Match env (handlerS [4, 28] [5, 6] (hdR ++ [(.rax, lsI), (.rdx, .load 0 1816 8)]) []
      [(lsA, 6, 0)]) st.data := by
    refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) fun q hq ↦ ?_
    · rcases List.mem_append.mp hp with hp | hp
      · exact hdR_regs H p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact A.rax.trans eLsI.symm
        · exact A.rdx.trans eLists.symm
    · simp only [List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 ((Sym.load 0 1816 8).eval env) (lsI.eval env) = _
      rw [eLists, eLsI, hb6]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have cF := ult64 hnS hfst
  have cZ := eq64 hlen (show 0 < 2 ^ 64 by decide)
  obtain ⟨m1, r1sp, r1bp, r114, w1, f1⟩ := wG_S1
  obtain ⟨m2, d2, r2sp, r2bp, r214, w2, f2⟩ := wG_S2
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  refine walk_then hpl wG hwf ⟨rfl, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eNS, eFirst, eAndCnt, lit_eval, cF, cZ,
      decide_eq_false_iff_not, decide_eq_true_eq, and_true] at hc
  · -- `slice_index_fail`: dead, the list's range is in the streams
    exfalso; omega
  · -- no hints: the dispatch
    have H' := H.leaf hwf hm' r1sp r1bp r114 w1 f1
    have hnil : l.hints = [] := List.eq_nil_of_length_eq_zero hc.1
    refine .done _ (.inr ⟨(hintsAt_of hl).trans hnil, hpc', s, A.pass, ?_, ⟨rfl, rfl, rfl, rfl⟩,
      H'.on, hon.iter_keep hwf hm' w1 (by decide) A.iter, H'.rbp, H'.acc⟩)
    rw [hintsAt_of hl, hnil]
    rfl
  · -- the first hint's body
    have H' := H.leaf hwf hm' r2sp r2bp r214 w2 f2
    have w1016 := slot_write' (c := c) hm' hr0 (o := 1016) (n := 8) (v := cntS)
      (fun j hj ↦ by rw [m2]; interval_cases j <;> rfl) (by decide) eCnt (by simpa using hlen)
      (by decide)
    have w744 := slot_write' (c := c) hm' hr0 (o := 744) (n := 8) (v := .load 6 0 8)
      (x := (c.ph.lhp (c.ph.atv s.r.pc - 1)).toNat)
      (fun j hj ↦ by rw [m2]; interval_cases j <;> rfl) (by decide)
      (by rw [eHp, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      (by have := (c.ph.lhp (c.ph.atv s.r.pc - 1)).isLt; simpa using this) (by decide)
    have w968 := slot_write' (c := c) hm' hr0 (o := 968) (n := 8) (v := spS)
      (x := (c.ph.streams + BitVec.ofNat 64 (4 * first)).toNat)
      (fun j hj ↦ by rw [m2]; interval_cases j <;> rfl) (by decide)
      (by rw [eSp, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      (by have := (c.ph.streams + BitVec.ofNat 64 (4 * first)).isLt; simpa using this) (by decide)
    exact .done _ (.inl ⟨hpc', s, l, c.ph.lhp (c.ph.atv s.r.pc - 1),
      c.ph.streams + BitVec.ofNat 64 (4 * first), by omega, A.pass, hl, hintsUpTo_zero _ _ _,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨hat0, rfl, rfl⟩, H'.on, hon.iter_keep hwf hm' w2 (by decide) A.iter,
      w1016, w744, w968, by rw [rg hm' d2]; rfl, H'.rbp, H'.acc⟩)

/-! ## Stage F: `at[pc]` again -/

/-- **`at[pc]`** (198): `fp` and the reduction constant written; no list, the dispatch
(`DispSt`); the list (`head_G`); or `panic_bounds_check`. -/
theorem head_F (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 198)) (A : At198 c a L s st.data) :
    Eventually (step1 Host.exe) (PassGoal k c a L s) st := by
  have H := A.core
  have hon := H.on
  have hlt := A.pass.pcLt
  have hPA := c.K.shared_plan _ _ _ _ _ hon.held.shared
  obtain ⟨hatW, hatM⟩ := hPA.atEntry s.r.pc hlt
  obtain ⟨hnwA, hrdA⟩ := c.K.shared_at _ _ _ _ _ hon.held.shared s.r.pc hlt
  have hatv : c.ph.atv s.r.pc < 2 ^ 32 := by have := lt_of_wordAt hatW; simpa using this
  have hnL : c.ph.nLists < 2 ^ 64 := by
    have := lt_of_wordAt (hon.slotWord (o := 992) (n := 8) (v := c.ph.nLists) (by simp [slotWords]))
    simpa using this
  set env := c.env st.data [atReg c s.r.pc] [5] (Host.addrOf (k + 8339)).toBitVec with henv
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) (fun j j' e e' hne _ hj hj' ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he; exact ⟨hatW.1, hnwA⟩
    · simp only [List.mem_singleton] at he; subst he; exact hon.reads_apart hnwA (Nat.succ_pos _) hrdA
    · have h1 := (List.getElem?_eq_some_iff.mp hj).1
      have h2 := (List.getElem?_eq_some_iff.mp hj').1
      simp at h1 h2; omega
  have hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * s.r.pc) := Env.base_eq rfl
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have eAtp : (Sym.load 0 1832 8).eval env = c.ph.atp := by
    show env.load 0 (1824 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1824) (n := 8) (v := c.ph.atp.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have eAt : (Sym.load 5 0 4).eval env = BitVec.ofNat 64 (c.ph.atv s.r.pc) :=
    load_of_wordAt hb5 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hatW)
  have eAnd : (Sym.bin .and .W64 (.load 5 0 4) (.load 5 0 4)).eval env =
      BitVec.ofNat 64 (c.ph.atv s.r.pc) := by
    show BinOp.apply .and .W64 ((Sym.load 5 0 4).eval env) ((Sym.load 5 0 4).eval env) = _
    rw [eAt, and_self64]
  have eSub : 1 ≤ c.ph.atv s.r.pc → (Sym.bin .sub .W64 (.load 5 0 4) (.lit 1)).eval env =
      BitVec.ofNat 64 (c.ph.atv s.r.pc - 1) := fun h1 ↦ by
    show BinOp.apply .sub .W64 ((Sym.load 5 0 4).eval env) (BitVec.ofNat 64 1) = _
    rw [eAt, sub64_one h1 (by omega)]
  have eNL : (Sym.load 0 1000 8).eval env = BitVec.ofNat 64 c.ph.nLists :=
    load_slot' (hon.slotWord (o := 992) (n := 8) (v := c.ph.nLists) (by simp [slotWords]))
  have eFp : (Sym.load 0 100 4).eval env = BitVec.ofNat 64 s.r.fp := load_slot' hon.held.fp
  have eLsI : 1 ≤ c.ph.atv s.r.pc → lsI.eval env = BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) :=
    fun h1 ↦ by
    show BinOp.apply .shl .W64 ((Sym.bin .sub .W64 (.load 5 0 4) (.lit 1)).eval env)
      (BitVec.ofNat 64 5) = _
    rw [eSub h1, shl5]
  have eLists : (Sym.load 0 1816 8).eval env = c.ph.lists := by
    show env.load 0 (1808 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1808) (n := 8) (v := c.ph.lists.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have hm : Match env (handlerS [4] [5] hdR [] [(atB, 5, 0)] [] [al128]) st.data := by
    refine hon.handler_match (by simp) (fun q hq ↦ ?_) (hdR_regs H) (by simp) fun q hq ↦ ?_
    · simp only [List.mem_singleton] at hq
      subst hq
      show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 136) (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq hr0]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact al128_ok hon.align
    · simp only [List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 ((Sym.load 0 1832 8).eval env)
        (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 4)) = _
      rw [eAtp, A.rcx, hb5]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
      rw [mul4]
  have cA := eq64 (show c.ph.atv s.r.pc < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)
  obtain ⟨m0, r0sp, r0bp, r014, w0, f0⟩ := wF_S0
  obtain ⟨m2, a2, d2, r2sp, r2bp, r214, w2, f2⟩ := wF_S2
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  -- The iteration's locals, at both leaves past the writes of `fp` and the constant.
  have iterF : ∀ {S : SState} {m' : MachineData}, Match env S m' →
      S.mem = [⟨0, 144, 8, .lit 0⟩, ⟨0, 136, 8, .lit 27⟩, ⟨0, 56, 8, .load 0 100 4⟩] →
      writesWithin S [(0, 56, 64), (0, 136, 152)] = true →
      IterLocals c s.r.pc s.r.steps s.r.fp m'.dmem := by
    intro S m' hm' hmem hw
    have kp : ∀ {o n v : Nat}, limMiss [(0, 56, 64), (0, 136, 152)] o n = true →
        o + 8 + n ≤ frameBytes → 0 < n → WordAt st.data.dmem (c.slot o) n v →
        WordAt m'.dmem (c.slot o) n v := fun hmiss ho hn hv ↦ hon.slot_keep hwf hm' hw hmiss ho hn hv
    refine ⟨kp (by decide) (by decide) (by decide) A.w20, kp (by decide) (by decide) (by decide) A.w80,
      kp (by decide) (by decide) (by decide) A.w432, kp (by decide) (by decide) (by decide) A.w1232,
      slot_write' (c := c) hm' hr0 (o := 48) (n := 8) (v := .load 0 100 4)
        (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide) eFp
        (by have := u32_of_cell H.fpLt; omega) (by decide),
      kp (by decide) (by decide) (by decide) A.w72,
      slot_write' (c := c) hm' hr0 (o := 128) (n := 8) (v := .lit 27)
        (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide) (lit_eval _ _) (by decide)
        (by decide),
      slot_write' (c := c) hm' hr0 (o := 136) (n := 8) (v := .lit 0)
        (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide) (lit_eval _ _) (by decide)
        (by decide)⟩
  refine walk_then hpl wF hwf ⟨trivial, rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eAnd, lit_eval, cA, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false', and_true] at hc
  · -- no list: the dispatch
    have H' := H.leaf hwf hm' r0sp r0bp r014 w0 f0
    have hnone : c.plan.lists s.r.pc = none := by
      cases hl : c.plan.lists s.r.pc with
      | none => rfl
      | some l => rw [hl] at hatM; omega
    refine .done _ (.inr ⟨by simp only [Plan.hintsAt, hnone], hpc', s, A.pass, ?_, ⟨rfl, rfl, rfl, rfl⟩,
      H'.on, iterF hm' m0 w0, H'.rbp, H'.acc⟩)
    simp only [Plan.hintsAt, hnone]
    rfl
  · -- `panic_bounds_check`: dead, the entry names a list
    exfalso
    cases hl : c.plan.lists s.r.pc with
    | none => rw [hl] at hatM; exact hc.2 hatM
    | some l =>
      rw [hl] at hatM
      have h1 := hc.1
      have eS := eSub (Nat.pos_of_ne_zero hc.2)
      have hN : c.ph.nLists < 2 ^ 64 := by
        have := lt_of_wordAt (hon.slotWord (o := 992) (n := 8) (v := c.ph.nLists) (by simp [slotWords])); simpa using this
      have h2 := hatM.2.1
      exact E1.ult_dead (env := env) h1 eS eNL (by omega) hN
  · -- the list
    have h0 : c.ph.atv s.r.pc ≠ 0 := hc.2
    have hsome : ∃ l, c.plan.lists s.r.pc = some l := by
      cases hl : c.plan.lists s.r.pc with
      | none => rw [hl] at hatM; exact absurd hatM h0
      | some l => exact ⟨l, rfl⟩
    have H' := H.leaf hwf hm' r2sp r2bp r214 w2 f2
    exact head_G hpl hpc' ⟨H', A.pass, iterF hm' m2 w2,
      by rw [rg hm' a2]; exact eLsI (by omega), by rw [rg hm' d2]; exact eLists, hsome⟩

/-! ## Stage E: the step limit -/

/-- **The step limit, not reached** (182): the pc, the program, the step count and the `Mem`'s pc written (`head_F`), and a pass begins. -/
theorem head_E_go (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 182)) (A : At182 c a L s st.data) (hne : s.r.steps ≠ L) :
    Eventually (step1 Host.exe) (PassGoal k (c.withPc (some s.r.pc)) a L s) st := by
  have H := A.core
  have hon := H.on
  have hpcL := H.pcLt
  set env := c.env st.data [] [] (Host.addrOf (k + 7951)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] hdR []) st.data :=
    hon.handler_match (by simp) (by simp) (hdR_regs H.toPassCore) (by simp) (by simp)
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have wL := hon.slotWord (o := 2128) (n := 8) (v := L) (by simp [slotWords])
  have eL : (Sym.load 0 2136 8).eval env = BitVec.ofNat 64 L := load_slot' wL
  have eRcx : (Sym.reg .rcx).eval env = BitVec.ofNat 64 s.r.steps := A.rcx
  have hL64 : L < 2 ^ 64 := by have := lt_of_wordAt wL; simpa using this
  have hlim := H.lim
  have cS := eq64 (show s.r.steps < 2 ^ 64 by unfold LimitOk at hlim; omega) hL64
  obtain ⟨m0, i0, c0, s0, dx0, sp0, w0, f0⟩ := wE_S0
  obtain ⟨m1, c1, r1sp, r1bp, r114, w1, f1⟩ := wE_S1
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  refine walk_then hpl wE hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eRcx, eL, cS, decide_eq_false_iff_not,
      decide_eq_true_eq, and_true] at hc
  · exact absurd hc hne
  · -- on: the pass's locals
    unfold LimitOk at hlim
    have H' := H.leaf hwf hm' r1sp r1bp r114 w1 f1
    have e28 : (Sym.load 0 28 4).eval env = BitVec.ofNat 64 s.r.pc := load_slot' A.w20
    have e48 : (Sym.load 0 48 8).eval env = BitVec.ofNat 64 c.ph.program.toNat :=
      load_slot' (hon.slotWord (o := 40) (n := 8) (v := c.ph.program.toNat) (by simp [slotWords]))
    have kp : ∀ {o n v : Nat}, limMiss [(0, 80, 92), (0, 1240, 1248), (2, 764, 768)] o n = true →
        o + 8 + n ≤ frameBytes → 0 < n → WordAt st.data.dmem (c.slot o) n v →
        WordAt st'.data.dmem (c.slot o) n v := fun hmiss ho hn hv ↦ hon.slot_keep hwf hm' w1 hmiss ho hn hv
    have w20 : WordAt st'.data.dmem (c.slot 20) 4 s.r.pc :=
      kp (by decide) (by decide) (by decide) A.w20
    have w80 : WordAt st'.data.dmem (c.slot 80) 4 s.r.pc :=
      slot_write' (c := c) hm' hr0 (o := 80) (n := 4) (v := .load 0 28 4)
        (fun j hj ↦ by rw [m1]; interval_cases j <;> rfl) (by decide) e28
        (lt_of_lt_of_le hpcL (by decide)) (by decide)
    have w764 : WordAt st'.data.dmem (c.ma + 764#64) 4 s.r.pc :=
      region_write hm' (r := 2) (b := c.ma) (sz := memBytes) rfl (o := 764) (n := 4)
        (v := .load 0 28 4) (fun j hj ↦ by rw [m1]; interval_cases j <;> rfl) (by decide) e28
        (lt_of_lt_of_le hpcL (by decide)) (by decide)
    exact head_F (c := c.withPc (some s.r.pc)) hpl hpc'
      ⟨H'.toPassCore.withCtxPc fun q hq ↦ by cases hq; exact ⟨w20, w80, w764⟩,
        ⟨rfl, H.rel, A.head, A.notReached, ⟨by omega, hlim.2.2 (by omega)⟩, A.pcLt, H.fpLt, H.wf,
          H.ins, H.cnt, H.rows, H.streams, H.sizes⟩,
      by rw [rg hm' c1]; show env.load 0 (432 + 8) 8 = _; exact load_slot' A.w432,
      w20, w80, kp (by decide) (by decide) (by decide) A.w432,
      slot_write' (c := c) hm' hr0 (o := 1232) (n := 8) (v := .reg .rcx)
        (fun j hj ↦ by rw [m1]; interval_cases j <;> rfl) (by decide) eRcx
        (by have : s.r.steps < 2 ^ 64 := by omega
            simpa using this) (by decide),
      slot_write' (c := c) hm' hr0 (o := 72) (n := 8) (v := .load 0 48 8)
        (fun j hj ↦ by rw [m1]; interval_cases j <;> rfl) (by decide) e48
        (by have := c.ph.program.isLt; simpa [Ctx.withPc] using this) (by decide)⟩

/-- **The step limit** (182): at the limit, `ExecError::new` of `StepLimit` and the error exit;
else the pc, the program, the step count and the `Mem`'s pc written (`head_F`). -/
theorem head_E (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 182)) (A : At182 c a L s st.data) :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  by_cases hne : s.r.steps = L
  swap
  · exact (head_E_go hpl hpc A hne).mono fun _ h ↦ .inr (.inr (.inr ⟨s, rfl, h.imp_right And.right⟩))
  have H := A.core
  have hon := H.on
  have hpcL := H.pcLt
  set env := c.env st.data [] [] (Host.addrOf (k + 7951)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] hdR []) st.data :=
    hon.handler_match (by simp) (by simp) (hdR_regs H.toPassCore) (by simp) (by simp)
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have wL := hon.slotWord (o := 2128) (n := 8) (v := L) (by simp [slotWords])
  have eL : (Sym.load 0 2136 8).eval env = BitVec.ofNat 64 L := load_slot' wL
  have eRcx : (Sym.reg .rcx).eval env = BitVec.ofNat 64 s.r.steps := A.rcx
  have hL64 : L < 2 ^ 64 := by have := lt_of_wordAt wL; simpa using this
  have hlim := H.lim
  have cS := eq64 (show s.r.steps < 2 ^ 64 by unfold LimitOk at hlim; omega) hL64
  obtain ⟨m0, i0, c0, s0, dx0, sp0, w0, f0⟩ := wE_S0
  obtain ⟨m1, c1, r1sp, r1bp, r114, w1, f1⟩ := wE_S1
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  refine walk_then hpl wE hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eRcx, eL, cS, decide_eq_false_iff_not,
      decide_eq_true_eq, and_true] at hc
  · -- the limit: `StepLimit`
    unfold LimitOk at hlim
    exact head_err hpl hS hbaby H hwf hm' hpc'.1 hpc'.2 i0 c0 s0 sp0 w0
      (fun p hp ↦ let h := hon.headW H.pcNone f0 p hp; ⟨h.1, h.2.2.2.2.2, h.2.2.2.2.1⟩) (t := 8) (by decide)
      (fun j hj ↦ by rw [m0]; interval_cases j <;> rfl) (by decide) wErrS wErrS_leaf
      (walk_limit (prog := c.prog) A.head A.notReached (by omega)).1 dx0 (load_slot' A.w20) hpcL rfl
  · exact absurd hne hc

/-! ## The head -/

/-- **The loop's head with no pc's words in place.** -/
theorem HeadSt.clear {n : Nat} {st : MachineState} (h : HeadSt k c a L n st) :
    HeadSt k (c.withPc none) a L n st := by
  obtain ⟨hpc, s, hI, hn⟩ := h
  exact ⟨hpc, s, ⟨hI.on.withCtxPc fun _ h ↦ absurd h (by simp), hI.regs,
    ⟨hI.acc.start, hI.acc.frame, hI.acc.table, hI.acc.live, hI.acc.src, hI.acc.errNew, hI.acc.links,
      hI.acc.prog⟩, hI.rel, hI.lim, hI.pcLt, hI.fpLt, hI.wf, hI.ins, hI.cnt, hI.rows, hI.streams, hI.sizes⟩, hn⟩

/-- **The loop's head**: from `HeadSt` with no pc's words in place, the write-back, the error exit, a stop, or
a pass's first state. -/
theorem head_step (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    (hpl : Placed ExecuteMem.code k) (hnone : c.pc = none) {n : Nat} {st : MachineState}
    (h : HeadSt k c a L n st) :
    Eventually (step1 Host.exe) (HeadGoal k c a L n) st := by
  obtain ⟨hpc, s, hI, rfl⟩ := h
  have H : HeadCore c a L s st.data := ⟨⟨hI.on, hI.acc, hI.rel, hI.lim, hI.pcLt, hI.fpLt, hI.wf,
    hI.ins, hI.cnt, hI.rows, hI.streams, hI.sizes, hI.regs.2.2.2.2.1, hI.regs.2.2.2.2.2⟩, hnone⟩
  have kE : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 182) → At182 c a L s st'.data →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st' :=
    fun st' hp A ↦ head_E hS hbaby hpl hp A
  refine head_A hpl hpc hI hnone (fun _ _ h ↦ .inl h) (fun st' hp H' hrdi hrcx hrax w20 hlt hhd ↦ ?_)
    (fun st' hm' hp hret hgt ↦ ?_)
  · refine head_B hpl hp H' hrdi hrcx hrax w20 hlt hhd kE (fun st2 hp2 A2 hst ↦ ?_)
      (fun st2 hp2 A2 hst hrdi2 hrax2 hr12 ↦ head_C hpl hp2 A2 hst hrdi2 hrax2 hr12 kE
        fun st3 hp3 H3 w20' w432' l mk hl hmk hms hrdi3 hrax3 hrcx3 hrdx3 ↦
          head_C2 hpl hp3 H3 w20' w432' A2.pcLt A2.head hst hl hmk hms hrdi3 hrax3 hrcx3 hrdx3 kE)
    obtain ⟨p, q, n, hst⟩ := hst
    exact head_D hpl hp2 A2 hst kE fun st3 hp3 A3 hpe hq hrax3 hrdx3 hrcx3 ↦
      head_D2 hpl hp3 A3 hst hpe hq hrax3 hrdx3 hrcx3 kE
  · -- `HaltOutsideMain`
    obtain ⟨m1, i1, c1, s1, dx1, sp1, w1, f1⟩ := wA_S1
    have hhd : walkHead c.plan s.r = .error ⟨c.plan.prog.size - 1, .haltOutsideMain s.r.fp⟩ := by
      unfold walkHead
      dsimp only
      simp only [show ¬ (s.r.pc = c.plan.prog.size - 1 ∧ s.r.fp = 0) by omega, hgt, ↓reduceIte]
      rfl
    exact head_err hpl hS hbaby H (hI.on.env_wf (by simp) (by simp) (by simp)) hm' hp hret i1 c1 s1
      sp1 w1 (fun p hp ↦ let h := hI.on.headW hnone f1 p hp; ⟨h.1, h.2.2.2.2.2, h.2.2.2.2.1⟩) (t := 7)
      (by decide) (fun j hj ↦ by rw [m1]; interval_cases j <;> rfl) (by decide) wErrH wErrH_leaf
      (walk_haltErr (prog := c.prog) hhd).1 dx1 hI.regs.2.1
      (show c.plan.prog.size - 1 < 2 ^ 32 by have := H.size; omega) rfl

/-- **The head with no stop** (`Stop::Never`), where the program goes on and the step limit is not reached: a pass begins. -/
theorem head_never (hpl : Placed ExecuteMem.code k) (hnone : c.pc = none) {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 126)) (hI : LoopInv c a L s st.data)
    (hstop : c.stop = .never) (hgo : walkHead c.plan s.r = .ok false) (hne : s.r.steps ≠ L) :
    Eventually (step1 Host.exe) (PassGoal k (c.withPc (some s.r.pc)) a L s) st := by
  refine head_A hpl hpc hI hnone (fun _ h _ ↦ by rw [hgo] at h; cases h) (fun st' hp H' hrdi hrcx hrax w20 hlt hhd ↦ ?_) fun _ _ _ _ hgt ↦ ?_
  · exact head_B hpl hp H' hrdi hrcx hrax w20 hlt hhd (fun _ hp A ↦ head_E_go hpl hp A hne) (fun _ _ _ ⟨_, _, _, h⟩ ↦ by rw [hstop] at h; cases h)
      fun _ _ _ h ↦ by rw [hstop] at h; cases h
  · unfold walkHead at hgo
    dsimp only at hgo
    simp only [show ¬ (s.r.pc = c.plan.prog.size - 1 ∧ s.r.fp = 0) by omega, hgt, ↓reduceIte] at hgo
    cases hgo

/-- **`Pieces.head`**, for the runtime `rt` and stack `S` whose `ExecError::new` holds its
contract. -/
theorem head_piece {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hbaby : BabyBlocksPos) (hpl : Placed ExecuteMem.code k) :
    ∀ (c : Ctx) a L n st, c.K = K → c.rt = rt → c.S = S → HeadSt k c a L n st →
      Eventually (step1 Host.exe) (fun st ↦ ExitSt k (c.withPc none) a L st ∨
        ErrSt k (c.withPc none) a L st ∨ WStop c.Wide c a st ∨
        ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k (c.withPc (some s0.r.pc)) a L s0 0 st ∨
          DispSt k (c.withPc (some s0.r.pc)) a L s0 st)) st :=
  fun c _ _ _ _ _ hrt hS' h ↦ head_step (c := c.withPc none)
    (by rw [show (c.withPc none).rt = _ from hrt, show (c.withPc none).S = _ from hS']; exact hS)
    hbaby hpl rfl h.clear

end

#guard_axioms head_piece

end ProverX64V3Clmul.Execute.WalkMem
