module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.DlogStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.LoopWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.Words

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): `bounded_dlog`'s result and a frame run

From `AtDlog` at 1656, `w1656` reads `bounded_dlog`'s tag: `None`, `NotAGPower` (7217,
`fault_exit_at`); else `n` to `112`/`96(%rsp)` and `bits_base`'s branch: a frame run within
`MAX_CELLS` (the loop's start 2211, `AtStart`) or past it (7103, `fault_exit_at`), or a heap run
(1666, `AtHeap`, `BitDecomposeExp.Heap`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells runHint inK bitsBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval Match.slotWord)

@[expose] public section

/-! ## The states -/

/-- **At the loop's start** (`.LBB484_364`, 2211), from the entry `m` at `s`: the loop at `s1`
holding `x0` (`bits_base`'s `Mem`), a `Step` from `m`, the locals kept, the run and the rest of
`s`; `n`'s halves at slots `112` and `96`, RBX `nbits`, RDX the bits' base `bb`. -/
def AtStart [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow)
    (nv bb nbits : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2211) ∧ ∃ s1 : LS, On c s1 L st.data ∧ Step c s s1 [] m st.data ∧
    KeepsLocals c true m st.data ∧ s1.mem = x0 ∧ s1.r = s.r ∧ Same s s1 ∧
    WordAt st.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
    WordAt st.data.dmem (c.slot 96) 8 (nv / 2 ^ 64) ∧
    reg st.data .rbx = BitVec.ofNat 64 nbits ∧ reg st.data .rdx = BitVec.ofNat 64 bb

/-- **Past `bits_base`**: the loop's start with `bits_base`'s base and `Mem`, the handler's end with
`bits_base` failing, or a stop. -/
def BitsOut [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData)
    (bits : Exec.BitsDest) (nbits nv : Nat) (st : MachineState) : Prop :=
  (∃ bb x0, bitsBase s.mem s.r.fp bits nbits = .ok (bb, x0) ∧
      AtStart c k s L m x0 nv bb nbits st) ∨
    (∃ f, bitsBase s.mem s.r.fp bits nbits = .error f ∧
      BitDecompose.EndAt c k s L m (.error f) st) ∨
    AllocAbort st

/-- **A heap run's start** (1666): as `AtStart`, the `Mem` still `s`'s, RDX the run's cell `ptr`,
R14 the hint `h`. -/
def AtHeap [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64)
    (nv ptr nbits : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1666) ∧ ∃ s1 : LS, On c s1 L st.data ∧ Step c s s1 [] m st.data ∧
    KeepsLocals c true m st.data ∧ s1.mem = s.mem ∧ s1.r = s.r ∧ Same s s1 ∧
    WordAt st.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
    WordAt st.data.dmem (c.slot 96) 8 (nv / 2 ^ 64) ∧
    reg st.data .rbx = BitVec.ofNat 64 nbits ∧ reg st.data .rdx = BitVec.ofNat 64 ptr ∧
    reg st.data .r14 = h

/-! ## `bounded_dlog`'s tag -/

section
variable [Kraken.Labels] {env : Env}

/-- `None`: the tag's low bit clear. -/
theorem noneC_eval {r : Option Nat}
    (h : env.load 0 760 1 = BitVec.ofNat 64 (if r.isSome then 1 else 0)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 760 1) (.lit 1)) (.lit 0)).eval env = r.isNone := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 0 760 1) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [h]
  cases r <;> simp only [Option.isSome_some, Option.isSome_none, Option.isNone_some,
    Option.isNone_none, Bool.false_eq_true, ↓reduceIte] <;> decide

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **`bounded_dlog`'s result**: from `AtDlog` at 1656, `None` and the error exit with
`NotAGPower`; or `Some n` and `bits_base`'s frame run (`BitsOut`) or a heap run's start
(`AtHeap`). -/
theorem dlogOut_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value : Nat} {bits : Exec.BitsDest} {nbits : Nat}
    (H : HintPre c s L i n hp sp (.bitDecomposeExp value bits nbits) sid m) {x : K}
    {st : MachineState} (hA : AtDlog c k s L m (hintAt hp i) x nbits st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (LeanVM.Prover.Exec.boundedDlog x nbits = none ∧
        BitDecompose.EndAt c k s L m (.error (.notAGPower x)) st') ∨
      ∃ nv, LeanVM.Prover.Exec.boundedDlog x nbits = some nv ∧
        (BitsOut c k s L m bits nbits nv st' ∨
          ∃ ptr, bits = .heap ptr ∧ AtHeap c k s L m (hintAt hp i) nv ptr nbits st')) st := by
  obtain ⟨hpc, s1, hon, hstep, kl, hmem, hr, hsame, hdo, hr14⟩ := hA
  unfold DlogOut at hdo
  have hnw := hon.frame_noWrap
  have hF : bitDecomposeFields m.dmem (hintAt hp i) value bits nbits := H.hint.1
  have hn81 : nbits < 81 := H.wf
  have hdlE : LeanVM.Prover.Exec.boundedDlog x nbits = ProverAsm.Model.Hints.boundedDlog x nbits :=
    (ProverAsm.Model.Hints.boundedDlog_eq x hn81).symm
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hnLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have htLt : bitsTag bits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.1; simpa using this
  have hoLt : bitsOff bits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2; simpa using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hintKept : ∀ j < 40, st.data.dmem.get? (hintAt hp i + BitVec.ofNat 64 j) =
      m.dmem.get? (hintAt hp i + BitVec.ofNat 64 j) :=
    fun j hj ↦ hstep.reads_kept H.on hon (H.hintReads.2 j hj)
  have hw16 : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 16) 4 (bitsOff bits) := by
    have := hF.2.2.2
    rwa [BitVec.add_assoc] at this
  set env := c.env st.data (hintEx hp i) [5] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      rw [hintEx, List.mem_singleton] at he
      subst he
      refine ⟨⟨fun j hj ↦ ?_, H.hintReads.1⟩, H.hint_apart⟩
      rw [hintKept j hj]
      exact H.hintMapped j hj)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env BitDecompose.sHint st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hr14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  -- The words the walk reads.
  have hfp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (IterLocals.keep H.iter kl).2.2.2.2.1
  have hnb : env.load 5 8 4 = BitVec.ofNat 64 nbits :=
    load_of_wordAt (Env.base_eq hb5) (BitDecompose.wordAt_keep_hint hF.2.1 (by decide) hintKept)
  have htag : env.load 5 12 4 = BitVec.ofNat 64 (bitsTag bits) :=
    load_of_wordAt (Env.base_eq hb5) (BitDecompose.wordAt_keep_hint hF.2.2.1 (by decide) hintKept)
  have hoff : env.load 5 16 4 = BitVec.ofNat 64 (bitsOff bits) :=
    load_of_wordAt (Env.base_eq hb5) (BitDecompose.wordAt_keep_hint hw16 (by decide) hintKept)
  have htag1 : env.load 0 760 1 = BitVec.ofNat 64
      (if (ProverAsm.Model.Hints.boundedDlog x nbits).isSome then 1 else 0) := by
    have h1 := (WordAt.split (p := 1) (q := 7) hdo.1).1
    rw [Nat.mod_eq_of_lt (by split <;> norm_num)] at h1
    exact E3.slot_load (o := 752) h1
  have hnone := noneC_eval htag1
  -- A leaf past `Some n`: `n`'s halves at slots `112` and `96`.
  have nleaf : ∀ {S : SState} {st1 : MachineState} {nv : Nat},
      ProverAsm.Model.Hints.boundedDlog x nbits = some nv → NLeaf S → Match env S st1.data →
      On c s1 L st1.data ∧ KeepsLocals c true m st1.data ∧ Step c s s1 [] m st1.data ∧
        WordAt st1.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
        WordAt st1.data.dmem (c.slot 96) 8 (nv / 2 ^ 64) ∧
        reg st1.data .rbx = BitVec.ofNat 64 nbits := by
    intro S st1 nv hsome hN hm1
    obtain ⟨hww, hff, h120, h104, hbx, hrsp⟩ := hN
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    have hn := hdo.2 nv hsome
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitDecompose.slot_add' c 752 16]
      at hn
    have hnv : nv < 2 ^ 128 := by have := lt_of_wordAt hn; simpa using this
    obtain ⟨hlo, hhi⟩ := WordAt.split (p := 8) (q := 8) hn
    rw [BitDecompose.slot_add' c 768 8] at hhi
    have e : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
    rw [e] at hlo hhi
    have hlo' : (Sym.load 0 776 8).eval env = BitVec.ofNat 64 (nv % 2 ^ 64) :=
      E3.slot_load (o := 768) hlo
    have hhi' : (Sym.load 0 784 8).eval env = BitVec.ofNat 64 (nv / 2 ^ 64) :=
      E3.slot_load (o := 776) hhi
    refine ⟨hon1, kl.trans kl1, Step.trans H.on hon hstep hst1, ?_, ?_,
      (hm1.regs .rbx _ hbx).trans hnb⟩
    · have := Match.slotWord hm1 hb0 (o := 112) (by decide) h120
      rwa [hlo', E1.toNat_ofNat_lt (Nat.mod_lt _ (by decide))] at this
    · have := Match.slotWord hm1 hb0 (o := 96) (by decide) h104
      rwa [hhi', E1.toNat_ofNat_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hnv))] at this
  have someOf : ∀ {b : Bool}, (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 760 1) (.lit 1))
      (.lit 0)).eval env = b → b = false →
      ∃ nv, ProverAsm.Model.Hints.boundedDlog x nbits = some nv := by
    intro b hb hbf
    rw [hnone, hbf] at hb
    exact Option.isSome_iff_exists.mp (by simpa using hb)
  have stackOf : ∀ {b : Bool}, (BitDecompose.stackC 5).eval env = b →
      (b = true → ∃ off, bits = .stack off) ∧ (b = false → ∃ ptr, bits = .heap ptr) := by
    intro b hb
    rw [BitDecompose.stackC_eval htag htLt] at hb
    subst hb
    cases bits with
    | stack off => exact ⟨fun _ ↦ ⟨off, rfl⟩, fun h ↦ by simp [bitsTag] at h⟩
    | heap ptr => exact ⟨fun h ↦ by simp [bitsTag] at h, fun _ ↦ ⟨ptr, rfl⟩⟩
  obtain ⟨hmem0, hrsp0, hN1, hdx1, hN2, hdx2, hr142⟩ := w1656_leaf
  refine walk_then hpl w1656 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcg, hcs, hcn, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcg, hcs, hcn, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcs, hcn, _⟩, hpc1⟩ ↦ ?_,
      trivial⟩
  · -- `None`: `NotAGPower`.
    have h' : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 760 1) (.lit 1)) (.lit 0)).eval env =
      true := hc1
    rw [hnone] at h'
    have hdl : LeanVM.Prover.Exec.boundedDlog x nbits = none := by
      rw [hdlE]; exact Option.isNone_iff_eq_none.mp h'
    obtain ⟨hd1, hr1, -, hon1⟩ := hon.leaf_quiet hwf hm1 hmem0 hrsp0
    refine (BitsBase.fault_exit_at (tv := .lit 3) (ft := 3) hpl hE hbaby w7217
      (by have h := notPow_leaf; unfold FaultCall at h; exact h) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inl rfl) w7227
      (by have h := notPowRet_leaf; unfold FaultRet at h; exact h)).mono fun st' hf ↦
        .inl ⟨hdl, BitDecompose.EndAt.of_fault H.on hon hstep kl ⟨hsame.1, hsame.2.1⟩ hf hd1.symm
          hr1.symm⟩
  all_goals
    obtain ⟨nv, hsome⟩ := someOf hcn rfl
    have hdl : LeanVM.Prover.Exec.boundedDlog x nbits = some nv := hdlE.trans hsome
  · -- A frame run past `MAX_CELLS`.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    obtain ⟨hon1, kl1, hst1, -, -, -⟩ := nleaf hsome hN1 hm1
    have hg := BitDecompose.gtC_eval
      (add_eval (e1 := .bin .add .W64 (.load 0 56 8) (.load 5 16 4)) (e2 := .load 5 8 4)
        (add_eval (e1 := .load 0 56 8) (e2 := .load 5 16 4) hfp hoff) hnb)
      (by simp only [bitsOff] at hoLt ⊢; omega)
    have h' : (BitDecompose.gtC (.bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 16 4))
      (.load 5 8 4))).eval env = true := hcg
    rw [hg] at h'
    have hgt : maxCells < s.r.fp + off + nbits := by
      simpa [bitsOff] using of_decide_eq_true h'
    have hbb : bitsBase s.mem s.r.fp (.stack off) nbits = .error .outOfMemory := by
      rw [BitDecompose.bitsBase_stack]
      simp only [show ¬ s.r.fp + off + nbits ≤ maxCells by omega, ↓reduceIte]
    exact (BitsBase.fault_exit_at (tv := .lit 6) (ft := 6) hpl hE hbaby w7103
      (by have h := oom_leaf; unfold FaultCall at h; exact h) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inl rfl) w7628
      (by have h := oomRet_leaf; unfold FaultRet at h; exact h)).mono fun st' hf ↦
        .inr ⟨nv, hdl, .inl (.inr (.inl ⟨_, hbb, BitDecompose.EndAt.of_fault H.on hon1 hst1 kl1
          ⟨hsame.1, hsame.2.1⟩ hf rfl rfl⟩))⟩
  · -- A frame run within `MAX_CELLS`: the loop's start.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    obtain ⟨hon1, kl1, hst1, w112, w96, hbx⟩ := nleaf hsome hN1 hm1
    have hg := BitDecompose.gtC_eval
      (add_eval (e1 := .bin .add .W64 (.load 0 56 8) (.load 5 16 4)) (e2 := .load 5 8 4)
        (add_eval (e1 := .load 0 56 8) (e2 := .load 5 16 4) hfp hoff) hnb)
      (by simp only [bitsOff] at hoLt ⊢; omega)
    have h' : (BitDecompose.gtC (.bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 16 4))
      (.load 5 8 4))).eval env = false := hcg
    rw [hg] at h'
    have hle : s.r.fp + off + nbits ≤ maxCells := by
      simpa [bitsOff] using Nat.le_of_not_lt (of_decide_eq_false h')
    have hbb : bitsBase s.mem s.r.fp (.stack off) nbits = .ok (s.r.fp + off, s.mem) := by
      rw [BitDecompose.bitsBase_stack]
      simp only [hle, ↓reduceIte]
    exact .done _ (.inr ⟨nv, hdl, .inl (.inl ⟨_, _, hbb, hpc1, s1, hon1, hst1, kl1, hmem, hr, hsame,
      w112, w96, hbx, (hm1.regs .rdx _ hdx1).trans
        (add_eval (e1 := .load 0 56 8) (e2 := .load 5 16 4) hfp hoff)⟩)⟩)
  · -- A heap run.
    obtain ⟨ptr, rfl⟩ := (stackOf hcs).2 rfl
    obtain ⟨hon1, kl1, hst1, w112, w96, hbx⟩ := nleaf hsome hN2 hm1
    exact .done _ (.inr ⟨nv, hdl, .inr ⟨ptr, rfl, hpc1, s1, hon1, hst1, kl1, hmem, hr, hsame,
      w112, w96, hbx, (hm1.regs .rdx _ hdx2).trans hoff,
      (hm1.regs .r14 _ hr142).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _))⟩⟩)

#guard_axioms dlogOut_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
