module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.StackWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.PopFail
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `WitnessStack` handler (x86-64): `HintOk`

`hintOk_witnessStack`: from `HintPre` at the handler's entry (`.LBB484_154`,
`jtTarget 0 6 = 928`), `HintPost`. The entry (`entry_step`: `run_at`'s check), the run past
`MAX_CELLS` (`err_step`), or the pop and the values (`pop_run`), lifted to `HintPost` by the model
(`runHint_witnessStack`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new`, `Stream::pop`'s success (`Pop.pop_spec`'s contract) and failure (`SegWalk.PopFailHoleOk`, `pop_fail` from `946`);
the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint popStream)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **Past the entry**: memory, RSP, the direction flag, RBX, RBP and R14 as at the entry `m`,
R15 the run's base `b`; at `946` with the run within `MAX_CELLS`, or at `935` past it. -/
def AtRun (k : Nat) (m : MachineData) (b len i0 iE : Nat) (st : MachineState) : Prop :=
  st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
    reg st.data .rbx = reg m .rbx ∧ reg st.data .rbp = reg m .rbp ∧
    reg st.data .r14 = reg m .r14 ∧ reg st.data .r15 = BitVec.ofNat 64 b ∧
    ((st.pc = Host.addrOf (k + i0) ∧ b + len ≤ maxCells) ∨
      (st.pc = Host.addrOf (k + iE) ∧ maxCells < b + len))

/-- **The entry**: from `HintPre` at `928`, `AtRun` of `fp + base`. -/
theorem entry_step (hpl : Placed ExecuteMem.code k) {name : String} {base len : Nat}
    (H : HintPre c s L i n hp sp (.witnessStack name base len) sid m) :
    Eventually (step1 Host.exe) (AtRun k m (s.r.fp + base) len 946 935)
      ⟨m, Host.addrOf (k + 928)⟩ := by
  set env := c.env m (hintEx hp i) [5] 0 with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hF : witnessStackFields m.dmem (hintAt hp i) base len := H.hint.1
  have hfpLt : s.r.fp < 2 ^ 32 := by
    have := lt_of_wordAt H.on.held.fp; simpa using this
  have hbLt : base < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hlLt : len < 2 ^ 32 := by have := lt_of_wordAt hF.2; simpa using this
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    load_of_wordAt (o := 56) hb0 (by
      have e : c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 := by
        simpa using (c.slot_add 48 0).symm
      rw [e]; exact H.iter.2.2.2.2.1)
  have hBase : env.load 5 4 4 = BitVec.ofNat 64 base := load_of_wordAt (o := 4) hb5 hF.1
  have hLen : env.load 5 8 4 = BitVec.ofNat 64 len := load_of_wordAt (o := 8) hb5 hF.2
  have hCell : (Sym.bin .add .W64 (.load 0 56 8) (.load 5 4 4)).eval env =
      BitVec.ofNat 64 (s.r.fp + base) := add_eval hFp hBase
  have hlt : (SBool.cmp .ult .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 4 4))
      (.load 5 8 4)) (.lit 268435457)).eval env = decide (s.r.fp + base + len < 268435457) :=
    ult_lit_eval (add_eval hCell hLen) (by omega) (by decide)
  have hpc0 : (⟨m, Host.addrOf (k + 928)⟩ : MachineState).pc = Host.addrOf (k + 928) := rfl
  refine walk_then hpl wEnt hwf ⟨trivial, trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ .done _ ?_, fun st ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ .done _ ?_, trivial⟩
  all_goals
    obtain ⟨hmem, hrsp, hr15, hrbx, hrbp, hr14⟩ := ent_leaf
    have hd : st.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmem
    have hr : ∀ r v, wEnt.S0.reg r = some v → reg st.data r = v.eval env := hm'.regs
    refine ⟨hd, ?_, hm'.df, hr .rbx _ hrbx, ?_, ?_, ?_, ?_⟩
    · rw [show rspOf st.data = reg st.data .rsp from rfl, hr .rsp _ hrsp, H.on.rsp]
      exact (eval_ptr (c.env_base_fixed _ _ _ _ c.fixedRegs_frame) 8).trans
        (BitVec.sub_add_cancel _ _)
    · rw [hr .rbp _ hrbp, H.rbp]
      have e := eval_ptr (env := env) (c.env_base_fixed m (hintEx hp i) [5] 0 (j := 2) rfl) 0
      simp only [Nat.cast_zero] at e
      rw [e]; simp
    · rw [hr .r14 _ hr14, H.r14]
      have e := eval_ptr (env := env) hr5 0
      simp only [Nat.cast_zero] at e
      rw [e]; simp [hintAt]
    · rw [hr .r15 _ hr15]; exact hCell
  · have hc' : _ = true := hc
    rw [hlt] at hc'
    have := of_decide_eq_true hc'
    exact .inl ⟨hpc, by unfold maxCells; omega⟩
  · have hc' : _ = false := hc
    rw [hlt] at hc'
    have := of_decide_eq_false hc'
    exact .inr ⟨hpc, by unfold maxCells; omega⟩

/-- **The run past `MAX_CELLS`** (`935`): `ExecError::new` with `OutOfMemory`, then the error
exit. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {name : String} {base len : Nat}
    (H : HintPre c s L i n hp sp (.witnessStack name base len) sid m) {st0 : MachineState}
    (hA : AtRun k m (s.r.fp + base) len 946 935 st0) (hpc : st0.pc = Host.addrOf (k + 935))
    (hgt : maxCells < s.r.fp + base + len) :
    Eventually (step1 Host.exe) (HintPost c k s L (.witnessStack name base len) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.witnessStack name base len) sid = .error .outOfMemory := by
    rw [runHint_witnessStack]
    simp [show ¬ (s.r.fp + base + len ≤ maxCells) by omega]
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ := err_leaf
  obtain ⟨hcopy, hww3, hrsp3⟩ := errRet_leaf
  refine (oom_exit hpl hS hbaby wErr ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ wErrRet
    ⟨hcopy, hww3, hrsp3⟩ hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 48 8 = _
      rw [load_of_wordAt (o := 48) (b := c.R - 8#64) (Env.base_eq rfl) (by
        rw [slot_eq c 40]
        exact hon0.slots.1 (40, 8, c.ph.program.toNat)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

/-- **`WitnessStack`'s handler** (`RHint`'s tag `6`), given the callees' contracts. -/
theorem hintOk_witnessStack {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S)
    (hpop : Spec (Kraken.Labels.label! SegWalk.popLabel) Pop.PopPre Pop.PopPost)
    (hPS : Pop.popFrame ≤ S) (hfail : SegWalk.PopFailHoleOk rt S) : HintOk K rt S 6 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hrt hS
  obtain ⟨name, base, len, rfl⟩ : ∃ name base len, h = .witnessStack name base len := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, rfl⟩
  refine (entry_step hpl H).bind fun st0 hA ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id hA
  rcases hpc0 with ⟨hpc0, hle⟩ | ⟨hpc0, hgt⟩
  · cases hps : popStream s.r.streams sid len with
    | error f =>
      obtain ⟨hd0, hrsp0, hdf0, hrbx0, hrbp0, hr140, -, -⟩ := hA
      exact pop_fail hpl hE hfail popW poppedW faultW (by decide) (by decide) (by decide) (by decide) H hpc0 (H.on.congr hd0 hrsp0 hdf0)
        (Step.of_fixed H.on (fun p hp ↦ by rw [hd0]; exact hp) (W := fun _ ↦ False)
          (fun p _ ↦ by rw [hd0]) (fun _ hp ↦ hp.elim)) (fun p _ ↦ by rw [hd0]) rfl rfl
        hrbx0 hr140 (hrbp0.trans H.rbp)
        (show witnessStackFields m.dmem (hintAt hp i) base len from H.hint.1).2 (H.sidIn rfl) hps (by rw [runHint_witnessStack, if_pos_eq' hle, hps])
    | ok p =>
      obtain ⟨vs, streams'⟩ := p
      obtain ⟨hd0, hrsp0, hdf0, hrbx0, hrbp0, hr140, hr150, -⟩ := hA
      have hF : witnessStackFields m.dmem (hintAt hp i) base len := H.hint.1
      exact pop_run hpl hG hC hSp hpop hPS popW poppedW loopW (by decide) (by decide) (by decide) H
        hpc0 (H.on.congr hd0 hrsp0 hdf0)
        (Step.of_fixed H.on (fun p hp ↦ by rw [hd0]; exact hp) (W := fun _ ↦ False)
          (fun p _ ↦ by rw [hd0]) (fun _ hp ↦ hp.elim)) (fun p _ ↦ by rw [hd0])
        ⟨rfl, rfl, rfl, rfl⟩ hrbx0 hr140 (hrbp0.trans H.rbp) hr150 hF.2 hle hps
        (by rw [runHint_witnessStack, if_pos_eq' hle, hps])
  · exact err_step hpl hE babyBlocksPos H hA hpc0 hgt

#guard_axioms hintOk_witnessStack

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
