module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): the entry and the cell past `MAX_CELLS`

`entry_step`: from the handler's entry (`.LBB484_63`, 446) in `HintPre`, `wEnt` ends at
`assert!(start + width · count <= 192)`'s panic (a stop), or checks the value's cell `fp + value`:
to 470 below `MAX_CELLS`, to 458 past it (`AtCellAt`), the assert holding. `err_step`: from 458,
`ExecError::new`'s `OutOfMemory` at the result and the error exit (`WalkMem.oom_exit`), or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint maxCells runHint)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

omit [Host] in
/-- `start + count · width` below `2^64`, the three `u32`s. -/
theorem end_lt {start width count : Nat} (hs : start < 2 ^ 32) (hw : width < 2 ^ 32)
    (hc : count < 2 ^ 32) : start + count * width < 2 ^ 64 := by
  have := Nat.mul_le_mul (Nat.le_pred_of_lt hc) (Nat.le_pred_of_lt hw)
  norm_num at this
  omega

/-- **The entry**: from `HintPre` at 446, a stop (the assert) or `AtCellAt` of `fp + value` with
`start + width · count ≤ 192`. -/
theorem entry_step (hpl : Placed ExecuteMem.code k) {value pos start width count : Nat}
    {dest : LeanVM.Prover.Exec.BitsDest}
    (H : HintPre c s L i n hp sp (.windowsExp value dest pos start width count) sid m) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨
      (AtCellAt k 470 458 m (s.r.fp + value) st ∧ start + width * count ≤ 192))
      ⟨m, Host.addrOf (k + 446)⟩ := by
  set env := c.env m (hintEx hp i) [5] (BitDecompose.entRet k) with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hF : windowsExpFields m.dmem (hintAt hp i) value dest pos start width count := H.hint.1
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hvLt : value < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hsLt : start < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.1; simpa using this
  have hwLt : width < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.1; simpa using this
  have hcLt : count < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.1; simpa using this
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    load_of_wordAt (o := 56) hb0 (by
      have e : c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 := by
        simpa using (c.slot_add 48 0).symm
      rw [e]; exact H.iter.2.2.2.2.1)
  have hVal : env.load 5 4 4 = BitVec.ofNat 64 value := load_of_wordAt (o := 4) hb5 hF.1
  have hSt : env.load 5 12 4 = BitVec.ofNat 64 start := load_of_wordAt (o := 12) hb5 hF.2.2.1
  have hWd : env.load 5 16 4 = BitVec.ofNat 64 width := load_of_wordAt (o := 16) hb5 hF.2.2.2.1
  have hCt : env.load 5 20 4 = BitVec.ofNat 64 count :=
    load_of_wordAt (o := 20) hb5 hF.2.2.2.2.1
  have hCell : E2.cellS.eval env = BitVec.ofNat 64 (s.r.fp + value) := by
    show BinOp.apply .add .W64 (env.load 0 56 8) (env.load 5 4 4) = _
    rw [hFp, hVal]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hCellN : (BitVec.ofNat 64 (s.r.fp + value)).toNat = s.r.fp + value := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : E2.cellC.eval env = decide (s.r.fp + value < maxCells) := by
    show CmpOp.apply .ult .W64 _ _ = _
    rw [hCell]
    simp only [CmpOp.apply, low_W64, BitVec.ult, hCellN, Sym.eval, BitVec.toNat_ofNat, maxCells]
    rfl
  have hE := end_lt hsLt hwLt hcLt
  have hA : assertC.eval env = decide (192 < start + width * count) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 5 12 4)
      (BinOp.apply .mul .W64 (env.load 5 20 4) (env.load 5 16 4))) (BitVec.ofNat 64 193)) = _
    rw [hSt, hWd, hCt]
    have hp : count * width < 2 ^ 64 := by omega
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (a := start) (by omega), Nat.mod_eq_of_lt (a := count) (by omega),
      Nat.mod_eq_of_lt (a := width) (by omega), Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hE,
      Nat.mul_comm count width]
    by_cases h : 192 < start + width * count <;> simp [h] <;> omega
  have hpc0 : (⟨m, Host.addrOf (k + 446)⟩ : MachineState).pc = Host.addrOf (k + 446) := rfl
  obtain ⟨hmem, hrax, hrbx, hrbp, hr14, hrsp⟩ := ent_leaf
  -- Both cells' leaves: memory, RSP and the kept registers as at the entry, RAX the cell.
  have leaf : ∀ st : MachineState, Match env wEnt.S1 st.data →
      st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
        reg st.data .rbx = reg m .rbx ∧ reg st.data .rbp = reg m .rbp ∧
        reg st.data .r14 = reg m .r14 ∧ reg st.data .rax = BitVec.ofNat 64 (s.r.fp + value) := by
    intro st hm'
    have hr : ∀ r v, wEnt.S1.reg r = some v → reg st.data r = v.eval env := hm'.regs
    refine ⟨hm'.dmem_eq_ro hwf hmem, ?_, hm'.df, hr .rbx _ hrbx, ?_, ?_, (hr .rax _ hrax).trans hCell⟩
    · rw [show rspOf st.data = reg st.data .rsp from rfl, hr .rsp _ hrsp, H.on.rsp]
      exact (eval_ptr (c.env_base_fixed _ _ _ _ c.fixedRegs_frame) 8).trans
        (BitVec.sub_add_cancel _ _)
    · rw [hr .rbp _ hrbp, H.rbp]
      have e := eval_ptr (env := env)
        (c.env_base_fixed m (hintEx hp i) [5] (BitDecompose.entRet k) (j := 2) rfl) 0
      simp only [Nat.cast_zero] at e
      rw [e]; simp
    · rw [hr .r14 _ hr14, H.r14]
      have e := eval_ptr (env := env) hr5 0
      simp only [Nat.cast_zero] at e
      rw [e]; simp [hintAt]
  refine walk_then hpl wEnt hwf ⟨rfl, trivial, trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨_, ⟨hc, _⟩, _⟩ ↦ absurd (of_decide_eq_true (hA.symm.trans hc)) (Nat.not_lt.mpr (Nat.le_of_lt_succ H.wf.2)),
      fun st ⟨hm', ⟨hc, hn, _⟩, hpc⟩ ↦ .done _ (.inr ?_),
      fun st ⟨hm', ⟨hc, hn, _⟩, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  all_goals
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leaf st hm'
    have hn' : assertC.eval env = false := hn
    rw [hA] at hn'
    have hle : start + width * count ≤ 192 := Nat.le_of_not_lt (of_decide_eq_false hn')
  · have hc' : E2.cellC.eval env = true := hc
    rw [hlt] at hc'
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, .inl ⟨hpc, of_decide_eq_true hc'⟩⟩, hle⟩
  · have hc' : E2.cellC.eval env = false := hc
    rw [hlt] at hc'
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, .inr ⟨hpc, Nat.le_of_not_lt (of_decide_eq_false hc')⟩⟩,
      hle⟩

/-- **The cell past `MAX_CELLS`**: from `AtCellAt` at 458, the error exit with
`ExecError::new`'s `OutOfMemory` at the result, or a stop. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value pos start width count : Nat}
    {dest : LeanVM.Prover.Exec.BitsDest}
    (H : HintPre c s L i n hp sp (.windowsExp value dest pos start width count) sid m)
    {st0 : MachineState} (hA : AtCellAt k 470 458 m (s.r.fp + value) st0)
    (hpc : st0.pc = Host.addrOf (k + 458)) (hge : maxCells ≤ s.r.fp + value) :
    Eventually (step1 Host.exe)
      (HintPost c k s L (.windowsExp value dest pos start width count) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.windowsExp value dest pos start width count) sid =
      .error .outOfMemory := by
    rw [E2.runHint_windowsExp]
    simp [show ¬ (s.r.fp + value < maxCells) by omega]
  refine (oom_exit hpl hS hbaby wErr err_leaf wErrRet errRet_leaf hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 80 8 = _
      rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
        rw [slot_eq c 72]; show WordAt st0.data.dmem _ _ _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

#guard_axioms entry_step
#guard_axioms err_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
