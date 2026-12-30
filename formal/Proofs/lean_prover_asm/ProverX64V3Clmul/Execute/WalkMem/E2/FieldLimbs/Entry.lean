module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Walks
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the entry

From the handler's entry (`.LBB484_146`, directive 893) in `HintPre`, the walk `wEnt` ends at
`assert!((1..=3).contains(len))`'s panic (a stop), at the value's cell `fp + value` past
`MAX_CELLS` (902), or below it (914). Nothing is written; RAX is the cell (`entry_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint maxCells)

@[expose] public section

/-- **Past the entry**: memory and RSP, RBX, RBP, R14 as at the entry `m`, RAX the value's cell
`fp + value`; at 914 with the cell below `MAX_CELLS`, or at 902 with it at or past. -/
def AtCell [Host] (k : Nat) (m : MachineData) (cell : Nat) (st : MachineState) : Prop :=
  st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
    reg st.data .rbx = reg m .rbx ∧ reg st.data .rbp = reg m .rbp ∧
    reg st.data .r14 = reg m .r14 ∧ reg st.data .rax = BitVec.ofNat 64 cell ∧
    ((st.pc = Host.addrOf (k + 914) ∧ cell < maxCells) ∨
      (st.pc = Host.addrOf (k + 902) ∧ maxCells ≤ cell))

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- The walks' return address for `panic_fmt`'s call. -/
def entRet (k : Nat) : BitVec 64 := (Host.addrOf (k + 8078)).toBitVec

/-- **The entry**: from `HintPre` at 893, a stop or `AtCell` of `fp + value`. -/
theorem entry_step (hpl : Placed ExecuteMem.code k) {value base len : Nat}
    (H : HintPre c s L i n hp sp (.fieldLimbs value base len) sid m) :
    Eventually (step1 Host.exe)
      (fun st ↦ AllocAbort st ∨ AtCell k m (s.r.fp + value) st) ⟨m, Host.addrOf (k + 893)⟩ := by
  set env := c.env m (hintEx hp i) [5] (entRet k) with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hF : fieldLimbsFields m.dmem (hintAt hp i) value base len := H.hint.1
  -- The words the walk loads: `fp` zero-extended (slot `48`) and `value` (the hint's `4`).
  have hfpLt : s.r.fp < 2 ^ 32 := by
    have := lt_of_wordAt H.on.held.fp; simpa using this
  have hvLt : value < 2 ^ 32 := by
    have := lt_of_wordAt hF.1; simpa using this
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    load_of_wordAt (o := 56) hb0 (by
      have e : c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 := by
        simpa using (c.slot_add 48 0).symm
      rw [e]; exact H.iter.2.2.2.2.1)
  have hVal : env.load 5 4 4 = BitVec.ofNat 64 value := load_of_wordAt (o := 4) hb5 hF.1
  have hCell : (Sym.bin .add .W64 (.load 0 56 8) (.load 5 4 4)).eval env =
      BitVec.ofNat 64 (s.r.fp + value) := by
    show BinOp.apply .add .W64 (env.load 0 56 8) (env.load 5 4 4) = _
    rw [hFp, hVal]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hCellN : (BitVec.ofNat 64 (s.r.fp + value)).toNat = s.r.fp + value := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 4 4))
      (.lit 268435456)).eval env = decide (s.r.fp + value < maxCells) := by
    show CmpOp.apply .ult .W64 _ _ = _
    rw [hCell]
    simp only [CmpOp.apply, low_W64, BitVec.ult, hCellN, Sym.eval, BitVec.toNat_ofNat, maxCells]
    rfl
  -- `len` is `1`, `2` or `3` (`hintWF`): the limbs' slice bound holds.
  have hLen : env.load 5 12 4 = BitVec.ofNat 64 len := load_of_wordAt (o := 12) hb5 hF.2.2
  have hdead : ((SBool.not (.cmp .ult .W32 (.bin .sub .W32 (.load 5 12 4) (.lit 1)) (.lit 2))).and
      (.not (.cmp .eq .W32 (.bin .sub .W32 (.load 5 12 4) (.lit 1)) (.lit 2)))).eval env ≠ true := by
    obtain ⟨h1, h3⟩ : 1 ≤ len ∧ len ≤ 3 := H.wf
    simp only [SBool.eval, Sym.eval, hLen]
    obtain rfl | rfl | rfl : len = 1 ∨ len = 2 ∨ len = 3 := by omega
    all_goals decide
  have hpc0 : (⟨m, Host.addrOf (k + 893)⟩ : MachineState).pc = Host.addrOf (k + 893) := rfl
  refine walk_then hpl wEnt hwf ⟨rfl, trivial, trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨_, ⟨hc, _⟩, _⟩ ↦ (hdead hc).elim,
      fun st ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ .done _ (.inr ?_),
      fun st ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  all_goals
    obtain ⟨hmem, hrax, hrbx, hrbp, hr14, hrsp⟩ := ent_leaf
    have hd : st.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmem
    have hr : ∀ r v, wEnt.S1.reg r = some v → reg st.data r = v.eval env := hm'.regs
    refine ⟨hd, ?_, hm'.df, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show rspOf st.data = reg st.data .rsp from rfl, hr .rsp _ hrsp, H.on.rsp]
      exact (eval_ptr (c.env_base_fixed _ _ _ _ c.fixedRegs_frame) 8).trans
        (BitVec.sub_add_cancel _ _)
    · exact hr .rbx _ hrbx
    · rw [hr .rbp _ hrbp, H.rbp]
      have e := eval_ptr (env := env) (c.env_base_fixed m (hintEx hp i) [5] (entRet k) (j := 2) rfl) 0
      simp only [Nat.cast_zero] at e
      rw [e]; simp
    · rw [hr .r14 _ hr14, H.r14]
      have e := eval_ptr (env := env) hr5 0
      simp only [Nat.cast_zero] at e
      rw [e]; simp [hintAt]
    · rw [hr .rax _ hrax]; exact hCell
  · have hc' : _ = true := hc
    rw [hlt] at hc'
    exact .inl ⟨hpc, of_decide_eq_true hc'⟩
  · have hc' : _ = false := hc
    rw [hlt] at hc'
    exact .inr ⟨hpc, Nat.le_of_not_lt (of_decide_eq_false hc')⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
