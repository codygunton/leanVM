module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Walks
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the entry

From the handler's entry (`.LBB484_71`, directive 484) in `HintPre`, the walk `wEnt` ends at
`assert!(nbits <= 192)`'s panic (a stop), at the value's cell `fp + value` past `MAX_CELLS` (491),
or below it (503). Nothing is written; RAX is the cell (`entry_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint maxCells)

@[expose] public section

/-- **Past the entry**: memory and RSP, RBX, RBP, R14 as at the entry `m`, RAX the value's cell
`fp + value`, `nbits ≤ 192` (the assert); at 503 with the cell below `MAX_CELLS`, or at 491 with
it at or past. -/
def AtCell [Host] (k : Nat) (m : MachineData) (cell nbits : Nat) (st : MachineState) : Prop :=
  st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
    reg st.data .rbx = reg m .rbx ∧ reg st.data .rbp = reg m .rbp ∧
    reg st.data .r14 = reg m .r14 ∧ reg st.data .rax = BitVec.ofNat 64 cell ∧ nbits ≤ 192 ∧
    ((st.pc = Host.addrOf (k + 503) ∧ cell < maxCells) ∨
      (st.pc = Host.addrOf (k + 491) ∧ maxCells ≤ cell))

/-- **`wEnt`'s cells' leaf** (503 and 491): nothing written; RAX the cell `fp + value`, RBX, RBP,
R14 and RSP kept. -/
theorem ent_leaf : wEnt.S1.mem = [] ∧
    wEnt.S1.reg .rax = some (.bin .add .W64 (.load 0 56 8) (.load 5 4 4)) ∧
    wEnt.S1.reg .rbx = some (.reg .rbx) ∧ wEnt.S1.reg .rbp = some (.ptr 2 0) ∧
    wEnt.S1.reg .r14 = some (.ptr 5 0) ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) := by decide +kernel

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- The walks' return address for `panic_fmt`'s call. -/
def entRet (k : Nat) : BitVec 64 := (Host.addrOf (k + 8078)).toBitVec

/-- **The entry**: from `HintPre` at 484, a stop or `AtCell` of `fp + value`. -/
theorem entry_step (hpl : Placed ExecuteMem.code k) {value : Nat}
    {bits : LeanVM.Prover.Exec.BitsDest} {nbits : Nat}
    (H : HintPre c s L i n hp sp (.bitDecompose value bits nbits) sid m) :
    Eventually (step1 Host.exe)
      (fun st ↦ AtStop st ∨ AtCell k m (s.r.fp + value) nbits st) ⟨m, Host.addrOf (k + 484)⟩ := by
  set env := c.env m (hintEx hp i) [5] (entRet k) with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hF : bitDecomposeFields m.dmem (hintAt hp i) value bits nbits := H.hint.1
  -- The words the walk loads: `fp` zero-extended (slot `48`), `value` and `nbits` (the hint's `4`
  -- and `8`).
  have hfpLt : s.r.fp < 2 ^ 32 := by
    have := lt_of_wordAt H.on.held.fp; simpa using this
  have hvLt : value < 2 ^ 32 := by
    have := lt_of_wordAt hF.1; simpa using this
  have hnLt : nbits < 2 ^ 32 := by
    have := lt_of_wordAt hF.2.1; simpa using this
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    load_of_wordAt (o := 56) hb0 (by
      have e : c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 := by
        simpa using (c.slot_add 48 0).symm
      rw [e]; exact H.iter.2.2.2.2.1)
  have hVal : env.load 5 4 4 = BitVec.ofNat 64 value := load_of_wordAt (o := 4) hb5 hF.1
  have hNb : env.load 5 8 4 = BitVec.ofNat 64 nbits := load_of_wordAt (o := 8) hb5 hF.2.1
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
  have hle : (SBool.cmp .ult .W32 (.load 5 8 4) (.lit 193)).not.eval env =
      decide (192 < nbits) := by
    have hc : CmpOp.apply .ult .W32 (BitVec.ofNat 64 nbits) (BitVec.ofNat 64 193) =
        decide (nbits < 193) := by
      simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := nbits) (by omega), Nat.mod_eq_of_lt (a := nbits) (by omega)]
    simp only [SBool.eval, Sym.eval, hNb, hc]
    by_cases h : nbits < 193 <;> simp [h] <;> omega
  have hpc0 : (⟨m, Host.addrOf (k + 484)⟩ : MachineState).pc = Host.addrOf (k + 484) := rfl
  refine walk_then hpl wEnt hwf ⟨rfl, trivial, trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩),
      fun st ⟨hm', ⟨hc, hn, _⟩, hpc⟩ ↦ .done _ (.inr ?_),
      fun st ⟨hm', ⟨hc, hn, _⟩, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  all_goals
    obtain ⟨hmem, hrax, hrbx, hrbp, hr14, hrsp⟩ := ent_leaf
    have hd : st.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmem
    have hr : ∀ r v, wEnt.S1.reg r = some v → reg st.data r = v.eval env := hm'.regs
    have hn' : _ = false := hn
    rw [hle] at hn'
    refine ⟨hd, ?_, hm'.df, ?_, ?_, ?_, ?_, by simpa using hn', ?_⟩
    · rw [show rspOf st.data = reg st.data .rsp from rfl, hr .rsp _ hrsp, H.on.rsp]
      exact (eval_ptr (c.env_base_fixed _ _ _ _ c.fixedRegs_frame) 8).trans
        (BitVec.sub_add_cancel _ _)
    · exact hr .rbx _ hrbx
    · rw [hr .rbp _ hrbp, H.rbp]
      have e := eval_ptr (env := env)
        (c.env_base_fixed m (hintEx hp i) [5] (entRet k) (j := 2) rfl) 0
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

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
