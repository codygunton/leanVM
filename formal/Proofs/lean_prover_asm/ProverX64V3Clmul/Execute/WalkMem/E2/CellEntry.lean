module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Walks
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# `walk::<Mem>`'s hint handlers (x86-64): the value's cell at the entry

`BitDecomposeExp` (`.LBB484_176`, 1055) and `DigitDecomposeExp` (`.LBB484_43`, 343), and
`WindowsExp` past its assert (`.LBB484_63`, 454), begin alike: `movl 4(%r14), %eax`,
`addq 48(%rsp), %rax`, `cmpq $268435456, %rax`, `jb`: the value's cell `fp + value` (`value` the
hint's `u32` at `4`, `fp` slot `48`) checked against `MAX_CELLS`. `cell_entry`: from the entry in
`HintPre`, a walk of that shape (`CellWalk`) ends in `AtCellAt`, nothing written, RAX the cell, at
`iOk` below `MAX_CELLS` or at `iErr` at or past it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint maxCells)

@[expose] public section

/-- The cell `fp + value` the entry computes: slot `48` (region `0`'s `56`) plus the hint's `4`. -/
def cellS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 4 4)

/-- `jb` below `MAX_CELLS`. -/
def cellC : SBool := .cmp .ult .W64 cellS (.lit 268435456)

/-- **Past the cell's check**: memory and RSP, RBX, RBP, R14 as at the entry `m`, RAX the cell;
at `iOk` with the cell below `MAX_CELLS`, or at `iErr` with it at or past. -/
def AtCellAt [Host] (k iOk iErr : Nat) (m : MachineData) (cell : Nat) (st : MachineState) : Prop :=
  st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
    reg st.data .rbx = reg m .rbx ∧ reg st.data .rbp = reg m .rbp ∧
    reg st.data .r14 = reg m .r14 ∧ reg st.data .rax = BitVec.ofNat 64 cell ∧
    ((st.pc = Host.addrOf (k + iOk) ∧ cell < maxCells) ∨
      (st.pc = Host.addrOf (k + iErr) ∧ maxCells ≤ cell))

/-- **The entry's walk**: from `hintS` at `i0`, nothing written, RAX the cell, RBX, RBP, R14, RSP
kept; at `iOk` if `cellC`, else at `iErr`. -/
def CellWalk (i0 iOk iErr : Nat) : Prop :=
  ∃ S : SState, run ExecuteMem.code jt [iErr, iOk] i0 hintS =
      some [⟨[(cellC, true)], S, .at iOk⟩, ⟨[(cellC, false)], S, .at iErr⟩] ∧
    S.mem = [] ∧ S.reg .rax = some cellS ∧ S.reg .rbx = some (.reg .rbx) ∧
    S.reg .rbp = some (.ptr 2 0) ∧ S.reg .r14 = some (.ptr 5 0) ∧ S.reg .rsp = some (.ptr 0 8)

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {h : RHint}

/-- **The value's cell at the entry**: from `HintPre` at `i0`, the hint's `value` at `4`, a
`CellWalk` takes the machine to `AtCellAt` of `fp + value`. -/
theorem cell_entry (hpl : Placed ExecuteMem.code k) {i0 iOk iErr : Nat}
    (hw : CellWalk i0 iOk iErr) (H : HintPre c s L i n hp sp h sid m) {value : Nat}
    (hval : WordAt m.dmem (hintAt hp i + 4#64) 4 value) :
    Eventually (step1 Host.exe) (AtCellAt k iOk iErr m (s.r.fp + value))
      ⟨m, Host.addrOf (k + i0)⟩ := by
  obtain ⟨S, hw, hmem, hrax, hrbx, hrbp, hr14, hrsp⟩ := hw
  set env := c.env m (hintEx hp i) [5] 0 with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hfpLt : s.r.fp < 2 ^ 32 := by
    have := lt_of_wordAt H.on.held.fp; simpa using this
  have hvLt : value < 2 ^ 32 := by
    have := lt_of_wordAt hval; simpa using this
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    load_of_wordAt (o := 56) hb0 (by
      have e : c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 := by
        simpa using (c.slot_add 48 0).symm
      rw [e]; exact H.iter.2.2.2.2.1)
  have hVal : env.load 5 4 4 = BitVec.ofNat 64 value := load_of_wordAt (o := 4) hb5 hval
  have hCell : cellS.eval env = BitVec.ofNat 64 (s.r.fp + value) := by
    show BinOp.apply .add .W64 (env.load 0 56 8) (env.load 5 4 4) = _
    rw [hFp, hVal]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hCellN : (BitVec.ofNat 64 (s.r.fp + value)).toNat = s.r.fp + value := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : cellC.eval env = decide (s.r.fp + value < maxCells) := by
    show CmpOp.apply .ult .W64 _ _ = _
    rw [hCell]
    simp only [CmpOp.apply, low_W64, BitVec.ult, hCellN, Sym.eval, BitVec.toNat_ofNat, maxCells]
    rfl
  have hpc0 : (⟨m, Host.addrOf (k + i0)⟩ : MachineState).pc = Host.addrOf (k + i0) := rfl
  -- Both leaves: memory, RSP and the kept registers as at the entry, RAX the cell.
  have leaf : ∀ st : MachineState, Match env S st.data →
      st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
        reg st.data .rbx = reg m .rbx ∧ reg st.data .rbp = reg m .rbp ∧
        reg st.data .r14 = reg m .r14 ∧ reg st.data .rax = BitVec.ofNat 64 (s.r.fp + value) := by
    intro st hm'
    have hr : ∀ r v, S.reg r = some v → reg st.data r = v.eval env := hm'.regs
    refine ⟨hm'.dmem_eq_ro hwf hmem, ?_, hm'.df, hr .rbx _ hrbx, ?_, ?_, (hr .rax _ hrax).trans hCell⟩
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
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ .done _ ?_, fun st ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ .done _ ?_, trivial⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leaf st hm'
    have hc' : cellC.eval env = true := hc
    rw [hlt] at hc'
    exact ⟨h1, h2, h3, h4, h5, h6, h7, .inl ⟨hpc, of_decide_eq_true hc'⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leaf st hm'
    have hc' : cellC.eval env = false := hc
    rw [hlt] at hc'
    exact ⟨h1, h2, h3, h4, h5, h6, h7, .inr ⟨hpc, Nat.le_of_not_lt (of_decide_eq_false hc')⟩⟩

#guard_axioms cell_entry

end

end ProverX64V3Clmul.Execute.WalkMem.E2
