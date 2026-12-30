module

public import ProverX64V3Clmul.Execute.WalkMem.Top
public meta import ProverX64V3Clmul.Execute.WalkMem.Top
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s hint loop's next hint (x86-64)

`.LBB484_26` (directive 242): the hint's index (slot `448`) one more, the `Mem` reloaded (slot
`8`), `m.hint(None)` (the hint name's pointer at the `Mem`'s `744` zeroed), then the dispatch
(`.LBB484_544`, 3251) when the index reaches the hints' count (slot `1016`), else the body
(`.LBB484_27`, 249). `next_step`: from `NextSt`, `TopSt` of the next hint or `DispSt`
(`Pieces.next`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (hintStep)
open ProverX64V3Clmul.Execute.Word (add64_eval ofNat_inj)

@[expose] public section

/-- The next index, as the code forms it. -/
def nextI : Sym := .bin .add .W64 (.load 0 456 8) (.lit 1)

/-- The index against the count. -/
def nextC : SBool := .cmp .eq .W64 nextI (.load 0 1024 8)

/-- The next hint's write range: the hint name's pointer. -/
def nextLim : List (Nat × Nat × Nat) := [(2, 744, 752)]

end

set_option Elab.async false

sym_walk wNext := run ExecuteMem.code jt [3251, 249] 242 (handlerS [] [] [] [])

public section

/-- **The leaves**: the dispatch where the next index is the count, else the body. -/
theorem next_leaves : run ExecuteMem.code jt [3251, 249] 242 (handlerS [] [] [] []) =
    some [⟨[(nextC, true)], wNext.S0, .at 3251⟩, ⟨[(nextC, false)], wNext.S0, .at 249⟩] := by
  rw [wNext]; rfl

/-- The leaves' state: the name's pointer zeroed; RDX the next index, RBP the `Mem`. -/
theorem next_leaf : wNext.S0.mem = [⟨2, 744, 8, .lit 0⟩] ∧ wNext.S0.reg .rdx = some nextI ∧
    wNext.S0.reg .rbp = some (.ptr 2 0) ∧ wNext.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- Its writes lie in `nextLim`, which the spills allow, the hint loop's locals kept. -/
theorem next_lim : writesWithin wNext.S0 nextLim = true ∧ frameFree true [] nextLim = true := by
  decide +kernel

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **The next hint**: from `NextSt`, the body of the next hint or the dispatch. -/
theorem next_step {W : Prop} (hpl : Placed ExecuteMem.code k) {s0 : LS} {i : Nat} {st : MachineState}
    (h : NextSt k c a L s0 i st) :
    Eventually (step1 Host.exe)
      (fun st ↦ TopSt k c a L s0 (i + 1) st ∨ DispSt k c a L s0 st ∨ WStop W c a st) st := by
  obtain ⟨hpc, s, l, hp, sp, hi, pass, hl, hup, same, ptrs, hon, hit, hloop, acc⟩ := h
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] [] []) st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hsl : ∀ o, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := fun o ↦ by
    simpa using (c.slot_add o 0).symm
  have hslot : ∀ {o v : Nat}, WordAt st.data.dmem (c.slot o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun {o _} hw ↦ load_of_wordAt hb0 (by rw [hsl o]; exact hw)
  obtain ⟨w448, w1016, w744, w968⟩ := hloop
  have hn : l.hints.length < 2 ^ 64 := by have := lt_of_wordAt w1016; simpa using this
  have hI : nextI.eval env = BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (env.load 0 (448 + 8) 8) (BitVec.ofNat 64 1) = _
    rw [hslot w448, add64_eval, ← BitVec.ofNat_add]
  have hC : nextC.eval env = decide (i + 1 = l.hints.length) := by
    show (BinOp.apply .add .W64 (env.load 0 (448 + 8) 8) (BitVec.ofNat 64 1) ==
      env.load 0 (1016 + 8) 8) = _
    rw [hslot w448, hslot w1016, add64_eval, ← BitVec.ofNat_add]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ofNat_inj (by omega) hn]
  obtain ⟨hmem, hrdx, hrbp, hrsp⟩ := next_leaf
  -- What both leaves keep.
  have common : ∀ {st' : MachineState}, Match env wNext.S0 st'.data →
      On c s L st'.data ∧ IterLocals c s0.r.pc s0.r.steps s0.r.fp st'.data.dmem ∧
        HintLoop c i l.hints.length hp sp st'.data.dmem ∧ Acc c a s [] st'.data ∧
        reg st'.data .rbp = c.ma ∧ reg st'.data .rdx = BitVec.ofNat 64 (i + 1) := by
    intro st' hm'
    obtain ⟨hon', hkeep, hstep⟩ := hon.leaf hwf hm' hrsp next_lim.1 next_lim.2
    refine ⟨hon', hit.keep hkeep, HintLoop.keep ⟨w448, w1016, w744, w968⟩ hkeep,
      acc.step hon hstep, ?_, ?_⟩
    · rw [show reg st'.data .rbp = _ from hm'.regs _ _ hrbp]
      have h := eval_ptr (env := env) (c.env_base_fixed st.data [] [] 0 (j := 2) rfl) 0
      simp only [Nat.cast_zero] at h
      rw [h]; simp
    · rw [show reg st'.data .rdx = _ from hm'.regs _ _ hrdx, hI]
  refine walk_then hpl next_leaves hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · -- the last hint: the dispatch
    have he : i + 1 = l.hints.length := of_decide_eq_true (hC.symm.trans hc)
    obtain ⟨hon', hit', -, acc', hrbp', -⟩ := common hm'
    refine .done _ (.inr (.inl ⟨hpc', s, pass, ?_, same, hon', hit', hrbp', acc'⟩))
    rw [hintsAt_of hl, ← hintsUpTo_all, ← he]
    exact hup
  · -- another hint: the body
    have he : i + 1 ≠ l.hints.length := of_decide_eq_false (hC.symm.trans hc)
    obtain ⟨hon', hit', ⟨-, w1016', w744', w968'⟩, acc', hrbp', hrdx'⟩ := common hm'
    exact .done _ (.inl ⟨hpc', s, l, hp, sp, by omega, pass, hl, hup, same, ptrs, hon', hit',
      w1016', w744', w968', hrdx', hrbp', acc'⟩)

end

end ProverX64V3Clmul.Execute.WalkMem
