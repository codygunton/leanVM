module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Heap
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): `HintOk`

`hintOk_bitDecompose`: from `HintPre` at the handler's entry (`.LBB484_71`, `jtTarget 0 9 = 484`),
`HintPost`. The entry (`entry_step`), the value's cell past `MAX_CELLS` (`err_step`) or
`Mem::get` (`get_step`), `bits_base` (`stack_step`, `heap_step`), the loop's start (`w2100`:
`nbits = 0` to 242, else the head with `j = 0`), the loop (`loop_run` of `body_step`), and the
model (`runHint_bitDecompose`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new` and `heap_base::<Mem>` (`MemHeapBaseSpec`); the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putEach runHint bitsBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The loop's start** (2100): `nbits = 0`, the handler's end (242); else the loop's head at
bit `0`. -/
theorem start_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {x0 : Mem GPow} {v : E}
    {bb nbits : Nat} (hbb : bb + nbits ≤ maxCells) {st : MachineState}
    (hA : AtStart c k s L m x0 v bb nbits st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m x0 v bb nbits 0 st' ∨
      EndAt c k s L m (putEach x0 bb nbits (bitOf v)) st') st := by
  obtain ⟨hpc, s1, hon, hstep, kl, hx0, hr, hsame, h112, h120, h96, hrbx, hrdx⟩ := hA
  have hbb32 : bb < 2 ^ 32 := by unfold maxCells at hbb; omega
  have hn32 : nbits < 2 ^ 32 := by unfold maxCells at hbb; omega
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨hS, hff, h728, hrbp1⟩ := w2100_leaf
  have hzC : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      decide (nbits = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs .rbx) (env.regs .rbx))
      (BitVec.ofNat 64 0) = _
    rw [show env.regs .rbx = BitVec.ofNat 64 nbits from hrbx]
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
    by_cases h0 : nbits = 0
    · subst h0; decide
    · rw [decide_eq_false h0, beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
  -- A leaf: the loop still at `s1`, a step from `m`; `bb` at slot `1408`; the word kept.
  have leaf : ∀ S ∈ [w2100.S0, w2100.S1], ∀ st1 : MachineState, Match env S st1.data →
      On c s1 L st1.data ∧ Step c s s1 [] m st1.data ∧ KeepsLocals c true m st1.data ∧
        WordAt st1.data.dmem (c.slot 1408) 8 bb ∧
        WordAt st1.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
        WordAt st1.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
        WordAt st1.data.dmem (c.slot 96) 8 v.c2.lane.toNat := by
    intro S hSm st1 hm1
    obtain ⟨hww, h1416, hrsp, -⟩ := hS S hSm
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    have keep : ∀ {o w : Nat}, o + 16 ≤ 728 → WordAt st.data.dmem (c.slot o) 8 w →
        WordAt st1.data.dmem (c.slot o) 8 w := fun ho hw ↦
      hon.slot_kept hwf hm1 hww (by simp) (by have : frameBytes = 2696 := rfl; omega) (by decide)
        (by simp [w2100Lim]; omega) hw
    refine ⟨hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1, ?_, keep (by decide) h112,
      keep (by decide) h120, keep (by decide) h96⟩
    have := Match.slotWord hm1 hb0 (o := 1408) (by decide) h1416
    rwa [trunc_eval (show (Sym.reg .rdx).eval env = _ from hrdx) hbb32,
      E1.toNat_ofNat_lt (by omega)] at this
  refine walk_then hpl w2100 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `nbits = 0`: no bits.
    have h' : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      true := hc1
    rw [hzC] at h'
    have h0 : nbits = 0 := of_decide_eq_true h'
    obtain ⟨hon1, hst1, kl1, -⟩ := leaf _ (by simp) st1 hm1
    subst h0
    exact .done _ (.inr (.inl ⟨kl1, .inl ⟨hpc1, s1, hon1, hst1, by rw [hx0]; rfl, hr, hsame⟩⟩))
  · have h' : ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      false := hc1
    rw [hzC] at h'
    have h0 : nbits ≠ 0 := of_decide_eq_false h'
    obtain ⟨hon1, hst1, kl1, h1408, l112, l120, l96⟩ := leaf _ (by simp) st1 hm1
    have h720 := Match.slotWord hm1 hb0 (o := 720) (by decide) h728
    rw [trunc_eval (show (Sym.reg .rbx).eval env = _ from hrbx) hn32,
      E1.toNat_ofNat_lt (by omega)] at h720
    refine .done _ (.inl ⟨hpc1, by omega, s1, hon1, hst1, kl1, by rw [hx0]; rfl, hr, hsame,
      l112, l120, l96, h1408, h720, ?_⟩)
    exact hm1.regs .rbp _ hrbp1

/-- **`BitDecompose`'s handler** (`RHint`'s tag `9`), given the callees' contracts. -/
theorem hintOk_bitDecompose {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) (hH : MemHeapBaseSpec rt S) : HintOk K rt S 9 := by
  have hbaby := babyBlocksPos
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨value, bits, nbits, rfl⟩ : ∃ value bits nbits, h = .bitDecompose value bits nbits := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, rfl⟩
  refine (entry_step hpl H).bind fun st0 h0 ↦ ?_
  rcases h0 with hstop | hA
  · exact .done _ (.inr hstop)
  obtain ⟨-, -, -, -, -, -, -, hn, hpc0⟩ := id hA
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_step hpl H hA hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | hG1
    · exact .done _ (.inr hstop)
    have hbits : Eventually (step1 Host.exe)
        (BitsOut c k s L m (s.mem.word (s.r.fp + value)) bits nbits) st1 := by
      cases bits with
      | stack off => exact stack_step hpl hE hbaby H.on rfl hG1
      | heap ptr => exact heap_step hpl hE hH hbaby H rfl hG1
    refine hbits.bind fun st2 h2 ↦ ?_
    have hrun : ∀ {res : Except Fault (Mem GPow)} {bbr : Except Fault (Nat × Mem GPow)},
        bitsBase s.mem s.r.fp bits nbits = bbr →
        (match bbr with
          | .error e => Except.error e
          | .ok (bb, m') => putEach m' bb nbits (bitOf (s.mem.word (s.r.fp + value)))) = res →
        runHint s.mem s.r (.bitDecompose value bits nbits) sid = res.map (·, s.r) := by
      intro res bbr hb hres
      rw [runHint_bitDecompose, hb, ← hres]
      simp only [hlt, ↓reduceIte]
      rcases bbr with e | ⟨bb, m'⟩ <;> rfl
    rcases h2 with ⟨bb, x0, hbb, hS2⟩ | ⟨f, hbb, hend⟩ | hstop
    · have hle := bitsBase_ok_le hbb
      refine ((start_step hpl H.on hle hS2).bind fun st3 h3 ↦ ?_).mono
        fun st4 (h4 : EndAt c k s L m _ st4) ↦ h4.post (hrun hbb rfl)
      rcases h3 with h3 | h3
      · exact loop_run (body_step put_cell hpl hG hC hSp H.on hn hle) 0 st3 h3
      · exact .done _ h3
    · exact .done _ (hend.post (hrun hbb rfl))
    · exact .done _ (.inr hstop)
  · exact err_step hpl hE hbaby H hA hpc0 hge


#guard_axioms start_step
#guard_axioms hintOk_bitDecompose

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
