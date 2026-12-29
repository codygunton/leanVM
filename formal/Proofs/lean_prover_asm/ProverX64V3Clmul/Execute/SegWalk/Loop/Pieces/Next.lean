module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Run
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn
public import ProverX64V3Clmul.Execute.Word
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s hint loop's next hint (x86-64)

`.LBB520_30` (directive 250): the hint's index (slot `112`) one more, the segment reloaded (slot
`0`), then the dispatch (`.LBB520_806`, 4470) when the index reaches the hints' count (slot `792`),
else the body (`.LBB520_31`, 256). It writes nothing. `next_piece`: from `NextSt`, `TopSt` of the
next hint or `DispSt` (`Pieces.next`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.Word (add64_eval ofNat_inj)
open ProverX64V3Clmul.Execute.SegRun (segBytes)

@[expose] public section

/-- The walk's branch: `je .LBB520_806`. -/
def nextJt : List (Nat × Nat) := [(255, 4470)]

/-- The next index, as the code forms it. -/
def nextI : Sym := .bin .add .W64 (.load 0 120 8) (.lit 1)

/-- The next index against the count. -/
def nextC : SBool := .cmp .eq .W64 nextI (.load 0 800 8)

end

set_option Elab.async false

sym_walk wNext := run code nextJt [4470, 256] 250 (handlerS [] [] [] [])

public section

/-- **The leaves**: the dispatch where the next index is the count, else the body. -/
theorem next_leaves : run code nextJt [4470, 256] 250 (handlerS [] [] [] []) =
    some [⟨[(nextC, true)], wNext.S0, .at 4470⟩, ⟨[(nextC, false)], wNext.S0, .at 256⟩] := by
  rw [wNext]; rfl

/-- The leaves' state: no write; RSI the next index, R10 the segment, RSP and R15 kept. -/
theorem next_leaf : wNext.S0.mem = [] ∧ wNext.S0.reg .rsi = some nextI ∧
    wNext.S0.reg .r10 = some (.ptr 4 0) ∧ wNext.S0.reg .rsp = some (.ptr 0 8) ∧
    wNext.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

/-- **The next hint**: from `NextSt`, the body of the next hint or the dispatch. -/
theorem next_piece (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {s0 : LS} {i : Nat} {st : MachineState}
    (h : NextSt k c a s0 i st) :
    Eventually E.tr
      (fun st ↦ TopSt k c a s0 (i + 1) st ∨ DispSt k c a s0 st ∨ E.Stp st) st := by
  obtain ⟨hpc, s, l, hi, pass, hl, hup, hks, hrows, hon, acc, hit, hloop⟩ := h
  have hL := hCI.loopIn hon acc.toAcc (pass.mem.hints hup)
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] [] []) st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hslot : ∀ {o v : Nat}, WordAt st.data.dmem (c.slot o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun {o _} hw ↦ LoopEnv.load_of_wordAt hb0 (by rw [c.slot_eq]; exact hw)
  obtain ⟨w112, w792, w472, w512⟩ := hloop
  have hn : l.hints.length < 2 ^ 64 := by
    have := LoopEnv.lt_of_wordAt w792; simpa using this
  have hI : nextI.eval env = BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (env.load 0 (112 + 8) 8) (BitVec.ofNat 64 1) = _
    rw [hslot w112, add64_eval, ← BitVec.ofNat_add]
  have hC : nextC.eval env = decide (i + 1 = l.hints.length) := by
    show (BinOp.apply .add .W64 (env.load 0 (112 + 8) 8) (BitVec.ofNat 64 1) ==
      env.load 0 (792 + 8) 8) = _
    rw [hslot w112, hslot w792, add64_eval, ← BitVec.ofNat_add]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ofNat_inj (by omega) hn]
  obtain ⟨hmem, hrsi, hr10, hrsp, hr15⟩ := next_leaf
  have hown : s.mem.seg.own = a.x0.2.2.1.own := (hintsUpTo_grows hup).1.trans pass.own
  -- What both leaves keep: the loop's state, memory, R10 the segment, RSI the next index.
  have common : ∀ {st' : MachineState}, Match env wNext.S0 st'.data →
      On c s st'.data ∧ AccR c a s0 s st'.data ∧ st'.data.dmem = st.data.dmem ∧
        reg st'.data .r10 = c.sa ∧ reg st'.data .rsi = BitVec.ofNat 64 (i + 1) := by
    intro st' hm'
    obtain ⟨hon', hstep, -⟩ := hon.leaf hwf hm' hrsp hr15 (lim := [])
      (by simp [writesWithin, hmem]) (by decide)
    refine ⟨hon', acc.step hon hown hstep
      (hon.leaf_rows hwf hm' (lim := []) (b := true) (by simp [writesWithin, hmem]) (by decide)) hon' rfl, hm'.dmem_eq_ro hwf hmem, ?_, ?_⟩
    · rw [show reg st'.data .r10 = _ from hm'.regs _ _ hr10]
      have := LoopEnv.env_ptr (m := st.data) (ex := []) (ro := []) (ret := 0) (fixed := c.loopRegs)
        (j := 4) (r := (c.sa, segBytes)) rfl 0
      simp only [Nat.cast_zero] at this
      rw [show (Sym.ptr 4 0).eval env = c.sa + BitVec.ofNat 64 0 from this]
      simp
    · rw [show reg st'.data .rsi = _ from hm'.regs _ _ hrsi, hI]
  refine (hL.fixed hR).walk hR hpl next_leaves hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · -- the last hint: the dispatch
    have he : i + 1 = l.hints.length := of_decide_eq_true (hC.symm.trans hc)
    obtain ⟨hon', acc', hd, hr10', -⟩ := common hm'
    refine .done _ (.inr (.inl ⟨hpc', s, pass, ?_, hks, hrows, hon', acc', hd ▸ hit, hr10'⟩))
    rw [hintsAt_of hl, ← hintsUpTo_all, ← he]
    exact hup
  · -- another hint: the body
    have he : i + 1 ≠ l.hints.length := of_decide_eq_false (hC.symm.trans hc)
    obtain ⟨hon', acc', hd, hr10', hrsi'⟩ := common hm'
    exact .done _ (.inl ⟨hpc', s, l, by omega, pass, hl, hup, hks, hrows, hon', acc', hd ▸ hit,
      hd ▸ w792, hd ▸ w472, hd ▸ w512, hrsi', hr10'⟩)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.next_piece

end ProverX64V3Clmul.Execute.SegWalk.Loop
