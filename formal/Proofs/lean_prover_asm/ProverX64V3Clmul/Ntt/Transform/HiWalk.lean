module

public import ProverX64V3Clmul.Ntt.HandOver.Loop
public import ProverX64V3Clmul.Ntt.Transform.HaSite
public import ProverX64V3Clmul.Ntt.Transform.TransposeArith
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.HandOver.Site
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the inline loop (1356 to 1414): its walks

With one task or one thread the code calls the sink on its own thread. The loop is a copy of the task closure's loop.

- `inlSite`: the copy as a `HoSite`. The task is in R15, the end in R14, the environment's words at RBX. The frame
region
  is the call's return address and `IN_TASK`'s address at `(%rsp)`: the closure's words lie above, in the same frame,
  and the loop only reads them.
- `inlCode`: its walks. `inl_enter`: from 1356 to the head of the first task (1362).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.HandOver (HoSite HoCode)

set_option Elab.async false

@[expose] public section

/-- **`transform`'s copy of `hand_over`'s task loop.** -/
def inlSite : HoSite where
  head := 1362
  d64 := 1375
  d32 := 1393
  ret := 1411
  exit := 1414
  panic := 1903
  panicRet := 1907
  fsz := 16
  cR := .r15
  bR := .r14
  eR := .rbx
  inc := false

/-- The walks' cuts: the loop's head, the division by zero's panic and the exit. -/
def inlCuts : List Nat := [1362, 1903, 1414]

/-- At 1356: the frame, RSP at its offset `8`. -/
def inlS : SState := init [632] [(.rsp, .ptr 0 8)]

/-- No task. -/
def noTaskB : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)

/-- **The leaf of the walk from 1356**: at the head, the environment's words in RBX, R15 `0`, and no write. -/
def inlGood (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1362) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg .rbx = some (.load 0 176 8)) && decide (lf.S.reg .r15 = some (.lit 0)) &&
    [Reg64.rbp, .r12, .r13, .r14].all (fun r => decide (lf.S.reg r = some (.reg r))) && decide (lf.S.mem = [])

end

sym_walk wInlS := run AdditiveNttF64Transform.code jt inlCuts 1356 inlS
sym_walk wInlH := run AdditiveNttF64Transform.code jt inlCuts 1362 inlSite.headS
sym_walk wInlQ := run AdditiveNttF64Transform.code jt inlCuts 1376 (afterDiv 0 1 wInlH.S2)
sym_walk wInlL := run AdditiveNttF64Transform.code jt inlCuts 1394 (afterDiv 0 1 wInlH.S1)
sym_walk wInlR := run AdditiveNttF64Transform.code jt inlCuts 1411 inlSite.retS
sym_walk wInlP := run AdditiveNttF64Transform.code jt inlCuts 1903 inlSite.retS

public section

/-- **The walks of the inline loop.** -/
def inlCode [Kraken.Labels] : HoCode AdditiveNttF64Transform.code inlSite where
  jt := jt
  cuts := inlCuts
  sP := wInlH.S0
  s32 := wInlH.S1
  s64 := wInlH.S2
  wH := wInlH
  okH := by decide +kernel
  c64 := by decide +kernel
  c32 := by decide +kernel
  lv64 := (run AdditiveNttF64Transform.code jt inlCuts 1376 (afterDiv 0 1 wInlH.S2)).getD []
  w64 := wInlQ.trans (by rw [wInlQ]; rfl)
  ok64 := by rw [wInlQ]; decide +kernel
  lv32 := (run AdditiveNttF64Transform.code jt inlCuts 1394 (afterDiv 0 1 wInlH.S1)).getD []
  w32 := wInlL.trans (by rw [wInlL]; rfl)
  ok32 := by rw [wInlL]; decide +kernel
  lvR := (run AdditiveNttF64Transform.code jt inlCuts 1411 inlSite.retS).getD []
  wR := wInlR.trans (by rw [wInlR]; rfl)
  okR := by rw [wInlR]; decide +kernel
  lvP := (run AdditiveNttF64Transform.code jt inlCuts 1903 inlSite.retS).getD []
  wP := wInlP.trans (by rw [wInlP]; rfl)
  okP := by rw [wInlP]; decide +kernel
  okS := by decide

/-- **From 1356 to the head of the first task**, `B` the frame's base, `e` the environment's words. -/
theorem inl_enter [Host] {k : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    {B e : BitVec 64} (hnw : NoWrap B 632) (hm : Mapped st.data.dmem B 632) (hpc : st.pc = Host.addrOf (k + 1356))
    (hsp : rspOf st.data = B + 8#64) (he : WordAt st.data.dmem (B + BitVec.ofNat 64 176) 8 e.toNat)
    (h14 : 0 < (reg st.data .r14).toNat) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1362) ∧ s.data.dmem = st.data.dmem ∧
      rspOf s.data = B + 8#64 ∧ s.data.df = st.data.df ∧ reg s.data .rbx = e ∧ reg s.data .r15 = BitVec.ofNat 64 0 ∧
      ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg s.data r = reg st.data r) st := by
  have hwf : (Env.ofMachine st.data [(B, 632)]).WF :=
    Env.wf_of ⟨⟨hm, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match (Env.ofMachine st.data [(B, 632)]) inlS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp, trivial⟩ trivial trivial trivial
  have ebad : ∀ x ∈ [(noTaskB, true)], x.1.eval (Env.ofMachine st.data [(B, 632)]) = !x.2 := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r14) (reg st.data .r14)) (BitVec.ofNat 64 0) = false
    rw [cmp_eq_nat]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact decide_eq_false (Nat.pos_iff_ne_zero.mp h14)
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt inlCuts 1356 inlS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk inlGood [(noTaskB, true)] lv = true := ⟨_, wInlS, by decide +kernel⟩
  refine walk_cases hk hw hwf.toWFRo (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf s h' => ?_
  obtain ⟨hms, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok ebad hlf hcs
  simp only [inlGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
  rw [g1] at hpc'
  refine .done _ ⟨hpc', hms.dmem_eq hwf g6, hms.regs .rsp _ g2, hms.df, (hms.regs .rbx _ g3).trans ?_,
    hms.regs .r15 _ g4, fun r hr => hms.regs r _ (of_decide_eq_true (List.all_eq_true.mp g5 r hr))⟩
  exact (ProverX64V3Clmul.Trace.eval_load (env := Env.ofMachine st.data [(B, 632)]) (r := 0) (off := 176) he).trans
    (ProverX64V3Clmul.Trace.ofNat_toNat' _)

end

#guard_axioms inl_enter

end ProverX64V3Clmul.Ntt.Transform
