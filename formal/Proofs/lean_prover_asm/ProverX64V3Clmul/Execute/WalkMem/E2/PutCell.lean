module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.Store
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# `walk::<Mem>`'s inlined `Machine::put` of one cell (x86-64)

`put_cell`: one copy of the inlined `Machine::put` (`execute.rs:688`, its directives `PutCode`,
its walks checked by `PutStates`' checks), from its lookup (the cell `a` below `used`) or from its
`Mem::grow` block (`a` at or past it), with the word `v` at the frame's slot `q`, reaches a stop,
the error exit with the error at the walk's result (`Mem::conflict`'s, or `Mem::spread`'s), or one
of the handler's continuations with the loop at the `Mem` the model's `put a v` gives (`PutSt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (maxCells Cell Fault)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {hl : Bool}

/-- **A handler's state around a put**, from the loop at `s0` at the handler's entry `m0` and the
put's start `m1`: at `m` the loop at `s` (`On`), a step from `m0`, the locals kept since `m0`, `s`
but for the `Mem`, the runtime and `TABLE` the entry's; the registers `rs` and the frame above `R`
but `144(%rsp)`'s 104 bytes (the calls' result) as at `m1`. -/
structure PutSt (c : Ctx) (hl : Bool) (s0 : LS) (L : Nat) (m0 : MachineData) (rs : List Reg64)
    (m1 : MachineData) (s : LS) (m : MachineData) : Prop where
  on0 : On c s0 L m0
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsLocals c hl m0 m
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  regs : ∀ x ∈ rs, reg m x = reg m1 x
  frame : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) errBytes p →
    m.dmem.get? p = m1.dmem.get? p

/-- **Past a put** of `v` at cell `a`, the loop at `s` at the put's start `m1`: a stop; the error
exit (7658) with the error at the result, its blocks new and none of the loop's, `put` failing; or
a continuation (`iN`, `iN2`) with the loop at `put`'s `Mem`, the registers `rm` the `Mem`'s. -/
def PutPost (c : Ctx) (k : Nat) (hl : Bool) (s0 : LS) (L : Nat) (m0 : MachineData) (P : PutCode)
    (m1 : MachineData) (s : LS) (a : Nat) (v : E) (st : MachineState) : Prop :=
  AtStop st ∨
  (st.pc = Host.addrOf (k + 7658) ∧ KeepsLocals c hl m0 st.data ∧
    ∃ (s' : LS) (eb : List Region) (f : Fault), On c s' L st.data ∧ Step c s0 s' eb m0 st.data ∧
      ErrAt st.data.dmem c.res eb ∧ (∀ b ∈ eb, b ∉ s'.blocks) ∧ s.mem.put a v = .error f ∧
      s'.ks = s0.ks ∧ s'.es = s0.es) ∨
  ((st.pc = Host.addrOf (k + P.iN) ∨ st.pc = Host.addrOf (k + P.iN2)) ∧
    ∃ s' : LS, PutSt c hl s0 L m0 P.rs m1 s' st.data ∧ s.mem.put a v = .ok s'.mem ∧
      ∀ x ∈ P.rm, reg st.data x = c.ma)

/-- **One inlined put** (`PutCode` `P`, its walks given and checked): from its lookup with the
cell `a` below `used`, or from its `Mem::grow` block with `a` at or past it, the machine at `m1`
in `PutSt` with the loop at `s`, `a` in `r` and `rr`, the `Mem` in `mr`, the word `v` at the
frame's `q` and the lookup's comparands its lanes: `PutPost`. -/
theorem put_cell (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {P : PutCode} (hP : P.wf = true)
    {SG : SState} (hwG : run code jt [] P.iG putS0 = some [⟨[], SG, .call memGrowLabel P.jG⟩])
    (hcG : growOk P hl SG = true)
    {SGR : SState} (hwGR : run code jt [P.iL] P.jG putS0 = some [⟨[], SGR, .at P.iL⟩])
    (hcGR : quietLeaf (P.rs ++ P.rl) SGR = true)
    {lvL : List Leaf} (hwL : run code jt [P.iA, P.iC] P.iL (lookS P.mr P.r) = some lvL)
    (hcL : lvL.all (lookLeafOk P) = true)
    {SC : SState} (hwC : run code jt [] P.iC putS0 = some [⟨[], SC, .call memConflictLabel P.jC⟩])
    (hcC : errCallOk P hl SC = true)
    {lvCR : List Leaf} (hwCR : run code jt [P.iCok, P.iSt] P.jC putS0 = some lvCR)
    (hcCR : lvCR.all (confRetOk P hl) = true)
    {SSt : SState} (hwSt : run code jt [P.iE] P.iSt putS0 = some [⟨[], SSt, .at P.iE⟩])
    (hcSt : copiesAt SSt.mem 0 760 95 472 = true ∧
      writesWithin SSt [(0, 760, 855)] = true ∧ frameFree true [] [(0, 760, 855)] = true ∧
      SSt.reg P.ra = some (.reg P.ra) ∧ SSt.reg P.rb = some (.reg P.rb) ∧
      SSt.reg .rsp = some (.ptr 0 8))
    {SE : SState} (hwE : run code jt [7658] P.iE putS0 = some [⟨[], SE, .at 7658⟩])
    (hcE : (∀ i < 8, findWrite 1 (0 + i) SE.mem = some (.reg P.ra, i)) ∧
      findWrite 1 8 SE.mem = some (.un .trunc .W8 (.reg P.rb), 0) ∧
      copiesAt SE.mem 1 9 95 760 = true ∧ writesWithin SE [(1, 0, 104)] = true ∧
      SE.reg .rsp = some (.ptr 0 8))
    {lvA : List Leaf} (hwA : run code jt [P.iN] P.iA putS0 = some lvA)
    (hcA : lvA.all (afterLeafOk P hl) = true)
    {lvSR : List Leaf} (hwSR : run code jt [P.iE, P.iN2] P.jS putS0 = some lvSR)
    (hcSR : lvSR.all (spreadRetOk P hl) = true)
    {s0 s : LS} {m0 m1 : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s m1) {a : Nat} {v : E}
    (ha : a < maxCells) (hr : reg m1 P.r = BitVec.ofNat 64 a)
    (hrr : reg m1 P.rr = BitVec.ofNat 64 a) (hmr : reg m1 P.mr = c.ma)
    (hv : WordE m1.dmem (c.slot P.q) v)
    (he : P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat ∧
      P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat ∧
      P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat)
    {i : Nat} (hi : (i = P.iL ∧ a < s.mem.used) ∨ (i = P.iG ∧ s.mem.used ≤ a)) :
    Eventually (step1 Host.exe) (PutPost c k hl s0 L m0 P m1 s a v) ⟨m1, Host.addrOf (k + i)⟩ := by
  sorry

end

end ProverX64V3Clmul.Execute.WalkMem.E2
