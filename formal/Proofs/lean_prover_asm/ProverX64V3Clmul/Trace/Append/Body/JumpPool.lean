module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolFree
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.DrowPool
import ProverAsm.Heavy

/-!
# The `JUMP` table's pooled path (x86-64)

The `JUMP` table's pooled code (blocks 570 to 592, and the wake's 604 to 607) meets `DrowPool.Ok`: its own walks have the `MUL`
table's leaves with the labels moved (`jumpOfPool`), and the window's certificate and the wait's table are checked on its own
directives. `jump_poolNext` is `DPool.next` there: from `POOL`'s test to the next table's entry.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `JUMP` table's `POOL`'s test and the lock's block, which the walk does not enter (blocks 570 to 571). -/
def jumpPoolSeg : List Directive :=
  b570 ++ (b571)

/-- The `JUMP` table's attempt at the dispatch lock (blocks 571 to 572). -/
def jumpLockSeg : List Directive :=
  b571 ++ (b572)

/-- The `JUMP` table's guard (blocks 572 to 574). -/
def jumpGuardSeg : List Directive :=
  b572 ++ (b573 ++ (b574))

/-- The `JUMP` table's window's head and `drain`'s call, which the walk does not enter (blocks 574 to 576). -/
def jumpWinSeg : List Directive :=
  b574 ++ (b575 ++ (b576))

/-- The `JUMP` table's release, from the wait's `out` to `resume_unwind`'s call (blocks 582 to 592). -/
def jumpRelSeg : List Directive :=
  b582 ++ (b583 ++ (b584 ++ (b585 ++ (b586 ++ (b587 ++ (b588 ++ (b589 ++ (b590 ++ (b591 ++ (b592))))))))))

/-- The `JUMP` table's labels for the `MUL` table's, in the pooled path. -/
def jumpOfPool (l : Label) : Label :=
  if l = ".LRowSetAppend_193" then ".LRowSetAppend_517"
  else if l = ".LRowSetAppend_198" then ".LRowSetAppend_522"
  else if l = ".LRowSetAppend_199" then ".LRowSetAppend_523"
  else if l = ".LRowSetAppend_200" then ".LRowSetAppend_524"
  else if l = ".LRowSetAppend_202" then ".LRowSetAppend_526"
  else if l = ".LRowSetAppend_203" then ".LRowSetAppend_527"
  else if l = ".LRowSetAppend_669" then ".LRowSetAppend_681"
  else if l = ".LRowSetAppend_671" then ".LRowSetAppend_683"
  else l

/-- The `JUMP` table's pooled path's data. -/
abbrev jumpDP : DrowPool jumpDT :=
  { oPool := b570Offset, oLock := b571Offset, oGuard := b572Offset, oWin := b574Offset, oCall := b576Offset + 4
    oFlag := b607Offset + 1, oRel := b582Offset
    labs := [(".LRowSetAppend_521", b628Offset), (".LRowSetAppend_505", b604Offset), (".LRowSetAppend_506", b606Offset),
      (".LRowSetAppend_507", b607Offset), (".LRowSetAppend_480", b576Offset)]
    segPool := jumpPoolSeg, segLock := jumpLockSeg, segGuard := jumpGuardSeg, segWin := jumpWinSeg, segRel := jumpRelSeg
    f := jumpOfPool }

end

set_option Elab.async false

sym_walk wJumpMPool := run mpoolSeg (jumpTable mpoolSeg) [3] 0 xpoolS
sym_walk wJumpMRel := run mrelSeg (jumpTable mrelSeg) [45] 0 xrelS
sym_walk wJumpPool := run jumpPoolSeg (jumpTable jumpPoolSeg) [3] 0 xpoolS
sym_walk wJumpLock := run jumpLockSeg (jumpTable jumpLockSeg) [7] 0 xlockS
sym_walk wJumpGuard := run jumpGuardSeg (jumpTable jumpGuardSeg) [10] 0 xguardS
sym_walk wJumpWin := run jumpWinSeg (jumpTable jumpWinSeg) [8] 0 xwinS
sym_walk wJumpRel := run jumpRelSeg (jumpTable jumpRelSeg) [45] 0 xrelS

/-- Two walks' ends, the labels moved, compared field by field. -/
local macro "same_walk" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

public section

/-- The window's labels are the code's. -/
theorem jumpDP_labs : jumpDP.labs.all (fun x ↦ decide (Execute.RowSetAppend.code[x.2]? = some (.label x.1))) = true := by
  heavy_decide

/-- The check accepts the window's certificate. -/
theorem jumpDP_check : Open.check jumpDP.cert jumpDP.fin Execute.RowSetAppend.code jumpDP.head 60 (jumpDP.oWin + 8)
    (Open.openSt .r13 [] jumpDP.cert) = true := by
  heavy_decide

/-- The registers at `drain`'s call: the certificate's fixed ones kept, R13 the pool, R12 the frame's word at `F + 8`, RBP
kept. -/
theorem jumpDP_fin : jumpDP.fin.fixed jumpDP.cert = true ∧ jumpDP.fin.regs.lookup .r13 = some (.var 1) ∧
    jumpDP.fin.regs.lookup .r12 = some (.var 108) ∧ jumpDP.fin.regs.lookup .rbp = some (.var 27) := by
  heavy_decide

/-- `QuietKit`'s check accepts the wait. -/
theorem jumpDP_wait : Quiet.check .r13 [8, 24] jumpDP.waitCode 18 (Quiet.start []) = true := by
  heavy_decide

/-- At the wait's end it is over, and the registers are as at the call. -/
theorem jumpDP_waitRegs : jumpDP.waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) ||
    (decide (x.2.ph = .waited) && xwaitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by
  heavy_decide

/-- **The `JUMP` table's code is what `DrowPool.Ok` says**, by its own walks. -/
theorem jumpDP_ok : jumpDP.Ok where
  tab := jumpDT_ok
  ePool := by decide
  eLock := by decide
  eGuard := by decide
  eWin := by decide
  eRel := by decide
  inPool := ⟨isInfixAt_append_of' b570_in_code b570_next b571_in_code, List.cons_ne_nil _ _⟩
  inLock := ⟨isInfixAt_append_of' b571_in_code b571_next b572_in_code, List.cons_ne_nil _ _⟩
  inGuard := ⟨isInfixAt_append_of' b572_in_code b572_next (isInfixAt_append_of' b573_in_code b573_next b574_in_code),
    List.cons_ne_nil _ _⟩
  inWin := ⟨isInfixAt_append_of' b574_in_code b574_next (isInfixAt_append_of' b575_in_code b575_next b576_in_code),
    List.cons_ne_nil _ _⟩
  inRel := ⟨isInfixAt_append_of' b582_in_code b582_next (isInfixAt_append_of' b583_in_code b583_next (isInfixAt_append_of'
    b584_in_code b584_next (isInfixAt_append_of' b585_in_code b585_next (isInfixAt_append_of' b586_in_code b586_next
    (isInfixAt_append_of' b587_in_code b587_next (isInfixAt_append_of' b588_in_code b588_next (isInfixAt_append_of'
    b589_in_code b589_next (isInfixAt_append_of' b590_in_code b590_next (isInfixAt_append_of' b591_in_code b591_next
    b592_in_code))))))))), List.cons_ne_nil _ _⟩
  wPool := wJumpPool.trans (by rw [wJumpMPool]; simp [Leaf.relabel, stopRelabel, jumpOfPool]; same_walk)
  wLock := ⟨_, _, _, wJumpLock, by decide, by decide +kernel, by decide, rfl, rfl, rfl, rfl⟩
  wGuard := ⟨_, _, _, _, wJumpGuard, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  wWin := ⟨_, wJumpWin, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  wRel := wJumpRel.trans (by rw [wJumpMRel]; simp [Leaf.relabel, stopRelabel, jumpOfPool]; same_walk)
  fEnd := by simp [jumpOfPool]
  labs := jumpDP_labs
  check := jumpDP_check
  fixed := jumpDP_fin.1
  fin13 := jumpDP_fin.2.1
  fin12 := jumpDP_fin.2.2.1
  finBp := jumpDP_fin.2.2.2
  waitCheck := jumpDP_wait
  waitRegs := jumpDP_waitRegs
  waitLast := by heavy_decide

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `JUMP` table's pooled path** (x86-64): `DPool.next` at the `JUMP` table's code, from its `POOL` test to the next table's
entry (block 651). -/
theorem jump_poolNext {K0 KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt .jump (tabKr .jump C m) rt S C m σT d0 m0 σL hv l)
    (hfr : LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) {st : MachineState}
    (hs : DPool jumpDT K0 rt S m (tabKr .jump C m) (tblCtx C .jump σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (σF : RtState) (l2 : Nat → BitVec 64 × Nat),
      NextAt .jump .kec (K0 + b651Offset) rt S C m σF l2 stD) st :=
  DPool.next jumpDP_ok hd h hfree hcode hpT h56 hbud hE hfr hs (by decide)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.jumpDP_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.jump_poolNext
