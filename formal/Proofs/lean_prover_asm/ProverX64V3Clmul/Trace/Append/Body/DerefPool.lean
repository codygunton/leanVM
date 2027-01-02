module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolFree
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.DrowPool
import ProverAsm.Heavy

/-!
# The `DEREF` table's pooled path (x86-64)

The `DEREF` table's pooled code (blocks 440 to 462, and the wake's 474 to 477) meets `DrowPool.Ok`: its own walks have the `MUL`
table's leaves with the labels moved (`derefOfPool`), and the window's certificate and the wait's table are checked on its own
directives. `deref_poolNext` is `DPool.next` there: from `POOL`'s test to the next table's entry.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `DEREF` table's `POOL`'s test and the lock's block, which the walk does not enter (blocks 440 to 441). -/
def derefPoolSeg : List Directive :=
  b440 ++ (b441)

/-- The `DEREF` table's attempt at the dispatch lock (blocks 441 to 442). -/
def derefLockSeg : List Directive :=
  b441 ++ (b442)

/-- The `DEREF` table's guard (blocks 442 to 444). -/
def derefGuardSeg : List Directive :=
  b442 ++ (b443 ++ (b444))

/-- The `DEREF` table's window's head and `drain`'s call, which the walk does not enter (blocks 444 to 446). -/
def derefWinSeg : List Directive :=
  b444 ++ (b445 ++ (b446))

/-- The `DEREF` table's release, from the wait's `out` to `resume_unwind`'s call (blocks 452 to 462). -/
def derefRelSeg : List Directive :=
  b452 ++ (b453 ++ (b454 ++ (b455 ++ (b456 ++ (b457 ++ (b458 ++ (b459 ++ (b460 ++ (b461 ++ (b462))))))))))

/-- The `DEREF` table's labels for the `MUL` table's, in the pooled path. -/
def derefOfPool (l : Label) : Label :=
  if l = ".LRowSetAppend_193" then ".LRowSetAppend_409"
  else if l = ".LRowSetAppend_198" then ".LRowSetAppend_414"
  else if l = ".LRowSetAppend_199" then ".LRowSetAppend_415"
  else if l = ".LRowSetAppend_200" then ".LRowSetAppend_416"
  else if l = ".LRowSetAppend_202" then ".LRowSetAppend_418"
  else if l = ".LRowSetAppend_203" then ".LRowSetAppend_419"
  else if l = ".LRowSetAppend_669" then ".LRowSetAppend_677"
  else if l = ".LRowSetAppend_671" then ".LRowSetAppend_679"
  else l

/-- The `DEREF` table's pooled path's data. -/
abbrev derefDP : DrowPool derefDT :=
  { oPool := b440Offset, oLock := b441Offset, oGuard := b442Offset, oWin := b444Offset, oCall := b446Offset + 4
    oFlag := b477Offset + 1, oRel := b452Offset
    labs := [(".LRowSetAppend_413", b498Offset), (".LRowSetAppend_397", b474Offset), (".LRowSetAppend_398", b476Offset),
      (".LRowSetAppend_399", b477Offset), (".LRowSetAppend_372", b446Offset)]
    segPool := derefPoolSeg, segLock := derefLockSeg, segGuard := derefGuardSeg, segWin := derefWinSeg, segRel := derefRelSeg
    f := derefOfPool }

end

set_option Elab.async false

sym_walk wDerefMPool := run mpoolSeg (jumpTable mpoolSeg) [3] 0 xpoolS
sym_walk wDerefMRel := run mrelSeg (jumpTable mrelSeg) [45] 0 xrelS
sym_walk wDerefPool := run derefPoolSeg (jumpTable derefPoolSeg) [3] 0 xpoolS
sym_walk wDerefLock := run derefLockSeg (jumpTable derefLockSeg) [7] 0 xlockS
sym_walk wDerefGuard := run derefGuardSeg (jumpTable derefGuardSeg) [10] 0 xguardS
sym_walk wDerefWin := run derefWinSeg (jumpTable derefWinSeg) [8] 0 xwinS
sym_walk wDerefRel := run derefRelSeg (jumpTable derefRelSeg) [45] 0 xrelS

/-- Two walks' ends, the labels moved, compared field by field. -/
local macro "same_walk" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

public section

/-- The window's labels are the code's. -/
theorem derefDP_labs : derefDP.labs.all (fun x ↦ decide (Execute.RowSetAppend.code[x.2]? = some (.label x.1))) = true := by
  heavy_decide

/-- The check accepts the window's certificate. -/
theorem derefDP_check : Open.check derefDP.cert derefDP.fin Execute.RowSetAppend.code derefDP.head 60 (derefDP.oWin + 8)
    (Open.openSt .r13 [] derefDP.cert) = true := by
  heavy_decide

/-- The registers at `drain`'s call: the certificate's fixed ones kept, R13 the pool, R12 the frame's word at `F + 8`, RBP
kept. -/
theorem derefDP_fin : derefDP.fin.fixed derefDP.cert = true ∧ derefDP.fin.regs.lookup .r13 = some (.var 1) ∧
    derefDP.fin.regs.lookup .r12 = some (.var 108) ∧ derefDP.fin.regs.lookup .rbp = some (.var 27) := by
  heavy_decide

/-- `QuietKit`'s check accepts the wait. -/
theorem derefDP_wait : Quiet.check .r13 [8, 24] derefDP.waitCode 18 (Quiet.start []) = true := by
  heavy_decide

/-- At the wait's end it is over, and the registers are as at the call. -/
theorem derefDP_waitRegs : derefDP.waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) ||
    (decide (x.2.ph = .waited) && xwaitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by
  heavy_decide

/-- **The `DEREF` table's code is what `DrowPool.Ok` says**, by its own walks. -/
theorem derefDP_ok : derefDP.Ok where
  tab := derefDT_ok
  ePool := by decide
  eLock := by decide
  eGuard := by decide
  eWin := by decide
  eRel := by decide
  inPool := ⟨isInfixAt_append_of' b440_in_code b440_next b441_in_code, List.cons_ne_nil _ _⟩
  inLock := ⟨isInfixAt_append_of' b441_in_code b441_next b442_in_code, List.cons_ne_nil _ _⟩
  inGuard := ⟨isInfixAt_append_of' b442_in_code b442_next (isInfixAt_append_of' b443_in_code b443_next b444_in_code),
    List.cons_ne_nil _ _⟩
  inWin := ⟨isInfixAt_append_of' b444_in_code b444_next (isInfixAt_append_of' b445_in_code b445_next b446_in_code),
    List.cons_ne_nil _ _⟩
  inRel := ⟨isInfixAt_append_of' b452_in_code b452_next (isInfixAt_append_of' b453_in_code b453_next (isInfixAt_append_of'
    b454_in_code b454_next (isInfixAt_append_of' b455_in_code b455_next (isInfixAt_append_of' b456_in_code b456_next
    (isInfixAt_append_of' b457_in_code b457_next (isInfixAt_append_of' b458_in_code b458_next (isInfixAt_append_of'
    b459_in_code b459_next (isInfixAt_append_of' b460_in_code b460_next (isInfixAt_append_of' b461_in_code b461_next
    b462_in_code))))))))), List.cons_ne_nil _ _⟩
  wPool := wDerefPool.trans (by rw [wDerefMPool]; simp [Leaf.relabel, stopRelabel, derefOfPool]; same_walk)
  wLock := ⟨_, _, _, wDerefLock, by decide, by decide +kernel, by decide, rfl, rfl, rfl, rfl⟩
  wGuard := ⟨_, _, _, _, wDerefGuard, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  wWin := ⟨_, wDerefWin, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  wRel := wDerefRel.trans (by rw [wDerefMRel]; simp [Leaf.relabel, stopRelabel, derefOfPool]; same_walk)
  fEnd := by simp [derefOfPool]
  labs := derefDP_labs
  check := derefDP_check
  fixed := derefDP_fin.1
  fin13 := derefDP_fin.2.1
  fin12 := derefDP_fin.2.2.1
  finBp := derefDP_fin.2.2.2
  waitCheck := derefDP_wait
  waitRegs := derefDP_waitRegs
  waitLast := by heavy_decide

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `DEREF` table's pooled path** (x86-64): `DPool.next` at the `DEREF` table's code, from its `POOL` test to the next
table's entry (block 521). -/
theorem deref_poolNext {K0 KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt .deref (tabKr .deref C m) rt S C m σT d0 m0 σL hv l)
    (hfr : LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) {st : MachineState}
    (hs : DPool derefDT K0 rt S m (tabKr .deref C m) (tblCtx C .deref σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (σF : RtState) (l2 : Nat → BitVec 64 × Nat),
      NextAt .deref .jump (K0 + b521Offset) rt S C m σF l2 stD) st :=
  DPool.next derefDP_ok hd h hfree hcode hpT h56 hbud hE hfr hs (by decide)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.derefDP_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.deref_poolNext
