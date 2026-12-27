module

public import ProverX64V3Clmul.Trace.Append.Body.DrowTab
public import ProverX64V3Clmul.Trace.Append.Body.XPoolMul
public import ProverX64V3Clmul.Trace.Append.Body.XOpenCert
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWin
public meta import ProverX64V3Clmul.Trace.Append.Body.XRelease
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# A `.drow` table's pooled path: its data and its code's facts (x86-64)

From `POOL`'s test to the dispatch lock's release, the `DEREF` and `JUMP` tables' code is the `MUL` table's but for the
labels and the vtable. `DrowPool D` is a table's data there: the directives and segments of `POOL`'s test, the attempt, the
guard, the window, `drain`'s call, the wait and the release, and its labels (`f`, from the `MUL` table's). `DrowPool.Ok` is
what is checked of the table's own code: each walk is run from the table's own segment, and its leaves are the `MUL` table's
with the labels moved by `f`; the window's certificate and the wait's table are the check's on the table's own directives.
The layout is `mulLay`.

- `DrowPool.cert`, `head`, `fin`: the window's certificate (`Open.check`): `drain`'s call, the read of a worker's flag, R12 up by
  24 each round, the frame's word at `F + 8` read, none written.
- `DrowPool.waitCode`, `waitTable`: the wait's 19 directives from `drain`'s return, and the checker's states.
- `mulDP`, `mulDP_ok`: the `MUL` table's.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend
open ProverAsm.Runtime.Quiet

@[expose] public section

/-- **A segment of `RowSet::append` at directive `o`.** -/
def SegAt (seg : List Directive) (o : Nat) : Prop := seg.IsInfixAt Execute.RowSetAppend.code o ∧ seg ≠ []

/-- **A `.drow` table's pooled path's data**: the directives (of `RowSet::append`'s) of `POOL`'s test, the attempt, the guard, the
window, `drain`'s call, the read of a worker's flag, the release; the window's labels; the segments; the labels for the `MUL`
table's. -/
structure DrowPool (D : DrowTab) where
  oPool : Nat
  oLock : Nat
  oGuard : Nat
  oWin : Nat
  oCall : Nat
  oFlag : Nat
  oRel : Nat
  labs : List (Label × Nat)
  segPool : List Directive
  segLock : List Directive
  segGuard : List Directive
  segWin : List Directive
  segRel : List Directive
  f : Label → Label

section
variable {D : DrowTab} (P : DrowPool D)

/-- **The window's certificate.** -/
def DrowPool.cert : Open.Cert := ⟨P.oCall, P.oFlag, [.r12], [8], [], P.labs⟩

/-- At the read of worker `t + 1`'s flag. -/
def DrowPool.head : Open.St := Open.cutOf P.cert code 60 (P.oWin + 8) (Open.openSt .r13 [] P.cert)

/-- The callee-saved registers at `drain`'s call. -/
def DrowPool.fin : Open.Vals := Open.finalsOf P.cert code 60 [] P.head

/-- `drain`'s return: the directive after the call. -/
abbrev DrowPool.oWait : Nat := P.oCall + 1

/-- The wait's directives. -/
def DrowPool.waitCode : List Directive := (code.drop P.oWait).take 19

/-- The checker's states of the wait. -/
def DrowPool.waitTable : List (Nat × AS) := table .r13 [8, 24] P.waitCode 18 (start [])

end

/-- `POOL`'s test (block 179) and the lock's block (180), which the walk does not enter. -/
def mpoolSeg : List Directive := b179 ++ b180

/-- From the `MUL` wait's `out` (`.LBB507_161`, block 191) to `resume_unwind`'s call (`.LBB507_171`, block 201). -/
def mrelSeg : List Directive :=
  b191 ++ (b192 ++ (b193 ++ (b194 ++ (b195 ++ (b196 ++ (b197 ++ (b198 ++ (b199 ++ (b200 ++ b201)))))))))

end

set_option Elab.async false

-- `POOL`'s test of the `MUL` table, to the lock or `POOL`'s setup.
sym_walk wMPool := run mpoolSeg (jumpTable mpoolSeg) [3] 0 xpoolS
-- The `MUL` table's window's head, to the opening store.
sym_walk wMOpen := run mulWinSeg (jumpTable mulWinSeg) [8] 0 xwinS
-- The `MUL` table's release, from the wait's `out`.
sym_walk wMRel := run mrelSeg (jumpTable mrelSeg) [45] 0 xrelS

@[expose] public section

/-- What `POOL`'s test keeps on its way to the lock: memory, RSP, R15. -/
def PoolLeaf (S' : SState) : Prop :=
  S'.mem = [] ∧ S'.reg .rsp = some (.reg .rsp) ∧ S'.reg .r15 = some (.reg .r15)

/-- **What the release does on its way to the dispatch's end**: it writes only the `Pool`'s 32 bytes from `p + 536` (region 2),
there only the two futex words and the payload, all `0`; RSP and R13 kept. -/
def RelLeaf (S' : SState) : Prop :=
  writesIn [2] S' = true ∧ keepsOff 2 32 [(0, 4), (8, 12), (16, 24)] S'.mem = true ∧
    wroteAt 2 0 4 (.lit 0) S'.mem = true ∧ wroteAt 2 8 4 (.lit 0) S'.mem = true ∧ wroteAt 2 16 8 (.lit 0) S'.mem = true ∧
    S'.reg .rsp = some (.ptr 0 (-24)) ∧ S'.reg .r13 = some (.ptr 2 (-536))

/-- **What is checked of the table's own code** at its pooled path's data. -/
structure DrowPool.Ok {D : DrowTab} (P : DrowPool D) : Prop where
  tab : D.Ok
  ePool : D.oP + 24 = P.oPool
  eLock : P.oPool + 3 = P.oLock
  eGuard : P.oLock + 7 = P.oGuard
  eWin : P.oGuard + 10 = P.oWin
  eRel : P.oCall + 1 + 18 = P.oRel
  inPool : SegAt P.segPool P.oPool
  inLock : SegAt P.segLock P.oLock
  inGuard : SegAt P.segGuard P.oGuard
  inWin : SegAt P.segWin P.oWin
  inRel : SegAt P.segRel P.oRel
  wPool : run P.segPool (jumpTable P.segPool) [3] 0 xpoolS =
    (run mpoolSeg (jumpTable mpoolSeg) [3] 0 xpoolS).map (List.map (Leaf.relabel P.f))
  wLock : ∃ S0 S1 lc, run P.segLock (jumpTable P.segLock) [7] 0 xlockS =
    some [{ conds := [(cLock, true)], S := S0, stop := .at 7 },
      { conds := [(cLock, false)], S := S1, stop := .out lc }] ∧ LockLeaf mulLay S0
  wGuard : ∃ G0 G1 lp lq, run P.segGuard (jumpTable P.segGuard) [10] 0 xguardS =
    some [{ conds := [(cPan, true)], S := G0, stop := .out lp },
      { conds := [(cPoi, true), (cPan, false)], S := G1, stop := .out lq },
      { conds := [(cPoi, false), (cPan, false)], S := G1, stop := .at 10 }] ∧ GuardLeaf mulLay G1
  wWin : ∃ S0, run P.segWin (jumpTable P.segWin) [8] 0 xwinS = some [{ conds := [], S := S0, stop := .at 8 }] ∧
    OpenLeaf mulLay D.t S0
  wRel : run P.segRel (jumpTable P.segRel) [45] 0 xrelS =
    (run mrelSeg (jumpTable mrelSeg) [45] 0 xrelS).map (List.map (Leaf.relabel P.f))
  fEnd : P.f ".LRowSetAppend_203" = D.lEnd
  labs : P.labs.all (fun x ↦ decide (Execute.RowSetAppend.code[x.2]? = some (.label x.1))) = true
  check : Open.check P.cert P.fin code P.head 60 (P.oWin + 8) (Open.openSt .r13 [] P.cert) = true
  fixed : P.fin.fixed P.cert = true
  fin13 : P.fin.regs.lookup .r13 = some (.var 1)
  fin12 : P.fin.regs.lookup .r12 = some (.var 108)
  finBp : P.fin.regs.lookup .rbp = some (.var 27)
  waitCheck : Quiet.check .r13 [8, 24] P.waitCode 18 (start []) = true
  waitRegs : P.waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) || (decide (x.2.ph = .waited) &&
    xwaitRegs.all fun y ↦ decide (getR x.2.regs y.1 = some y.2)))) = true
  waitLast : isInstr P.waitCode[18 - 1]? = true

/-- **At `POOL`'s test of the table `D`** (`TabPool`), the pooled path's opening. -/
abbrev DPool [Host] (D : DrowTab) (K0 : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (T : Nat)
    (st : MachineState) : Prop :=
  TabPool (K0 + D.oP) (K0 + D.oR) rt S m0 K X T st

/-- The `MUL` table's pooled path's data. -/
abbrev mulDP : DrowPool mulDT :=
  { oPool := b179Offset, oLock := b180Offset, oGuard := b181Offset, oWin := b183Offset, oCall := b185Offset + 4
    oFlag := b216Offset + 1, oRel := b191Offset
    labs := [(".LRowSetAppend_197", b237Offset), (".LRowSetAppend_181", b213Offset), (".LRowSetAppend_182", b215Offset),
      (".LRowSetAppend_183", b216Offset), (".LRowSetAppend_156", b185Offset)]
    segPool := mpoolSeg, segLock := mlockSeg, segGuard := mguardSeg, segWin := mulWinSeg, segRel := mrelSeg, f := id }

end

public section

theorem SegAt.placed [Host] {seg : List Directive} {o K : Nat} (h : SegAt seg o) (hp : Placed code K) : Placed seg (K + o) :=
  Placed.infix hp h.1 h.2

theorem mpool_leaf : PoolLeaf wMPool.S0 := ⟨rfl, rfl, rfl⟩

theorem mrel_leaf : RelLeaf wMRel.S5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- The `MUL` table's release's leaves pass the check. -/
theorem mrel_check {lv : List Leaf} (h : run mrelSeg (jumpTable mrelSeg) [45] 0 xrelS = some lv) :
    ∀ lf ∈ lv, RelCheck .r13 24 ".LRowSetAppend_203" lf := by
  rw [wMRel] at h
  cases h
  decide +kernel

theorem relabel_map_id (o : Option (List Leaf)) : o.map (List.map (Leaf.relabel id)) = o := by
  rw [relabel_id, List.map_id_fun]
  exact Option.map_id_apply ..

/-- The window's labels are the code's. -/
theorem mulDP_labs : mulDP.labs.all (fun x ↦ decide (Execute.RowSetAppend.code[x.2]? = some (.label x.1))) = true := by
  decide +kernel

/-- The check accepts the window's certificate. -/
theorem mulDP_check : Open.check mulDP.cert mulDP.fin Execute.RowSetAppend.code mulDP.head 60 (mulDP.oWin + 8)
    (Open.openSt .r13 [] mulDP.cert) = true := by
  decide +kernel

/-- The registers at `drain`'s call: the certificate's fixed ones kept, R13 the pool, R12 the frame's word at `F + 8`, RBP
kept. -/
theorem mulDP_fin : mulDP.fin.fixed mulDP.cert = true ∧ mulDP.fin.regs.lookup .r13 = some (.var 1) ∧
    mulDP.fin.regs.lookup .r12 = some (.var 108) ∧ mulDP.fin.regs.lookup .rbp = some (.var 27) := by
  decide +kernel

/-- `QuietKit`'s check accepts the wait. -/
theorem mulDP_wait : Quiet.check .r13 [8, 24] mulDP.waitCode 18 (Quiet.start []) = true := by
  decide +kernel

/-- At the wait's end it is over, and the registers are as at the call. -/
theorem mulDP_waitRegs : mulDP.waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) ||
    (decide (x.2.ph = .waited) && xwaitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by
  decide +kernel

/-- **The `MUL` table's code is what `DrowPool.Ok` says**, by its own walks. -/
theorem mulDP_ok : mulDP.Ok where
  tab := mulDT_ok
  ePool := by decide
  eLock := by decide
  eGuard := by decide
  eWin := by decide
  eRel := by decide
  inPool := ⟨isInfixAt_append_of' b179_in_code b179_next b180_in_code, append_ne_nil (ne_nil_of_length b179_length (by decide))⟩
  inLock := ⟨isInfixAt_append_of' b180_in_code b180_next b181_in_code, append_ne_nil (ne_nil_of_length b180_length (by decide))⟩
  inGuard := ⟨isInfixAt_append_of' b181_in_code b181_next (isInfixAt_append_of' b182_in_code b182_next b183_in_code),
    append_ne_nil (ne_nil_of_length b181_length (by decide))⟩
  inWin := ⟨isInfixAt_append_of' b183_in_code b183_next (isInfixAt_append_of' b184_in_code b184_next b185_in_code),
    append_ne_nil (ne_nil_of_length b183_length (by decide))⟩
  inRel := ⟨isInfixAt_append_of' b191_in_code b191_next (isInfixAt_append_of' b192_in_code b192_next
    (isInfixAt_append_of' b193_in_code b193_next (isInfixAt_append_of' b194_in_code b194_next
    (isInfixAt_append_of' b195_in_code b195_next (isInfixAt_append_of' b196_in_code b196_next
    (isInfixAt_append_of' b197_in_code b197_next (isInfixAt_append_of' b198_in_code b198_next
    (isInfixAt_append_of' b199_in_code b199_next (isInfixAt_append_of' b200_in_code b200_next b201_in_code))))))))),
    append_ne_nil (ne_nil_of_length b191_length (by decide))⟩
  wPool := (relabel_map_id _).symm
  wLock := let ⟨S0, S1, h⟩ := mulLockCode; ⟨S0, S1, _, h⟩
  wGuard := let ⟨G0, G1, h⟩ := mulGuardCode; ⟨G0, G1, _, _, h⟩
  wWin := ⟨_, wMOpen, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  wRel := (relabel_map_id _).symm
  fEnd := rfl
  labs := mulDP_labs
  check := mulDP_check
  fixed := mulDP_fin.1
  fin13 := mulDP_fin.2.1
  fin12 := mulDP_fin.2.2.1
  finBp := mulDP_fin.2.2.2
  waitCheck := mulDP_wait
  waitRegs := mulDP_waitRegs
  waitLast := by decide +kernel

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulDP_ok
