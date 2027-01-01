module

public import ProverX64V3Clmul.Trace.Append.Body.XWin
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWin

/-!
# The `SET` table's dispatch lock and guard, on the shared posts, and its window's code (x86-64)

The `SET` table's pooled prologue: the lock's attempt (blocks 310–311, `.LBB507_259`), the guard (311–313, `.LBB507_260`), the
window (313–315, `.LBB507_262`; its head is `set_open`'s, `SetOpen.lean`). Its layout `setLay`: the lock in RBX (as `MUL`), the guard
at `F + 160` (`movq %rbx, 160(%rsp)`, block 311 directive 1), the task count from the frame's `F + 24` (`movq 24(%rsp), %rax`, block
313 directive 5), RSP and the job's environment as the window's walk names them with the frame as its region 1.

Per table here: the pinned segments, the walks, the leaves' checks (`setLockCode`, `setGuardCode`). Shared, from
`XLock`/`XGuard`: `lock_run`, `guard_run`. The instances: `set_lock`, `set_guard`.

- The guard's write is EXACTLY the 8 bytes at `F + 160`, from RBX, the lock's address: `GuardLeaf setLay` (`wroteAt 0 168 8
  (.reg .rbx)`, `keepsOff 0 176 [(168, 176)]`, `writesIn [0]`), and `GuardedG C 160` (`same`: memory changed only at the lock's
  word and the guard's 8 bytes).
- The window's frame region is read only (`roRegions = [1]`): no write there.
- Outcomes, named: the lock busy (`LockContended`, to `_302`), a thread panicking (`GuardPanicking`, to `_303`), the mutex
  poisoned (`GuardPoisoned`, to `_304`). `set_pooledOpen` rules them out between two dispatches (`PoolWayFreeNew`). The unwind pad
  (`_744`) is not modelled.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `SET` table's layout: the lock in RBX, the guard at `F + 160`, the task count from the frame's `F + 24` (region 1, offset
`32`), RSP the frame's `8`, the job's environment its `104`. -/
def setLay : LockLay := ⟨.rbx, .r13, .rbx, 160, true, .load 1 32 8, .ptr 1 8, .ptr 1 104⟩

/-- The `SET` table's lock (blocks 310, 311), guard (311, 312, 313) and window (313, 314, 315). -/
def slockSeg : List Directive := b310 ++ b311
def sguardSeg : List Directive := b311 ++ (b312 ++ b313)
def setWinSeg : List Directive := b313 ++ (b314 ++ b315)

theorem slocked_eq : b310Offset + 7 = b311Offset := rfl
theorem sguard_eq : b311Offset + 10 = b313Offset := rfl

theorem slockSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed slockSeg (K + b310Offset) :=
  Placed.infix hp (isInfixAt_append_of' b310_in_code b310_next b311_in_code)
    (append_ne_nil (ne_nil_of_length b310_length (by decide)))

theorem sguardSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed sguardSeg (K + b311Offset) :=
  Placed.infix hp (isInfixAt_append_of' b311_in_code b311_next (isInfixAt_append_of' b312_in_code b312_next b313_in_code))
    (append_ne_nil (ne_nil_of_length b311_length (by decide)))

theorem setWinSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed setWinSeg (K + b313Offset) :=
  Placed.infix hp (isInfixAt_append_of' b313_in_code b313_next (isInfixAt_append_of' b314_in_code b314_next b315_in_code))
    (append_ne_nil (ne_nil_of_length b313_length (by decide)))

/-- The `SET` window's start: region 0 the `Pool` (R13); region 1 the frame from the return slot (RSP its `8`), read only. -/
def setWinS : SState := initRo [1] [640, 176] [(.r13, .ptr 0 0), (.rsp, .ptr 1 8)]

end

set_option Elab.async false

sym_walk wSLock := run slockSeg (jumpTable slockSeg) [7] 0 xlockS
sym_walk wSGuard := run sguardSeg (jumpTable sguardSeg) [10] 0 xguardS

public section

/-! ## The pinned leaves -/

/-- **The `SET` table's attempt** (blocks 310, 311): busy out to `_302`, taken with the lock in RBX. -/
theorem setLockCode : ∃ S0 S1, run slockSeg (jumpTable slockSeg) [7] 0 xlockS =
    some [{ conds := [(cLock, true)], S := S0, stop := .at 7 },
      { conds := [(cLock, false)], S := S1, stop := .out ".LRowSetAppend_302" }] ∧ LockLeaf setLay S0 :=
  ⟨_, _, wSLock, by decide, by decide +kernel, by decide, rfl, rfl, rfl, rfl⟩

/-- **The `SET` table's guard** (blocks 311 to 313): panicking out to `_303`, poisoned to `_304`, RBX stored at `F + 160`: the
leaf writes the frame's 8 bytes at its offset `168` (`F + 160`) and nothing else. -/
theorem setGuardCode : ∃ G0 G1, run sguardSeg (jumpTable sguardSeg) [10] 0 xguardS =
    some [{ conds := [(cPan, true)], S := G0, stop := .out ".LRowSetAppend_303" },
      { conds := [(cPoi, true), (cPan, false)], S := G1, stop := .out ".LRowSetAppend_304" },
      { conds := [(cPoi, false), (cPan, false)], S := G1, stop := .at 10 }] ∧ GuardLeaf setLay G1 :=
  ⟨_, _, wSGuard, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩

/-! ## The instances -/

section
variable [Host] {C : CallG}

/-- **The `SET` table's attempt** (`lock_run` at `setLay`): from `.LBB507_259`, the lock taken (RBX its address) at block 311, or
`_302` with the lock busy. -/
theorem set_lock {K0 : Nat} (hcode : Placed code K0) {st : MachineState} (hpc : st.pc = Host.addrOf (K0 + b310Offset + 0))
    (hwf : (lockEnv C st.data).WFRo) (hL0 : (lockEnv C st.data).load 0 0 8 = C.p) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (K0 + b311Offset) ∧ LockedG C setLay st.data st'.data) ∨
      (st'.pc = Kraken.label! ".LRowSetAppend_302" ∧ LockContended C st.data)) st := by
  obtain ⟨S0, S1, hw, hl⟩ := setLockCode
  refine (lock_run (slockSeg_placed hcode) hw hl hpc hwf hL0).mono fun st' h ↦ ?_
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1.trans (by rw [Nat.add_assoc, slocked_eq]), h2⟩
  · exact .inr h

/-- **The `SET` table's guard** (`guard_run` at `setLay`, `160 + 8 ≤ 168`): from block 311, the guard's 8 bytes at `F + 160`
the lock's address (`GuardedG C 160`) at the window (block 313), or `_303` panicking, or `_304` poisoned. -/
theorem set_guard {S K0 : Nat} (hcode : Placed code K0) (hF : FrameFit S C.F) {mL : MachineData} {st : MachineState}
    (x : LockedG C setLay mL st.data) (hpc : st.pc = Host.addrOf (K0 + b311Offset + 0)) (hwf : (guardEnv C st.data).WFRo)
    (hspL : reg mL .rsp = C.F)
    (lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F 160) 8 q) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (K0 + b313Offset) ∧ GuardedG C 160 mL st'.data) ∨
      (st'.pc = Kraken.label! ".LRowSetAppend_303" ∧ GuardPanicking st.data) ∨
      (st'.pc = Kraken.label! ".LRowSetAppend_304" ∧ GuardPoisoned C st.data)) st := by
  obtain ⟨G0, G1, hw, hl⟩ := setGuardCode
  refine (guard_run (sguardSeg_placed hcode) hw hl hF x hpc hwf hspL (by decide) lockOff).mono fun st' h ↦ ?_
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1.trans (by rw [Nat.add_assoc, sguard_eq]), h2⟩
  · exact .inr h

/-- The `SET` window's environment: the frame as region 1, read only. -/
abbrev setWinEnv (C : CallG) (ms : MachineData) : Env := winEnv C ms [(C.F - 8#64, 176)] [1]

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.setLockCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.setGuardCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_lock
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_guard
