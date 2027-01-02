module

public import ProverX64V3Clmul.Trace.Append.Body.XSite
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XSite
public meta import ProverX64V3Clmul.Trace.Append.States
import ProverAsm.Heavy

/-!
# The pooled dispatch of the `KECCAK` table: the pinned code (x86-64)

`kecSite`: the `KECCAK` table's pooled path as a `PSite`, from `POOL`'s test (block 701) to the wait's end (block 713).
`kecSite_ok` and `kecSite_code`: its checks and its walks, decided on the code. `kecRelCode`: the release's walk, from the wait's end
(`.LBB507_592`) to `.LBB507_634`; every side exit's test is one of `relTests`.

The registers differ from the other tables' (`kecLockLay`): the pool is in R12, the workers' bytes in R14, and the dispatch lock's
address stays in RBX to the release. The guard's word is the flag at `F + 88`, 4 bytes, `0`. The task count is at `F + 128`. The
window reads no word of the frame, so `kcert` has no own slot. The wait uses R13, `2 ^ 63` at `drain`'s call (`kn`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `POOL`'s test (block 701) and the lock's block (702), which the walk does not enter. -/
def kpoolSeg : List Directive :=
  b701 ++ (b702)

theorem kpoolSeg_at : SegAt kpoolSeg b701Offset := by
  have h702 := b702_in_code
  have h701 := isInfixAt_append_of' b701_in_code b701_next h702
  exact ⟨h701, append_ne_nil (ne_nil_of_length b701_length (by decide))⟩

/-- The lock (block 702) and the guard's first block (703), which the walk does not enter. -/
def klockSeg : List Directive :=
  b702 ++ (b703)

theorem klockSeg_at : SegAt klockSeg b702Offset := by
  have h703 := b703_in_code
  have h702 := isInfixAt_append_of' b702_in_code b702_next h703
  exact ⟨h702, append_ne_nil (ne_nil_of_length b702_length (by decide))⟩

/-- The guard (blocks 703, 704) and the window's first block (705), which the walk does not enter. -/
def kguardSeg : List Directive :=
  b703 ++ (b704 ++ (b705))

theorem kguardSeg_at : SegAt kguardSeg b703Offset := by
  have h705 := b705_in_code
  have h704 := isInfixAt_append_of' b704_in_code b704_next h705
  have h703 := isInfixAt_append_of' b703_in_code b703_next h704
  exact ⟨h703, append_ne_nil (ne_nil_of_length b703_length (by decide))⟩

/-- The window (blocks 705, 706); its head ends at the opening store, block 705's directive 9. -/
def kwinSeg : List Directive :=
  b705 ++ (b706)

theorem kwinSeg_at : SegAt kwinSeg b705Offset := by
  have h706 := b706_in_code
  have h705 := isInfixAt_append_of' b705_in_code b705_next h706
  exact ⟨h705, append_ne_nil (ne_nil_of_length b705_length (by decide))⟩

/-- The release, from the wait's end (block 713) to `resume_unwind`'s call (block 723). -/
def krelSeg : List Directive :=
  b713 ++ (b714 ++ (b715 ++ (b716 ++ (b717 ++ (b718 ++ (b719 ++ (b720 ++ (b721 ++ (b722 ++ (b723))))))))))

theorem krelSeg_at : SegAt krelSeg b713Offset := by
  have h723 := b723_in_code
  have h722 := isInfixAt_append_of' b722_in_code b722_next h723
  have h721 := isInfixAt_append_of' b721_in_code b721_next h722
  have h720 := isInfixAt_append_of' b720_in_code b720_next h721
  have h719 := isInfixAt_append_of' b719_in_code b719_next h720
  have h718 := isInfixAt_append_of' b718_in_code b718_next h719
  have h717 := isInfixAt_append_of' b717_in_code b717_next h718
  have h716 := isInfixAt_append_of' b716_in_code b716_next h717
  have h715 := isInfixAt_append_of' b715_in_code b715_next h716
  have h714 := isInfixAt_append_of' b714_in_code b714_next h715
  have h713 := isInfixAt_append_of' b713_in_code b713_next h714
  exact ⟨h713, append_ne_nil (ne_nil_of_length b713_length (by decide))⟩

/-- **The `KECCAK` table's layout**: the lock in RBX, the pool in R12, the workers' bytes in R14, the flag at `F + 88`, the task
count from the frame's `F + 128` (region 1, offset `136`), RSP the frame's `8`, the job's environment its `104`. -/
def kecLockLay : LockLay := ⟨.rbx, .r12, .r14, 88, false, .load 1 136 8, .ptr 1 8, .ptr 1 104⟩

/-- **The `KECCAK` window's certificate**: `drain`'s call (block 707's directive 4), the read of a worker's flag (block 739's
directive 1), RBP up by 24 each round, no word of the frame, the labels. -/
def kcert : Open.Cert := ⟨b707Offset + 4, b739Offset + 1, [.rbp], [], [], [(".LRowSetAppend_628", b760Offset),
  (".LRowSetAppend_612", b736Offset), (".LRowSetAppend_613", b738Offset), (".LRowSetAppend_614", b739Offset),
  (".LRowSetAppend_587", b707Offset)]⟩

/-- **The `KECCAK` table's pooled dispatch.** -/
def kecSite : PSite := ⟨kecLockLay, .kec, b705Offset + 9, kcert, 18, [(.r13, 2 ^ 63)]⟩

/-- At the wait's end: region 0 the guard's word at `F + 88` (RSP `F`, its `-88`), region 1 `GLOBAL_PANIC_COUNT`, both read only;
region 2 the `Pool`'s 32 bytes from `p + 536`: R12 `p`, its `-536`, and RBX its base. -/
def krelS : SState := initRo [0, 1] [8, 8, 32] [(.rsp, .ptr 0 (-88)), (.r12, .ptr 2 (-536)), (.rbx, .ptr 2 0)]
  [(globalPanicCountLabel, 1)]

end

set_option Elab.async false

sym_walk wKPool := run kpoolSeg (jumpTable kpoolSeg) [3] 0 xpoolS
sym_walk wKLock := run klockSeg (jumpTable klockSeg) [7] 0 xlockS
sym_walk wKGuard := run kguardSeg (jumpTable kguardSeg) [9] 0 (guardS .r12)
sym_walk wKOpen := run kwinSeg (jumpTable kwinSeg) [9] 0 kecSite.winS
sym_walk wKRel := run krelSeg (jumpTable krelSeg) [44] 0 krelS

public section

/-- **The labels** of the certificate, the wait's end and the release are the pinned assembly's. -/
theorem kec_labels :
    Execute.RowSetAppend.code[b736Offset]? = some (.label ".LRowSetAppend_612") ∧
    Execute.RowSetAppend.code[b738Offset]? = some (.label ".LRowSetAppend_613") ∧
    Execute.RowSetAppend.code[b739Offset]? = some (.label ".LRowSetAppend_614") ∧
    Execute.RowSetAppend.code[b760Offset]? = some (.label ".LRowSetAppend_628") ∧
    Execute.RowSetAppend.code[b707Offset]? = some (.label ".LRowSetAppend_587") ∧
    Execute.RowSetAppend.code[b713Offset]? = some (.label ".LRowSetAppend_592") := by
  heavy_decide

/-- `drain`'s return is block 708's first directive; the wait's end is block 713's. -/
theorem kec_ret : kecSite.ret = b708Offset := rfl
theorem kec_out : kecSite.ret + kecSite.last = b713Offset := rfl

/-- The certificate's check accepts the window; its values at `drain`'s call are fixed. -/
theorem kec_check :
    Open.check kecSite.cert kecSite.fin code kecSite.head 60 kecSite.win (Open.openSt kecSite.L.pr [] kecSite.cert) = true := by
  heavy_decide

theorem kec_fixed : kecSite.fin.fixed kecSite.cert = true := by heavy_decide

/-- At `drain`'s call: R12 the pool, RBX as at the opening, R13 `2 ^ 63`. -/
theorem kec_fin : kecSite.fin.regs.lookup .r12 = some (.var 1) ∧ kecSite.fin.regs.lookup .rbx = some (.var 21) ∧
    kecSite.kn.all (fun x ↦ Open.callee.any (fun r ↦ decide (r = x.1)) &&
      decide (kecSite.fin.regs.lookup x.1 = some (.lit x.2))) = true := by
  heavy_decide

/-- The wait's check accepts its code. -/
theorem kec_waitCheck :
    Quiet.check kecSite.L.pr kecSite.slots kecSite.waitCode kecSite.last (Quiet.start kecSite.kn) = true := by
  heavy_decide

/-- At the wait's end RSP, R12 and RBX are as at the call. -/
theorem kec_waitRegs : kecSite.waitKeeps [.r12, .rbx] = true := by heavy_decide

/-- **The checks of the `KECCAK` table's pooled path.** -/
theorem kecSite_ok : kecSite.Ok where
  rd := fun _ h ↦ absurd h List.not_mem_nil
  wr := rfl
  check := kec_check
  fixed := kec_fixed
  finP := ⟨by simp [Open.callee, kecSite, kecLockLay], kec_fin.1⟩
  finF := ⟨by simp [Open.callee, kecSite, kecLockLay, LockLay.guard], 1, by decide, rfl, kec_fin.2.1⟩
  wb := by simp [kecSite, kecLockLay, LockLay.guard]
  gs := by decide
  kn := kec_fin.2.2
  waitCheck := kec_waitCheck
  waitRegs := kec_waitRegs
  waitLast := by heavy_decide

/-- **The walks of the `KECCAK` table's pooled path**, from `POOL`'s test (block 701) to the opening store. -/
theorem kecSite_code : kecSite.Code b701Offset 9 9 128 where
  pool := ⟨_, _, _, _, kpoolSeg_at, wKPool, rfl, rfl⟩
  lock := ⟨_, _, _, _, klockSeg_at, wKLock, by decide, by decide +kernel, by decide, rfl, rfl, rfl, rfl⟩
  guard := ⟨_, _, _, _, _, kguardSeg_at, wKGuard, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  win := ⟨_, _, kwinSeg_at, wKOpen, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, rfl, rfl,
    rfl, rfl⟩
  at_win := rfl
  sp := rfl
  dat := rfl
  cnt := rfl
  oN := by decide

/-- **The release's leaves**: at `.LRowSetAppend_634` with the release's writes, or a side exit whose test is one of `relTests`. -/
theorem kecRelCode : ∃ lv, run krelSeg (jumpTable krelSeg) [44] 0 krelS = some lv ∧
    ∀ lf ∈ lv, RelCheck .r12 88 ".LRowSetAppend_634" lf :=
  ⟨_, wKRel, by decide +kernel⟩

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecSite_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecSite_code
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecRelCode
