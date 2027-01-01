import ProverX64V3Clmul.Trace.Append.Body.Whole
import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# C6.05 to C6.08: `RowSet::append`, in four parts

The four statements follow one call of `RowSet::append` from its entry to its return: the tasks, the resize and the copied chunk addresses (C6.05), then the copies of the XOR and MUL rows (C6.06), of the SET and DEREF
rows (C6.07) and of the JUMP and KECCAK rows (C6.08). Each starts at the state where the one before ends.

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append ProverX64V3Clmul.Trace.Append.Body
open ProverX64V3Clmul.Execute.RowSetAppend (b521Offset)

/-- The ends of `Rows::append` that are no return: a failed allocation, or the capacity overflow of a raw vector. -/
def AppendStops [Host] (out : MachineState) : Prop :=
  AllocAbort out ∨
    out.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow" ∨
    (out.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg out.data .rdi = 0#64)

/-- **C6.05: the tasks, the resize and the chunk addresses of one append.** From the entry of `RowSet::append` the run reaches the head of the XOR copies (`AtCopied`): the tasks of the parts are in order, the rows' old
initialized prefix is kept, and the addresses of the chunks are collected. Or it ends at a failed allocation or at a raw vector's capacity overflow (`AppendStops`). The two growths are premises with these ends; the trusted
contracts allow every stop entry. -/
def AppendResizeTasks [Host] (rt : Runtime) (S Sw Sd k : Nat) (C : CallG)
    (m : MachineData) (st : MachineState) : Prop :=
  Placed RowSetAppend.code k → GrowOneStopFor AppendStops eventGrowOneSym 32 8 rt S →
  MallocSpec rt S → ReserveStopFor AppendStops coreReserveSym 24 8 rt S →
  AppendCallPre rt S Sw Sd C m → AtStart k rt S C m st →
  Eventually (step1 Host.exe) (fun out ↦ AtCopied k rt S C m out ∨ AppendStops out) st

/-- **C6.06: the XOR and the MUL rows.** From the head of the XOR copies the run has copied the rows of both tables, each dispatched to the pool or inline, and is at the start of the SET copies (`SetStartAt`) with the pool's
lock free, or an allocation failed (`AllocAbort`). The two growths have this one end by premise, for lengths in bounds, and the append calls them only with such: `event_abort` and `reserve_core_few` prove the
premises from the placed code. The lemmas of the walk (`xor_setStart`, `deref_next`, …) are for any set of stops with the failed allocations. -/
def AppendXorMul [Host] (rt : Runtime) (S Sw Sd k kd : Nat) (C : CallG)
    (m : MachineData) (st : MachineState) : Prop :=
  Placed RowSetAppend.code k → Placed TraceRowsClosure0.code kd → ClaimDrains rt Sd C.cell C.off →
  FreeSpec rt S → GrowOneStopFor AllocAbort eventGrowOneSym 32 8 rt S → MallocSpec rt S →
  ReserveStopFor AllocAbort coreReserveSym 24 8 rt S → 56 ≤ Sd → rt.budget ≤ Sd + drainFrame →
  AppendCallSite rt S Sw Sd C m → AtCopied k rt S C m st →
  TlsGetAddrSpec rt S C.tbk → PltJmp "__tls_get_addr" →
  Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
    ∃ d σ l, SetStartAt k rt S C m d σ l out ∧
      (2 ≤ C.T → LockFree C d.dmem ∧ EntryClosed C d.dmem ∧ ResultFree C d.dmem)) st

/-- **C6.07: the SET and the DEREF rows.** From the start of the SET copies, as C6.06 ends, the run has copied the rows of both tables and is at the JUMP copies (`NextAt`), or an allocation failed (`AllocAbort`), as in C6.06. -/
def AppendSetDeref [Host] (rt : Runtime) (S Sw Sd k ks kd : Nat) (C : CallG)
    (m d : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  Placed RowSetAppend.code k → Placed TraceRowsClosure03.code ks → Placed TraceRowsClosure0.code kd →
  ClaimDrains rt Sd C.cell C.off → FreeSpec rt S → GrowOneStopFor AllocAbort eventGrowOneSym 32 8 rt S →
  MallocSpec rt S → ReserveStopFor AllocAbort coreReserveSym 24 8 rt S → 56 ≤ Sd → rt.budget ≤ Sd + drainFrame →
  AppendCallSite rt S Sw Sd C m → SetStartAt k rt S C m d σ l st →
  (2 ≤ C.T → LockFree C d.dmem ∧ EntryClosed C d.dmem ∧ ResultFree C d.dmem) →
  Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
    ∃ σ' l', NextAt .deref .jump (k + b521Offset) rt S C m σ' l' out) st

/-- **C6.08: the JUMP and the KECCAK rows.** From the start of the JUMP copies the run has copied the rows of both tables and has returned from `RowSet::append` with the appended rows (`AppendRet`), or an allocation failed (`AllocAbort`), as in C6.06. To reach the
KECCAK copies is not enough. -/
def AppendJumpKeccak [Host] (rt : Runtime) (S Sw Sd k kd kk : Nat) (C : CallG)
    (m : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  Placed RowSetAppend.code k → Placed TraceRowsClosure0.code kd → Placed TraceRowsClosure02.code kk →
  ClaimDrains rt Sd C.cell C.off → FreeSpec rt S → GrowOneStopFor AllocAbort eventGrowOneSym 32 8 rt S →
  MallocSpec rt S → ReserveStopFor AllocAbort coreReserveSym 24 8 rt S → 56 ≤ Sd → rt.budget ≤ Sd + drainFrame →
  AppendCallSite rt S Sw Sd C m → NextAt .deref .jump (k + b521Offset) rt S C m σ l st →
  Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ σ' l', AppendRet rt S C m σ' l' out) st

theorem append_ends [Host] : AllocEnds AppendStops := ⟨.inl⟩

theorem AppendResizeTasks_holds [Host] {rt S Sw Sd k C m st} : AppendResizeTasks rt S Sw Sd k C m st := by
  intro hc hg hm hr hp hs
  have := append_ends
  refine (append_tasks (Stp := AppendStops) hc hg hp hs).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | h2
  swap
  · exact .done _ (.inr h2)
  refine (append_resize (Stp := AppendStops) hc hm hr hp h2).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | h3
  swap
  · exact .done _ (.inr h3)
  exact append_copy (Stp := AppendStops) hc hm hp h3

theorem AppendXorMul_holds [Host] {rt S Sw Sd k kd C m st} : AppendXorMul rt S Sw Sd k kd C m st := by
  intro hk hkd hd hf hg hm hr h56 hb hs hc ht hplt
  have hP := hs.toAppendCallPre
  refine (append_tls hk ht hplt hP hc).bind fun s5 h5 ↦ (append_xhead hk hP h5).bind fun s6 h6 ↦ ?_
  rcases h6 with h6 | h6
  · refine (append_xpool hk hP h6).bind fun s7 h7 ↦ (append_xlock hk hs h7).bind fun s8 h8 ↦
      (append_xguard hk hs h8).bind fun s9 h9 ↦ (append_xopen hk hs h9).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, r, x⟩ := id ho
    refine (xor_setStart (Stp := AllocAbort) hd hs hf hg hm hr hk hkd h56 hb ho r x).mono fun _ h ↦ h.imp_right ?_
    exact fun ⟨a, b, c, d⟩ ↦ ⟨_, b, c, d⟩
  · refine (xinline_dropped hk hf hs h6).bind fun _ h7 ↦
      (xdropped_setStart (Stp := AllocAbort) hd hs hf hg hm hr hk hkd h56 hb h7).mono fun _ h ↦ h.imp_right ?_
    exact fun ⟨a, b, c, d⟩ ↦ ⟨_, b, c, d⟩

theorem AppendSetDeref_holds [Host] {rt S Sw Sd k ks kd C m d σ l st} : AppendSetDeref rt S Sw Sd k ks kd C m d σ l st := by
  intro hk hks hkd hd hf hg hm hr h56 hb hs h0 hfr
  refine (set_start_next (Stp := AllocAbort) hd hs hf hg hm hr hk hks h56 hb h0 hfr).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, h⟩
  · exact .done _ (.inl h)
  · exact deref_next (Stp := AllocAbort) hd hs hf hg hm hr hk hkd h56 hb h

theorem AppendJumpKeccak_holds [Host] {rt S Sw Sd k kd kk C m σ l st} : AppendJumpKeccak rt S Sw Sd k kd kk C m σ l st := by
  intro hk hkd hkk hd hf hg hm hr h56 hb hs h0
  refine (jump_next (Stp := AllocAbort) hd hs hf hg hm hr hk hkd h56 hb h0).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, h⟩
  · exact .done _ (.inl h)
  · refine (kec_finish (Stp := AllocAbort) hd hs hf hg hm hr hk hkk h56 hb h).mono fun _ h ↦ h.imp_right ?_
    exact fun ⟨a, b, c⟩ ↦ ⟨a, b, c.toRet⟩

#guard_axioms AppendResizeTasks_holds
#guard_axioms AppendXorMul_holds
#guard_axioms AppendSetDeref_holds
#guard_axioms AppendJumpKeccak_holds

end Deployment.C6.Target
