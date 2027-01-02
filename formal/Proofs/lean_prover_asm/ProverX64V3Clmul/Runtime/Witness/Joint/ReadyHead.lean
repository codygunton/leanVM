import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Execute.ExecOnce.Disp
import ProverX64V3Clmul.Shim.C12.ReadyDispatchTarget

/-!
# C12.10's premises hold together on the joint host

C12.10 (`Deployment.C12.Target.readyDispatchSelection`) takes a state at a dispatch site's head with the kit's facts
(`AtHeadK`, its `HeadInv`). Here one such state on `hostS`, at the head (directive 244) of `Plan::new`'s dispatch in
`execute_once` (`Disp.eoK`, its walks `Disp.eoD`), placed on the host:

- the memory is `TwoState.dT` with no call data: the image loaded, `TOPOLOGY` detected with two workers, `POOL` set up
  with its pool (`TwoState.pool_readyT`), worker `1` not started, the scratches' lines empty;
- the runtime is `wrt 64` at `TwoState.sT`;
- the kit's frame (`2912` bytes) and the callees' `0x100000 - 8` bytes below it are in `TwoState.Area`, which nothing
  else of the state uses;
- the registers are the head's: RSP the frame's `16`, RAX the dispatcher's block (so `IN_TASK`'s address), one task in
  RBX, R14 and R15 `0` (a chunk, fewer than `1025` events), R13 the frame's word at the kit's `56`.

`headInvR` is `HeadInv` there, `headR` is `AtHeadK`, and the example applies C12.10 with `syscall`'s futex contract of
`joint`: the head reaches the inline path.

**What this shows, and what it does not.** The state is built, not reached: no run from Prove's entry on `hostS`
reaches a head with `AtHeadK`, because `HeadInv.pub.topo` (`TopologyAt`, `TOPOLOGY`'s `Once` word `0`) holds only
after `TOPOLOGY`'s setup, which `hostS` replaces with a stand-in that aborts (`Place/Stand.lean`). So this shows that
C12.10's premises do not contradict each other on the joint host, with a pool ready, not that a cold head becomes this
state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoVt)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **`execute_once` is placed** on the host. -/
theorem placed_execOnce : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k :=
  placedS (f := Place.Execute1.fExecuteExecuteOnce) (Place.Lists.in_Execute1 (List.mem_of_getElem?
    (show Place.Execute1.fns[8]? = some Place.Execute1.fExecuteExecuteOnce from rfl))) (by decide +kernel)

/-- The dispatch's pool: two threads, the pool of the two-thread state, the dispatcher worker `0`. -/
def xR : DispPool :=
  ⟨2, pE, wE, TwoState.itT, WarmProve.cellW, 0, (WarmProve.scW (startOf cellsAt)).tbs,
    (WarmProve.scW (startOf cellsAt)).off⟩

/-- The kit's context: the runtime `wrt 64`, the frame from `0x21000000`, `0x100000` bytes of stack. -/
def ctxR : DispCtx := ⟨wrt 64, xR, BitVec.ofNat 64 0x21000000, BitVec.ofNat 64 0x20F00008, 0x100000⟩

/-- The scratches' lines, empty. -/
abbrev linesR : Nat → BitVec 64 × Nat := (WarmProve.scW (startOf cellsAt)).lines

/-- No call data. -/
theorem data_nil : TwoState.Data [] := ⟨by simp, by simp [ProverAsm.Witness.Commit.LayOk], by simp⟩

/-- **The kit's frame**: `2912` bytes from `0x21000000`, the callees' stack right below. -/
theorem frR : FrameOk eoK ctxR := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- A byte of the call's stack is in `Area`. -/
theorem stk_area {q : BitVec 64} (h : eoK.Stk ctxR q) : TwoState.Area q := by
  have h' : InRange (BitVec.ofNat 64 0x20F00008) (0x100000 - 8 + 2912) q := h
  have := rgN h' (by decide)
  unfold TwoState.Area
  omega

theorem busy_lt {q : BitVec 64} (h : TwoState.Busy q) : q.toNat < 0x5000000 ∨ (0x10000000 ≤ q.toNat ∧
    q.toNat < 0x30000098) := by
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · exact .inl (TwoState.win_low factsS h).2

/-- The vtable's `call` slot of `Plan::new`'s job. -/
theorem vt_slot : (eoVt, vtableCall, eoK.tramp) ∈ proveImageAll.slots := by decide +kernel

theorem vt_quiet : TwoState.Quiet eoVt := by
  unfold TwoState.Quiet
  decide +kernel

/-- The vtable's words up to its `call` slot do not wrap around. -/
theorem vt_nw : NoWrap (addrOf eoVt) (vtableCall + 8) := by
  have hs := ImageWindows.prove_fits.slots _ vt_slot
  have h := TwoState.part_at factsS vt_quiet.1 (o := 0) (n := vtableCall + 8) (by simp only at hs; omega)
  have e : (addrOf eoVt).toNat = ImageWindows.idxAddr ImageWindows.proveLabels eoVt + 0 :=
    (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  unfold NoWrap
  omega

/-- The slot's bytes are in `eoVt`'s window. -/
theorem vt_win {i : Nat} (hi : i < 8) :
    TwoState.Win eoVt (addrOf eoVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
  TwoState.win_of factsS vt_quiet.1 (o := vtableCall) (n := 8) (by decide) (ProverAsm.Runtime.inRange_add hi)

/-- No byte of a GOT slot of the runtime is on the call's stack. -/
theorem stk_got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ eoK.Stk ctxR (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hs
  have ha := stk_area hs
  obtain ⟨e, -, h2⟩ := factsS.slot l (List.mem_append_right _ hl)
  have hp : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
    rw [e, EntryLoaded.nat_add (by omega)]
    omega
  unfold TwoState.Area at ha
  omega

/-- The statics that a dispatch reads do not wrap around. -/
theorem statics_nw {l : Label × Nat} (hl : l ∈ WarmProve.dispatchStatics) : NoWrap (addrOf l.1) l.2 := by
  obtain ⟨e, h1, h2, h3⟩ := WarmProve.static_at factsS (WarmProve.dispatch_statics l hl)
  unfold NoWrap
  rw [e, EntryLoaded.nat_ofNat (by omega)]
  omega

theorem topo_nw : NoWrap (addrOf topologyLabel) topoBytes :=
  Nat.le_trans (Nat.add_le_add_left (by decide) _) (statics_nw (l := (topologyLabel, 24)) (by decide +kernel))

theorem pool_nw : NoWrap (addrOf poolLabel) poolStaticBytes :=
  Nat.le_trans (Nat.add_le_add_left (by decide) _) (statics_nw (l := (poolLabel, 16)) (by decide +kernel))

theorem panic_nw : NoWrap (addrOf globalPanicCountLabel) 8 :=
  statics_nw (l := (globalPanicCountLabel, 8)) (by decide +kernel)

theorem it_own : ¬ TwoState.sT.own TwoState.itT := fun ho => by
  have := TwoState.own_at ho
  have := TwoState.it_at threadsS
  omega

theorem it_got : GotApart TwoState.itT 1 :=
  WarmProve.got_byte factsS (by have := TwoState.it_at threadsS; omega)

section
variable [End]

/-- The memory: the two-thread state's, with no call data. -/
abbrev dR : DataMem := TwoState.dT slotOf (startOf cellsAt) []

/-- The head's machine data. -/
def mR : MachineData where
  regs := { rsp := 0x21000010, rax := UInt64.ofBitVec (tbE 0), rbx := 1,
            r13 := UInt64.ofNat (wordOf dR (BitVec.ofNat 64 0x21000000 + BitVec.ofNat 64 56) 8) }
  dmem := dR
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The head's state at `execute_once`'s placement `k`. -/
def stR (k : Nat) : MachineState := ⟨mR, Host.addrOf (k + eoK.head)⟩

/-- A shared byte of the dispatch is one that a dispatch reads or the threads use, or `IN_TASK`. -/
theorem shared_cases {q : BitVec 64} (h : xR.Shared linesR dR q) : TwoState.Busy q ∨ q = TwoState.itT := by
  have rd : ∀ {q}, DispatchReads pE wE 2 WarmProve.cellW dR q → TwoState.Busy q := fun h =>
    TwoState.reads_busy factsS threadsS data_nil h
  rcases h with (⟨-, hp⟩ | hi | ⟨i, -, hl⟩) | ((ht | hp | hc) | hi | hc)
  · exact .inl (rd (.inl hp))
  · exact .inr (WarmProve.byte_one hi)
  · exact absurd hl (Two.no_line (i := i))
  · exact .inl (rd (.inr (.inl ht)))
  · exact .inl (rd (.inr (.inr (.inl hp))))
  · exact .inl (rd (.inr (.inr (.inr (.inr hc)))))
  · exact .inr (WarmProve.byte_one hi)
  · exact .inl (rd (.inr (.inr (.inr (.inl hc)))))

/-- A shared byte is none of `Area`, of the runtime's, of a GOT slot's, and it is data memory. -/
theorem shared_off {q : BitVec 64} (h : xR.Shared linesR dR q) :
    ¬ TwoState.Area q ∧ ¬ TwoState.sT.own q ∧ GotApart q 1 ∧ (dR.get? q).isSome := by
  have hit := TwoState.it_at threadsS
  rcases shared_cases h with hb | rfl
  · have hw : ∀ l, TwoState.Win l q → q.toNat < 0x5000000 := fun _ h => (TwoState.win_low factsS h).2
    have hl := busy_lt hb
    exact ⟨TwoState.busy_area hw hb, TwoState.busy_own hb hw, TwoState.busy_got factsS hb,
      TwoState.dT_some data_nil (by omega)⟩
  · refine ⟨fun ha => by unfold TwoState.Area at ha; omega, fun ho => ?_,
      WarmProve.got_byte factsS (by omega), TwoState.dT_some data_nil (by omega)⟩
    have := TwoState.own_at ho
    omega

theorem it_word : WordAt dR TwoState.itT 1 0 :=
  wordAt_of_digits (by decide) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show TwoState.itT + BitVec.ofNat 64 0 = TwoState.itT from BitVec.add_zero _,
      TwoState.it_clear factsS threadsS data_nil]
    rfl

theorem it_statics : ¬ ProverX64V3Clmul.Runtime.Statics TwoState.itT := fun h =>
  TwoState.it_used factsS threadsS data_nil (.inl (by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))))

theorem it_cell : ¬ InRange WarmProve.cellW 8 TwoState.itT := fun h =>
  TwoState.it_used factsS threadsS data_nil (.inl (.inr (.inr (.inr (.inl h)))))

theorem topo_two : TopologyAt 2 dR := (TwoState.pool_readyT factsS threadsS data_nil).1.1

theorem cell_zero : WordAt dR WarmProve.cellW 8 0 := (TwoState.pool_readyT factsS threadsS data_nil).1.2.2.1

/-- **The dispatching thread's statics**: `TOPOLOGY` with two workers, `IN_TASK` clear and apart. -/
theorem pubR : PubPre 2 TwoState.itT WarmProve.cellW 0 TwoState.sT dR :=
  ⟨topo_two, it_word, cell_zero, by decide, topo_nw, pool_nw, panic_nw, it_statics, it_cell, it_own, it_got⟩

/-- The `call` slot holds the trampoline's address, as the image says. -/
theorem vt_word : WordAt dR (addrOf eoVt + BitVec.ofNat 64 vtableCall) 8 (addrOf eoK.tramp).toNat :=
  (TwoState.file_at factsS data_nil).slot (eoVt, vtableCall, eoK.tramp) vt_slot

theorem vt_at : VtableSlotAt dR (addrOf eoVt) vtableCall (Kraken.label! eoK.tramp) := ⟨vt_word, vt_nw⟩

/-- **The job's vtable**: its `call` slot holds the trampoline, its bytes neither the call's stack nor shared. -/
theorem vtR : VtableSlotAt dR (addrOf eoVt) vtableCall (Kraken.label! eoK.tramp) ∧
    ∀ i < 8, ¬ eoK.Stk ctxR (addrOf eoVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ xR.Shared linesR dR (addrOf eoVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := by
  refine ⟨vt_at, fun i hi => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · have := stk_area hs
    have := (TwoState.win_low factsS (vt_win hi)).2
    unfold TwoState.Area at *
    omega
  · have hl := (TwoState.win_low factsS (vt_win hi)).2
    rcases shared_cases hs with hb | e
    · exact TwoState.free_busy factsS (.inr ⟨eoVt, vt_quiet, vt_win hi⟩) hb
    · have := TwoState.it_at threadsS
      rw [e] at hl
      omega

/-- **The kit's facts at the head.** -/
theorem headInvR : HeadInv eoK ctxR TwoState.sT linesR mR :=
  have hr := TwoState.pool_readyT factsS threadsS data_nil
  ⟨frR,
    fun q hq => TwoState.dT_some data_nil (by have := stk_area hq; unfold TwoState.Area at this; omega),
    fun q hq hs => (shared_off hs).1 (stk_area hq),
    fun q hq => TwoState.free_own factsS (.inl (stk_area hq)),
    stk_got, TwoState.rtAt factsS data_nil, pubR, hr.1.2.1, hr.1.2.2.2.1,
    fun q hs => ⟨(shared_off hs).2.1, fun _ => (shared_off hs).2.2.1⟩,
    fun q hs => (shared_off hs).2.2.2,
    fun i _ q hq => absurd hq (Two.no_line (i := i)),
    vtR⟩

/-- **At the head** of `Plan::new`'s dispatch, one task. -/
theorem headR (k : Nat) : AtHeadK eoK k ctxR TwoState.sT linesR 1 (stR k) where
  pc := rfl
  rsp := by
    show rspOf mR = BitVec.ofNat 64 0x21000000 + 16#64
    rfl
  it := by
    show BinOp.apply .add .W64 (mR.regs.get64 .rax) (Kraken.label! inTaskDtpoffLabel).toBitVec = TwoState.itT
    rw [ProverX64V3Clmul.Trace.add_apply]
    rfl
  cnt := by
    show mR.regs.get64 .rbx = BitVec.ofNat 64 1
    rfl
  nLt := by decide
  inv := headInvR
  df := rfl
  regs := by
    intro r hr
    simp only [eoK, List.mem_singleton] at hr
    subst hr
    show mR.regs.get64 .r13 =
      BitVec.ofNat 64 (wordOf dR (BitVec.ofNat 64 0x21000000 + BitVec.ofNat 64 56) 8)
    rfl
  itW := .inl (by decide)
  zt := .inr fun env hz => by
    have h14 : env.regs .r14 = 0#64 := by
      rw [hz (.r14, .reg .r14) (List.mem_singleton_self _)]
      rfl
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r14) (env.regs .r14)) (BitVec.ofNat 64 0)) = _
    rw [h14]
    decide
  nt := fun b h => by
    simp only [eoK, Option.some.injEq] at h
    subst h
    show CmpOp.apply .ult .W64 (mR.regs.get64 .r15) (BitVec.ofNat 64 1025) = decide (1 < 2)
    rfl

/-- **C12.10 on the joint host**: `execute_once` is placed, `syscall` meets its futex contract (`joint`), and `stR k`
is at the head with the kit's facts, so the test selects its cut: here the inline path, one task. -/
theorem readyHead_selects : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k ∧ FutexWakeSpec 64 ∧
    AtHeadK eoK k ctxR TwoState.sT linesR 1 (stR k) ∧
    Eventually (step1 Host.exe) (fun u ↦
      (2 ≤ 1 ∧ 2 ≤ ctxR.X.T ∧ AtDrain eoK k ctxR 1 64 (stR k).data u) ∨
      ((1 < 2 ∨ ctxR.X.T < 2) ∧ AtInl eoK k ctxR eoD.rs (stR k).data u)) (stR k) := by
  obtain ⟨k, hk⟩ := placed_execOnce
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hf, -⟩, -⟩ := (joint (Nat.le_refl 64) 64).1
  exact ⟨k, hk, hf, headR k, Deployment.C12.Target.readyDispatchSelection_holds eoD k ctxR 1 64 64 hk
    (by decide) (by decide) hf _ _ _ (headR k)⟩

end

/-- **C12.10's premises hold together on `hostS`**, for the end state of the pool's setup that the witness library
supplies (`WarmProve.end_exists`). -/
example : Nonempty End ∧ ∀ [End], ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k ∧
    FutexWakeSpec 64 ∧ AtHeadK eoK k ctxR TwoState.sT linesR 1 (stR k) :=
  ⟨WarmProve.end_exists, by
    intro _
    obtain ⟨k, hk, hf, hh, -⟩ := readyHead_selects
    exact ⟨k, hk, hf, hh⟩⟩

#guard_axioms headInvR
#guard_axioms headR
#guard_axioms readyHead_selects

end ProverX64V3Clmul.Runtime.Witness.Joint
