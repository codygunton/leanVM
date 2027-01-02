module

public import ProverX64V3Clmul.Trace.Append.Body.XWin
public import ProverX64V3Clmul.Runtime.WakeLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWin
public meta import ProverX64V3Clmul.Runtime.WakeLoop
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The wake loop of the `XOR` table's publication (x86-64)

`append_xwake`: from the wake loop's setup (`AtXWake`, `.LBB507_75`, block 84), with the dispatch lock held and the job in the
`Pool`, `RowSet::append` loads the workers' array (the `Pool`'s word at `poolWorkers`, 576) into R14, the limit `24 (T - 1)`
into RBX, `syscall`'s address (its GOT slot) into R15 and the counter `0` into R12, then wakes the workers `1` to `T - 1`
(`WakeLoop.wake_loop`, the generic loop on the registers `xwakeR`): a worker parked and started has its thread's parker word
exchanged with `1`, and where it was `-1` a futex wake through R15 (`FutexWakeSpec Sw`, the call's premise, on `Sw` bytes of
stack below `F - 8`). Past the last worker the code is at `drain`'s call (`.LBB507_50`, block 56, `AtXDrain`), the lock still
held. `drain`, the closing of `entry`, the wait for the workers and the lock's release come after `drain`'s call, so they are
not here.

The workers' array and each started worker's parker word are the entry's (`PoolAt`, `PoolPre.parker`: `WakeOk`): the array is
the pool's memory off the `Pool` (`PoolPre.workers`), so the head (`XHead.poolMem`), the lock, the guard and the window
(`XWin.same`) left it. The futex wake's stack is below the frame (`low`), off the pool's memory (`EntryOk.shared`). Memory
changes only at the started workers' parker words and that stack (`Woken`); the lock's word stays `1`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode)

@[expose] public section

/-- From `drain`'s call (`.LBB507_50`, block 56) to the end of the wake loop (block 91): the loop's blocks and the cut it ends
at, which must be in one segment. -/
def xwakeSeg : List Directive :=
  b56 ++ (b57 ++ (b58 ++ (b59 ++ (b60 ++ (b61 ++ (b62 ++ (b63 ++ (b64 ++ (b65 ++ (b66 ++ (b67 ++ (b68 ++ (b69 ++ (b70 ++
  (b71 ++ (b72 ++ (b73 ++ (b74 ++ (b75 ++ (b76 ++ (b77 ++ (b78 ++ (b79 ++ (b80 ++ (b81 ++ (b82 ++ (b83 ++ (b84 ++ (b85
  ++ (b86 ++ (b87 ++ (b88 ++ (b89 ++ (b90 ++ b91))))))))))))))))))))))))))))))))))

theorem xwakeSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xwakeSeg (K + b56Offset) := by
  have h91 := b91_in_code
  have h90 := isInfixAt_append_of' b90_in_code b90_next h91
  have h89 := isInfixAt_append_of' b89_in_code b89_next h90
  have h88 := isInfixAt_append_of' b88_in_code b88_next h89
  have h87 := isInfixAt_append_of' b87_in_code b87_next h88
  have h86 := isInfixAt_append_of' b86_in_code b86_next h87
  have h85 := isInfixAt_append_of' b85_in_code b85_next h86
  have h84 := isInfixAt_append_of' b84_in_code b84_next h85
  have h83 := isInfixAt_append_of' b83_in_code b83_next h84
  have h82 := isInfixAt_append_of' b82_in_code b82_next h83
  have h81 := isInfixAt_append_of' b81_in_code b81_next h82
  have h80 := isInfixAt_append_of' b80_in_code b80_next h81
  have h79 := isInfixAt_append_of' b79_in_code b79_next h80
  have h78 := isInfixAt_append_of' b78_in_code b78_next h79
  have h77 := isInfixAt_append_of' b77_in_code b77_next h78
  have h76 := isInfixAt_append_of' b76_in_code b76_next h77
  have h75 := isInfixAt_append_of' b75_in_code b75_next h76
  have h74 := isInfixAt_append_of' b74_in_code b74_next h75
  have h73 := isInfixAt_append_of' b73_in_code b73_next h74
  have h72 := isInfixAt_append_of' b72_in_code b72_next h73
  have h71 := isInfixAt_append_of' b71_in_code b71_next h72
  have h70 := isInfixAt_append_of' b70_in_code b70_next h71
  have h69 := isInfixAt_append_of' b69_in_code b69_next h70
  have h68 := isInfixAt_append_of' b68_in_code b68_next h69
  have h67 := isInfixAt_append_of' b67_in_code b67_next h68
  have h66 := isInfixAt_append_of' b66_in_code b66_next h67
  have h65 := isInfixAt_append_of' b65_in_code b65_next h66
  have h64 := isInfixAt_append_of' b64_in_code b64_next h65
  have h63 := isInfixAt_append_of' b63_in_code b63_next h64
  have h62 := isInfixAt_append_of' b62_in_code b62_next h63
  have h61 := isInfixAt_append_of' b61_in_code b61_next h62
  have h60 := isInfixAt_append_of' b60_in_code b60_next h61
  have h59 := isInfixAt_append_of' b59_in_code b59_next h60
  have h58 := isInfixAt_append_of' b58_in_code b58_next h59
  have h57 := isInfixAt_append_of' b57_in_code b57_next h58
  have h56 := isInfixAt_append_of' b56_in_code b56_next h57
  exact Placed.infix hp h56 (append_ne_nil (ne_nil_of_length b56_length (by decide)))

/-- The loop's registers: the counter R12, the limit RBX, the workers' array R14, `syscall` R15; R13 (the pool) and RBP kept. -/
def xwakeR : WakeRegs := ⟨.r12, .rbx, .r14, .r15, [.r13, .rbp]⟩

/-- The setup's start: region 0 the `Pool` (R13), region 1 `syscall`'s GOT slot, both read only. -/
def xsetupS : SState := initRo [0, 1] [640, 8] [(.r13, .ptr 0 0)] [] [] [(.label "syscall@GOTPCREL", 1, 0)]

/-- The walks' cuts: `drain`'s call (0), a worker's head (145, `.LBB507_77`), a parked started worker (152). -/
def xwakeCuts : List Nat := [0, 145, 152]

end

set_option Elab.async false

-- The setup, from `.LBB507_75` (134) to the first worker's head.
sym_walk wXSetup := run xwakeSeg (jumpTable xwakeSeg) xwakeCuts 134 xsetupS
-- A worker's head.
sym_walk wXWH := run xwakeSeg (jumpTable xwakeSeg) xwakeCuts 145 xwakeR.wakeS
-- A parked started worker.
sym_walk wXWP := run xwakeSeg (jumpTable xwakeSeg) xwakeCuts 152 xwakeR.parkS
-- Back from the futex wake.
sym_walk wXWO := run xwakeSeg (jumpTable xwakeSeg) xwakeCuts 164 (init [])

@[expose] public section

section
variable [Kraken.Labels]

/-- **The `XOR` table's wake loop**, as the generic loop takes it. -/
def xwakeW : WakeCode xwakeSeg xwakeR where
  jt := jumpTable xwakeSeg
  cuts := xwakeCuts
  head := 145
  park := 152
  back := 164
  done := 0
  h0 := wXWH.S0
  h1 := wXWH.S1
  h2 := wXWH.S2
  wH_eq := wXWH
  h0_S := by decide
  h1_S := by decide
  h2_S := by decide
  p0 := wXWP.S0
  p1 := wXWP.S1
  wP_eq := wXWP
  p0_S := by decide
  p1_S := by decide
  o0 := wXWO.S0
  wO_eq := wXWO
  o0_S := by decide
  saved := by decide

omit [Kraken.Labels] in
/-- The futex wake of a parked worker has count `1` (RCX, `FUTEX_WAKE`'s `val`): a wake of one. -/
theorem xwakeW_count : xwakeW.p1.reg .rcx = some (.lit 1) := by decide

end

section
variable [Host]

/-- **The workers woken**, from the machine `mW` at the wake loop's setup to `md`: memory changed only at the started workers'
parker words and the futex wake's stack below `F - 8` (`Woken`); the lock's word still `1`; RSP `F`, the direction flag clear,
R13 the pool, RBP `0`. -/
structure XWoken (C : CallG) (Sw : Nat) (mW md : MachineData) : Prop where
  woken : Woken C.wp C.T (ProverX64V3Clmul.Runtime.WakeLoop.wakeSt C.F Sw) mW.dmem md.dmem
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  rsp : reg md .rsp = C.F
  df : md.df = false
  r13 : reg md .r13 = C.p
  rbp : reg md .rbp = 0

/-- **At `drain`'s call** (`.LBB507_50`, block 56's first directive), the dispatch lock held: the state at the lock (`XHead` at
`mL`), the window written (`XWin`, to the machine `mW` at the wake loop's setup), and the workers woken (`XWoken`). -/
def AtXDrain (K0 : Nat) (rt : Runtime) (S Sw : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL mW : MachineData, st.pc = Host.addrOf (K0 + b56Offset) ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧
    XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW ∧ XWoken C Sw mW st.data

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

omit [Host] in
/-- The futex wake's stack below the frame is `low`. -/
theorem wakeSt_low (hF : FrameFit S C.F) (hSw : Sw ≤ S) {q : BitVec 64}
    (h : ProverX64V3Clmul.Runtime.WakeLoop.wakeSt C.F Sw q) : low C.F S q := by
  have h1 := hF.lo
  have h2 := hF.hi
  unfold ProverX64V3Clmul.Runtime.WakeLoop.wakeSt InRange at h
  unfold low InRange
  bv_omega

/-! ## The run -/

/-- **The wake loop of `RowSet::append`'s `XOR` publication** (x86-64): from the wake loop's setup (`AtXWake`), for a call with
`AppendCallSite` and `syscall`'s futex wake on `Sw` bytes of stack (`FutexWakeSpec Sw`, the only contract called), the pinned
code, placed at `K0`, wakes the workers `1` to `T - 1` and reaches `drain`'s call (`AtXDrain`), the dispatch lock held. -/
theorem append_xwake {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m)
    (hwake : FutexWakeSpec Sw) {st : MachineState} (hs : AtXWake rt S C m st) :
    Eventually (step1 Host.exe) (AtXDrain K0 rt S Sw C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, hpc, hn, hT, r, x⟩ := hs
  have hP := h.toAppendCallPre
  have hp : Placed xwakeSeg (K0 + b56Offset) := xwakeSeg_placed hcode
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hmapP, hnwP, -, -⟩ := r.lockFree h hT
  have hsp : reg st.data .rsp = C.F := x.rsp.trans r.frame.rsp
  have hdf : st.data.df = false := x.df.trans r.frame.df
  have h24 : 24 * C.T < 2 ^ 64 := mul24_lt (by
    have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  -- The pool's memory is off the frame and its stack; off the `Pool`'s bytes it is the entry's.
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have lockIn : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun q hq ↦ by unfold InRange poolDispatchLock ProverAsm.Runtime.poolBytes at *; bv_omega
  have eqM : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q →
      st.data.dmem.get? q = m.dmem.get? q := fun q hq hn' ↦
    (x.same q fun hw ↦ hw.elim (fun hl ↦ hn' (lockIn q hl)) fun hw ↦ hw.elim
      (fun hs ↦ poolLow q hq (slot_range_low hF (by omega) hs)) fun hw ↦ hn' hw.pool.1).trans (r.poolMem h hT q hq)
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n1 := (PoolAt.bytes hpa).2
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at n1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff n1] at h2
    unfold Apart at hA
    omega
  have hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    eqM q ⟨hT, .inr (.inl hq)⟩ (arrOff q hq)
  -- A started worker's parker word: the pool's memory at the entry, off the `Pool` and the array.
  have parkM : ∀ i < C.T, WordAt st.data.dmem (onceAddr C.wp i) 4 0 → ∀ j < 4,
      PoolMem C.p C.wp C.T m.dmem (parkerOf st.data.dmem C.wp i + BitVec.ofNat 64 j) ∧
        ¬ InRange C.p ProverAsm.Runtime.poolBytes (parkerOf st.data.dmem C.wp i + BitVec.ofNat 64 j) := fun i hi ho j hj ↦ by
    have ho0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho
    rw [parkerOf_congr hi hArr]
    exact ⟨⟨hT, .inr (.inr ⟨i, hi, ho0, inRange_ofLt hj⟩)⟩, ((PP.parker i hi ho0).2 j hj).1⟩
  have hwk : WakeOk C.p C.wp C.T st.data.dmem := PP.wakeOk.of_agree hArr
  have hctx : ProverX64V3Clmul.Runtime.WakeLoop.WCtx Sw C.F C.p C.wp C.T st.data.dmem :=
    ⟨by have := hF.lo; have := hP.sw; omega, hF.al, hwk,
      fun i hi ↦ by rw [hArr _ (inRange_ofLt hi)]; exact (PoolAt.array hpa).1 i hi,
      fun q hq ↦ x.kept _ (r.rs.lowOk q (wakeSt_low hF hP.sw hq)).1,
      fun q hq hst ↦ poolLow q ⟨hT, .inr (.inl hq)⟩ (wakeSt_low hF hP.sw hst),
      fun i hi ho j hj hst ↦ poolLow _ (parkM i hi ho j hj).1 (wakeSt_low hF hP.sw hst),
      fun i hi ho j hj ↦ by
        have ho0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho
        rw [eqM _ (parkM i hi ho j hj).1 (parkM i hi ho j hj).2, parkerOf_congr hi hArr]
        exact PoolAt.parkerMapped hT hpa hi ho0 j hj,
      h24, fun i hi ↦ x.kept _ (r.rs.lowOk _ (by
        have h1 := hF.lo
        have h2 := hF.hi
        unfold low InRange
        bv_omega)).1⟩
  -- `syscall`'s GOT slot: the runtime's at the lock, off the pool's memory and the frame.
  have hgs := r.rs.rt.2.2.1 "syscall" hsys
  have hgot : WordAt st.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgs.1.of_agree fun i hi ↦ x.same _ fun hw ↦ by
      have hpool : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → q ≠ gotAddr "syscall" + BitVec.ofNat 64 i :=
        fun q hq e ↦ PP.got _ hsys i hi (e ▸ ⟨hT, .inl hq⟩)
      rcases hw with hl | hs | hw
      · exact hpool _ (lockIn _ hl) rfl
      · refine hP.got _ hsys i hi ?_
        have hl := slot_range_low hF (by omega) hs
        unfold low InRange at hl
        unfold InRange
        omega
      · exact hpool _ hw.pool.1 rfl
  -- The setup's walk: region 0 the `Pool`, region 1 `syscall`'s GOT slot.
  let env : Env := { Env.ofMachine st.data [(C.p, ProverAsm.Runtime.poolBytes), (gotAddr "syscall", 8)] with
    roRegions := [0, 1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ x.kept _ (hmapP i hi), hnwP⟩, ⟨hgot.1, hgs.2.1⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' hr _ h1 _
    have h2' : r' < 2 := (List.getElem?_eq_some_iff.mp h1).1
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
  have hm0 : Match env xsetupS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    show reg st.data .r13 = C.p + BitVec.ofInt 64 0
    rw [x.r13, add_ofInt_zero]
  have hL576 : env.load 0 576 8 = C.wp := by
    have hw : WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolWorkers) 8 C.wp.toNat :=
      (PoolAt.workers hpa).1.of_agree fun i hi ↦
        (x.same _ fun hw ↦ hw.elim (fun hl ↦ by unfold InRange poolDispatchLock poolWorkers at hl; bv_omega)
          fun hw ↦ hw.elim (fun hs ↦ poolLow _ ⟨hT, .inl (by unfold InRange ProverAsm.Runtime.poolBytes poolWorkers; bv_omega)⟩
            (slot_range_low hF (by omega) hs)) fun hw ↦ by
              unfold WinW InRange poolCounter poolEntry poolExited poolJob poolWorkers at hw; bv_omega).trans
        (r.poolMem h hT _ ⟨hT, .inl (by unfold InRange ProverAsm.Runtime.poolBytes poolWorkers; bv_omega)⟩)
    rw [eval_load (v := C.wp.toNat) hw, ofNat_toNat']
  have hLgot : env.load 1 0 8 = (Kraken.label! "syscall").toBitVec := by
    rw [eval_load (v := (Kraken.label! "syscall").toBitVec.toNat)
      (by show WordAt st.data.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _; rw [add_ofNat_zero]; exact hgot),
      ofNat_toNat']
  have hlim : (Sym.bin .add .W64 (.lit 18446744073709551592) (.reg .rbx)).eval env =
      BitVec.ofNat 64 (24 * (C.T - 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rbx) = _
    rw [x.rbx, add_apply]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine walk_then hp wXSetup hwf ⟨trivial, trivial⟩ (hpc.trans (hp.label rfl)) hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  have hd1 : d1.dmem = st.data.dmem := hm1.dmem_eq_ro hwf rfl
  have hk : ∀ r ∈ [Reg64.rsp, .r13, .rbp], reg d1 r = reg st.data r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hm1.regs .rsp _ rfl
    · exact (hm1.regs .r13 _ rfl).trans (by show C.p + BitVec.ofInt 64 0 = reg st.data .r13; rw [add_ofInt_zero, x.r13])
    · exact hm1.regs .rbp _ rfl
  have hhead : ProverX64V3Clmul.Runtime.WakeLoop.WHead (K0 + b56Offset) xwakeW C.F C.wp (fun r ↦ reg d1 r) C.T Sw 0
      st.data.dmem ⟨d1, pc1⟩ :=
    ⟨hpc1, by omega, (hk .rsp (by simp)).trans hsp, hm1.df.trans hdf, hm1.regs .r12 _ rfl,
      (hm1.regs .rbx _ rfl).trans hlim, (hm1.regs .r14 _ rfl).trans hL576, (hm1.regs .r15 _ rfl).trans hLgot,
      fun _ _ ↦ rfl, by
        show Woken C.wp C.T (ProverX64V3Clmul.Runtime.WakeLoop.wakeSt C.F Sw) st.data.dmem d1.dmem
        rw [hd1]
        exact Woken.refl _ _ _ _⟩
  refine Eventually.bind (ProverX64V3Clmul.Runtime.WakeLoop.wake_loop hp xwakeW hctx hwake _ 0 rfl _ hhead) fun st2 h2 ↦ .done _ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hkeep2, hwk2⟩ := h2
  -- The lock's word: neither a parker word nor the futex wake's stack.
  have hlock : WordAt st2.data.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1 :=
    x.lock.of_agree fun i hi ↦ hwk2.2 _ fun hx ↦ by
      have hin := lockIn _ (inRange_ofLt (n := 4) hi)
      rcases hx with ⟨j, hj, ho, hpk⟩ | hst
      · have := ((hwk.parker j hj ho).2 (_ - parkerOf st.data.dmem C.wp j).toNat hpk).1
        rw [addr_of_sub'] at this
        exact this hin
      · exact poolLow _ ⟨hT, .inl hin⟩ (wakeSt_low hF hP.sw hst)
  exact ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, st.data, hpc2, hn, hT, r, x,
    hwk2, hlock, hrsp2, hdf2, (hkeep2 .r13 (by simp [xwakeR])).trans ((hk .r13 (by simp)).trans x.r13),
    (hkeep2 .rbp (by simp [xwakeR])).trans ((hk .rbp (by simp)).trans x.rbp)⟩

end

end

#guard_axioms wakeSt_low
#guard_axioms append_xwake

end ProverX64V3Clmul.Trace.Append.Body
