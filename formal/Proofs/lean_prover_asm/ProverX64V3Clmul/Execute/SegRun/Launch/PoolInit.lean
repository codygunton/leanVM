module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Serial
public import ProverX64V3Clmul.Runtime.DispKit.InitInl
public import ProverX64V3Clmul.Runtime.DispKit.ThreadsU
public meta import ProverX64V3Clmul.Execute.SegRun.Launch.Kit
public meta import ProverX64V3Clmul.Runtime.DispKit.InitCall

/-!
# `segments::run` part (c) with the pool not set up: the segments' dispatch from `Launch` (2006)

`execute_once` sets the pool up only for more than `1024` events on two threads or more, so
`segments::run` can be its first dispatch: at `POOL`'s test (2024) the code then calls
`OnceLock<&Pool>::initialize` (4380 to 4381, back at 4382) and jumps to the lock (2028).

- One thread: no launch has it (`threads_two_of_launch`).
- Two threads or more: `seg_disp_uninit`, from `Launch` through the setup to a stop or the dispatch's end
  (`AtDoneK`), against the head's data after the setup (`SetupHead`).

`Launch` to `Ran` with the pool the setup made is open. The blocks the setup leaves live (the `Pool`, the
workers' array, the threads') belong to no list of `SegRunPost` (`LiveSwap σ σ' bl (bl' ++ eb ++ tn)`) or
`Sofar.swap`, so both must gain one; and that these blocks come from the runtime's or unmapped memory, which
`Handed` asks, is not stated by `PoolInitSpec` (`PoolSiteInv`'s `hnew`). `finish`'s two dispatches' setups
(the fixups' and the count pass's) are open too.

The hypotheses this file names, each open: `HeadInvU` at `Launch` (producer: `headInvU_launch`,
`Launch/SetupLaunch`, from `setupEnv`, `DispatchEnv`'s instance with the pool not set up); `PoolInitSpecDf`
(`PoolInitSpecDf.of_dfKept`); `PoolSetupHead`, what the setup asks beyond `HeadInvU` (the loaded
image); the drain set for the pool the setup made (`hdrain`, as `launch_pool`'s).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)

set_option Elab.async false

@[expose] public section

/-- The jumps with the setup's return's (4382, to the lock at 2028). -/
def jtI : List (Nat × Nat) := (4382, 2028) :: jt

/-- The cuts of the walk from `POOL`'s test to the setup's call: the dispatch's but the slow path (4380),
and the lock (2028). -/
def iCuts : List Nat := 2028 :: kCuts.filter (· ≠ 4380)

sym_walk segIni := run code jtI iCuts 2024 (onceS 2464)
sym_walk segIniB := run code jtI [2028] 4382 (callS 2464)
sym_walk segLock2 := run code jt kCuts 2028 (lockS 2464)

end

public section

/-- `POOL`'s test: the setup's call, or a leaf `PoolUninit` refutes. -/
theorem ok_segIni : initOk poolInitLabel [.rbx] 4382
    (lvOf (run code jtI iCuts 2024 (onceS 2464))) = true := by
  rw [segIni]; decide +kernel

/-- The setup's return: the jump to the lock. -/
theorem ok_segIniB : jmpOk 2028 [.rbx] (lvOf (run code jtI [2028] 4382 (callS 2464))) = true := by
  rw [segIniB]; decide +kernel

/-- The lock from 2028: `segD`'s checks. -/
theorem ok_segLock2 : leavesOk (lockGood segK kRs .rbp .r14 [.rbx] 3642 .rdx false) lockBad
    (lvOf (run code jt kCuts 2028 (lockS 2464))) = true := by
  rw [segLock2]; decide +kernel

theorem ok_segKr : setupKrOk segK kRs [.rbx] = true := by decide

variable [Host] {c : Ctx}

/-- **The dispatch's head's values** at data `d`: `IN_TASK`'s address the frame's word at `80`, the task
count its word at `88`. -/
theorem seg_head_vals {dc : DispCtx} {d : MachineData} {n : Nat}
    (hit : WordAt d.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat)
    (hn : WordAt d.dmem (dc.base + BitVec.ofNat 64 88) 8 n) :
    segK.itS.eval (segK.headEnv dc d) = dc.X.it ∧
      segK.nS.eval (segK.headEnv dc d) = BitVec.ofNat 64 n := by
  refine ⟨?_, ProverX64V3Clmul.Trace.eval_load hn⟩
  show (segK.headEnv dc d).load 0 80 8 = dc.X.it
  rw [ProverX64V3Clmul.Trace.eval_load (v := dc.X.it.toNat)
    (by show WordAt d.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat; exact hit)]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The segments' dispatch from `Launch` with the pool not set up**, two threads or more: through
`POOL`'s setup to a stop or the dispatch's end (`AtDoneK`), against the head's data `d1` after the setup,
where the kit's facts hold with the pool the setup made (`SetupHead`). -/
theorem seg_disp_uninit (hp : Placed code c.k) {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Launch c s t yp p n es' bl own σ tb st)
    {dc : DispCtx} (hbase : dc.base = c.R - 16#64) {line : BitVec 64 × Nat}
    (hU : HeadInvU segK dc σ line st.data) (hT2 : 2 ≤ dc.X.T) (hTlt : dc.X.T < 2 ^ 64)
    (hitW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat)
    {Sp Sd Sw : Nat} (hSp : Sp + 8 ≤ dc.S) (hSd : Sd + drainFrame + 8 ≤ dc.S) (hSw : Sw + 8 ≤ dc.S)
    (hinit : PoolInitSpecDf dc.rt Sp (dc.X.tbs 0) dc.X.off) (hwake : FutexWakeSpec Sw)
    (hE : PoolSetupHead segK dc σ line st.data) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ¬ segK.Stk dc q ∧ ¬ SharedU dc line q ∧ (st.data.dmem.get? q).isSome ∧
      ¬ σ.own q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hdrain : ∀ σ1 pl wp d1, SetupHead segK dc σ line st.data σ1 pl wp d1 →
      CallOrStop AtStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre Sd dc.X.T (segK.job dc (segmentCount n c.threads)) dc.X.cell 0 dc.X.w0 m ∧
          PreD σ1 (initLines line) m)
        (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
          Bf dc.rt σ1 dc.X.T (initCtx dc pl wp σ1.tls).X.tbs dc.X.off (initLines line) Val m m') ∧
      ∀ st', AtDrain segK c.k (initCtx dc pl wp σ1.tls) (segmentCount n c.threads) Sd d1 st' →
        PreD σ1 (initLines line) st'.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ1 pl wp d1, SetupHead segK dc σ line st.data σ1 pl wp d1 ∧
        ∃ σ' lines', AtDoneK segK c.k (initCtx dc pl wp σ1.tls) σ1 (initLines line) Bf Val d1
          σ' lines' st') st := by
  have hb := hL.base
  have hf := hU.fr
  have hfsz : segK.fsz = 2464 := rfl
  have hhr : segK.headRegs = [] := rfl
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have hn2 : 2 ≤ segmentCount n c.threads := by
    obtain ⟨v, hv, -⟩ := hL.pass
    exact (ProverAsm.Model.Segments.prep_segs hv.prep).1
  have hnW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 88) 8 (segmentCount n c.threads) := by
    have e : dc.base + BitVec.ofNat 64 88 = c.R + 72#64 := by rw [hbase]; bv_omega
    rw [e]; exact hL.segs
  have hstk : ∀ q, InRange dc.base segK.fsz q → ¬ SharedU dc line q := fun q hq ↦
    hU.stackX q (hf.frame_stk hq)
  obtain ⟨hvi, hvn⟩ := seg_head_vals hitW hnW
  have hH : AtHeadU segK c.k dc (segmentCount n c.threads) st :=
    { pc := hb.at'.1
      rsp := by rw [hb.at'.2, hR]
      it := hvi
      cnt := hvn
      nLt := wordAt8_lt hnW
      df := hb.df
      nt := fun _ h ↦ by cases h
      regs := fun _ hr ↦ by rw [hhr] at hr; cases hr
      fr := hf
      frMapped := fun i hi ↦ hU.stkMapped _ (hf.frame_stack hi)
      frIt := fun q hq e ↦ hstk q hq (e ▸ sharedU_it)
      frTopo := fun q hq h ↦ hstk q hq (.inr (.inl (.inl h)))
      topo := hU.pub.topo
      inTask := hU.pub.inTask
      topoNw := hU.pub.topoNw
      itStatics := hU.pub.itStatics }
  refine Eventually.bind (head_stepTU segH hp hH hn2) fun s1 h1 ↦ ?_
  rcases h1 with ⟨-, hTm⟩ | h1
  · rw [Nat.mod_eq_of_lt hTlt] at hTm
    exact absurd hT2 (by omega)
  refine Eventually.bind (poolSetup_step hp (lv := lvOf (run code jtI iCuts 2024 (onceS 2464)))
    (lv' := lvOf (run code jtI [2028] 4382 (callS 2464)))
    (segIni.trans (by rw [segIni]; rfl)) ok_segIni (segIniB.trans (by rw [segIniB]; rfl)) ok_segIniB
    ok_segKr segD.okSl segD.okHs hSp hinit hU hE h1) fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ1, pl, wp, d1, hS, hT⟩
  · exact .done _ (.inl h2)
  -- the head's frame words after the setup
  have hfw : ∀ {o v : Nat}, 40 ≤ o → o + 8 ≤ 2464 → WordAt st.data.dmem (dc.base + BitVec.ofNat 64 o) 8 v →
      WordAt d1.dmem (dc.base + BitVec.ofNat 64 o) 8 v := fun {o _} h40 ho hw ↦
    hw.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      have ho' : o + i < segK.fsz := by omega
      refine hS.frame hU hE (DispKit.inRange_of_lt _ ho') (not_headW hU (by omega) ho' fun s hs ↦ ?_)
      have es : segK.slots = [(32, 8, .lock)] := rfl
      rw [es, List.mem_singleton] at hs
      subst hs
      exact offSlot_of hf ho' (by rw [hfsz]; decide) (.inr (by show 32 + 8 ≤ o + i; omega))
  have hitW1 := hfw (o := 80) (by decide) (by decide) hitW
  obtain ⟨hvi1, hvn1⟩ := seg_head_vals (dc := initCtx dc pl wp σ1.tls) (d := d1) hitW1
    (hfw (o := 88) (by decide) (by decide) hnW)
  have hK : AtHeadK segK c.k (initCtx dc pl wp σ1.tls) σ1 (initLines line)
      (segmentCount n c.threads) ⟨d1, st.pc⟩ :=
    { pc := hH.pc
      rsp := by
        show d1.regs.get64 .rsp = _
        rw [hS.regs]
        exact hH.rsp
      it := hvi1
      cnt := hvn1
      nLt := hH.nLt
      inv := hS.inv
      df := hS.df.trans hH.df
      regs := fun _ hr ↦ by rw [hhr] at hr; cases hr
      itW := .inr (.inr (.inl hitW1))
      zt := .inl rfl }
  obtain ⟨hd, hpreD⟩ := hdrain σ1 pl wp d1 hS
  refine (disp_spec_atKT (c := initCtx dc pl wp σ1.tls) (σc := σ1) (lines := initLines line)
    (n := segmentCount n c.threads) (sh := ⟨d1, st.pc⟩) (Bf := Bf) (Val := Val) (PreD := PreD) segD hp
    (lv := lvOf (run code jt kCuts 2028 (lockS 2464)))
    (segLock2.trans (by rw [segLock2]; rfl)) ok_segLock2 hSd hSw hwake
    (fun q hq ↦ ⟨(hBf q hq).1, fun hsh ↦ ?_⟩) hd hpreD ⟨hK, hT⟩).mono
    fun _ h ↦ h.imp_right fun h ↦ ⟨σ1, pl, wp, d1, hS, h⟩
  -- the job's output bytes are none of the shared bytes after the setup
  obtain ⟨-, h2, h3, h4⟩ := hBf q hq
  rcases hsh with (⟨-, h⟩ | h | ⟨i, -, h⟩) | h
  · exact (hS.fresh q h).elim h4 (not_isNone_of_isSome h3)
  · exact h2 (.inr (.inr (.inl h)))
  · by_cases h0 : i = 0
    · subst h0; exact h2 (.inl h)
    · simp only [initLines, h0, ↓reduceIte] at h
      exact not_inScratch_empty_lines h
  · exact h2 (.inr h)

#guard_axioms seg_disp_uninit

end

end ProverX64V3Clmul.Execute.SegRun.Launch
