module

public import ProverX64V3Clmul.Execute.ExecOnce.DispHead
public meta import ProverX64V3Clmul.Execute.ExecOnce.Disp
public import ProverX64V3Clmul.Runtime.DispKit.InitInl
public meta import ProverX64V3Clmul.Runtime.DispKit.InitCall

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch from `tlsC` with the pool not set up

`execute_with`'s first dispatch (`ProveStateUninit`) finds `POOL` not initialized: at its test (259)
the code calls `OnceLock<&Pool>::initialize` (3129 to 3130, back at 3131), jumps to the lock (262)
and goes on as with a pool. With fewer than two tasks or threads it never reads `POOL`.

- `Disp.dIni`, `Disp.dIniB`, `Disp.dLock2`: the walks from the test to the call, from its return to
  the lock, and from the lock to the wake loop's setup, with their checks;
- `eo_initPre`: `PoolInitSpec`'s precondition at the call;
- `eo_disp_ends`: the second half of `eo_disp_uninit`, from the head's walk's ends, against head data
  with `tlsC`'s registers;
- `eo_disp_uninit`: from `tlsC` to a stop, the dispatch's end with the pool not set up (`AtDoneU`,
  the inline path, `POOL` still not initialized), or its end with the pool the setup made (`AtDoneK`
  for `initCtx`, from the head's data after the setup, `SetupHead`).

The hypotheses this file names, each open:

- `EoUninitSite`: the head's facts before the setup (`HeadInvU`) at `tlsC`. Producer: the caller's
  per-thread invariant, `ProveStateUninit` with `EnvApart`, kept along P0 and P1 (as `EoPoolSite`).
- `PoolSetupHead`: what the setup asks at the head beyond `HeadInvU` (`DispKit/InitInv`): facts of the loaded
  image, stated at the function's entry;
- `PoolInitSpecDf`: the setup's contract with the direction flag. Producer:
  `PoolInitSpecDf.of_dfKept`, from the trusted `PoolInitSpec` and `DfKept`.
- `EoDrainInit`: the drain set (`eo_disp`'s `hdrain`, `hpreD`) for the pool the setup made, whichever
  it is. Producer: that of `eo_disp`'s, the `SegRun` launch's and `PlanJob` owners.
- The trampoline's contract with the dispatcher's scratch only (`htr`, `hpreI`), the job's output
  bytes mapped and none of the runtime's at the head (`hBf`): the `PlanJob` owner.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoI eoH eoRs lvOf pCuts stops)

set_option Elab.async false

namespace Disp

@[expose] public section

/-- The registers the walks through the setup keep: those the head's walk names. -/
def initKr : List Reg64 := [.rbx, .rbp, .r13, .r14]

/-- The cuts of the walk from `POOL`'s test to the setup's call: the slow paths but the call's
(3129), the lock (262), the wake loop's setup. -/
def iCuts : List Nat :=
  [3132, 3139, 3146, 3157, 3164, 3171, 3177, 3187, 3201, 3288, 3298, 369, 262, 418]

sym_walk dIni := run code jt iCuts 259 (onceS 2912)
sym_walk dIniB := run code jt [262] 3131 (callS 2912)
sym_walk dLock2 := run code jt pCuts 262 (lockS 2912)

end

public section

/-- `POOL`'s test: the setup's call, or a leaf `PoolUninit` refutes. -/
theorem ok_dIni : initOk poolInitLabel initKr 3131
    (lvOf (run code jt iCuts 259 (onceS 2912))) = true := by
  rw [dIni]; decide +kernel

/-- The setup's return: the jump to the lock. -/
theorem ok_dIniB : jmpOk 262 initKr (lvOf (run code jt [262] 3131 (callS 2912))) = true := by
  rw [dIniB]; decide +kernel

/-- The lock from 262: `eoD`'s checks. -/
theorem ok_dLock2 : leavesOk (lockGood eoK eoRs .r15 .r14 [.rbx] 418 .rcx false) lockBad
    (lvOf (run code jt pCuts 262 (lockS 2912))) = true := by
  rw [dLock2]; decide +kernel

theorem ok_initKr : setupKrOk eoK eoRs initKr = true := by decide

end

end Disp

@[expose] public section

/-- **The head's facts before the pool's setup**: at `tlsC`, `HeadInvU` for some runtime state and the
dispatcher's scratch lines. -/
def EoUninitSite [Host] (k : Nat) (c : Call) (X : DispPool) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (tb : BitVec 64) : Prop :=
  ∀ g st, AtC k c tlsC (PTls c nc hs ctrl N tb) g st →
    ∃ σc line, HeadInvU eoK (eoCtx c X) σc line st.data

/-- **The drain set for the pool the setup made**, `n` tasks, from the head's data `d0`: for each head
after the setup (`SetupHead`), `drain`'s contract on the job in `DispPost`'s shape and its site
precondition. -/
def EoDrainInit [Host] (k : Nat) (c : Call) (X : DispPool) (σc : RtState) (line : BitVec 64 × Nat)
    (n Sd : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (d0 : MachineData) : Prop :=
  ∀ σ1 p wp d1, SetupHead eoK (eoCtx c X) σc line d0 σ1 p wp d1 →
    CallOrStop AtStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd X.T (eoK.job (eoCtx c X) n) X.cell 0 X.w0 m ∧ PreD σ1 (initLines line) m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σ1 X.T (initCtx (eoCtx c X) p wp σ1.tls).X.tbs X.off (initLines line) Val m m') ∧
    ∀ st', AtDrain eoK k (initCtx (eoCtx c X) p wp σ1.tls) n Sd d1 st' → PreD σ1 (initLines line) st'.data

end

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-- **`PoolInitSpec`'s precondition at the setup's call** (3129), from the head's facts before the
setup, what the setup asks beyond them (`PoolSetupHead`) and memory changed since only on the call's stack and at
`IN_TASK`. -/
theorem eo_initPre {X : DispPool} {σc : RtState} {line : BitVec 64 × Nat} {d0 m : MachineData}
    (hU : HeadInvU eoK (eoCtx c X) σc line d0) (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ eoK.Stk (eoCtx c X) q ∨ q = X.it))
    (hr : rspOf m = (eoCtx c X).base + 8#64) {S : Nat} (hS : S + 8 ≤ c.S)
    (hE : PoolSetupHead eoK (eoCtx c X) σc line d0) (hdf : m.df = false) :
    PoolInitPre c.rt S σc X.T (X.tbs 0) X.off m :=
  hU.poolInit_pre hkm hsm hr hS hE hdf

/-- **The head's frame word at the kit's `56` after the setup** is `tlsC`'s. -/
theorem eo_setup56 {X : DispPool} {σc σ1 : RtState} {line : BitVec 64 × Nat} {d0 d1 : MachineData}
    {p wp : BitVec 64} (hU : HeadInvU eoK (eoCtx c X) σc line d0)
    (hE : PoolSetupHead eoK (eoCtx c X) σc line d0)
    (h : SetupHead eoK (eoCtx c X) σc line d0 σ1 p wp d1) {i : Nat} (hi : i < 8) :
    d1.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) =
      d0.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) := by
  have hf := hU.fr
  have hfsz : eoK.fsz = 2912 := rfl
  have ho : 56 + i < eoK.fsz := by omega
  refine h.frame hU hE (DispKit.inRange_of_lt _ ho) (not_headW hU (by omega) ho fun s hs ↦ ?_)
  have hsl : s.1 + s.2.1 ≤ 56 := (by decide : ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 56) s hs
  exact offSlot_of hf ho (by omega) (.inr (by omega))

/-- **`Plan::new`'s dispatch from the head's walk's ends with the pool not set up**: from the inline
path's head or `POOL`'s test, against head data `d0` with `tlsC`'s registers, flag and frame word at the
kit's `56` (`tlsC`'s own data, or the memory after `TOPOLOGY`'s setup), to `eo_disp_uninit`'s ends. -/
theorem eo_disp_ends (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64}
    {X : DispPool} (hit : TlsIt X tb) {Sp Sd Si Sw : Nat} (hSp : Sp + 8 ≤ c.S)
    (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S)
    (hinit : PoolInitSpecDf c.rt Sp (X.tbs 0) X.off) (hwake : FutexWakeSpec Sw) {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {d0 : MachineData} (hrg : d0.regs = st.data.regs) (hdf : d0.df = st.data.df)
    (hw : ∀ i < 8, d0.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) =
      st.data.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)))
    {σc : RtState} {line : BitVec 64 × Nat} (hU : HeadInvU eoK (eoCtx c X) σc line d0)
    (hE : PoolSetupHead eoK (eoCtx c X) σc line d0)
    (hBf : ∀ q, Bf q → ¬ eoK.Stk (eoCtx c X) q ∧ ¬ SharedU (eoCtx c X) line q ∧
      (d0.dmem.get? q).isSome ∧ ¬ σc.own q)
    (hdrain : EoDrainInit k c X σc line ((hs.length + 1023) / 1024) Sd Bf Val PreD d0)
    (htr : CallOrStop AtStop (Kraken.label! eoK.tramp)
      (fun m ↦ reg m .rdi = eoK.e (eoCtx c X) ∧ reg m .rsi = 0#64 ∧
        reg m .rdx = BitVec.ofNat 64 ((hs.length + 1023) / 1024) ∧ 0 < (hs.length + 1023) / 1024 ∧
        StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ WordAt m.dmem X.cell 8 X.w0 ∧
        X.w0 < X.T ∧ PreI σc (lineU line) m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc 1 X.tbs X.off (lineU line) Val))
    (hpreI : ∀ st', AtTrampU eoK k (eoCtx c X) ((hs.length + 1023) / 1024) d0 st' →
      PreI σc (lineU line) st'.data)
    (hempty : (hs.length + 1023) / 1024 = 0 →
      Val σc (lineU line) σc (lineU line) d0 d0)
    {s1 : MachineState} (h1 : AtInlU eoK k (eoCtx c X) eoRs d0 s1 ∨
      AtPoolU eoK eoRs k (eoCtx c X) 259 ((hs.length + 1023) / 1024) d0 s1) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ σ' lines', AtDoneU eoK k (eoCtx c X) σc line Bf Val d0 σ' lines' st') ∨
      ∃ σ1 p wp d1, SetupHead eoK (eoCtx c X) σc line d0 σ1 p wp d1 ∧
        ∃ σ' lines', AtDoneK eoK k (initCtx (eoCtx c X) p wp σ1.tls) σ1 (initLines line) Bf Val d1
          σ' lines' st') s1 := by
  obtain ⟨-, r2, r3, -, -, r6, r7, -⟩ := eo_headRegs he2 hit hA hrg hdf hw
  rcases h1 with h1 | h1
  · -- the inline path: the pool stays not set up
    exact (inl_doneU eoI hp hU ⟨r2, r3, r6, r7⟩ eoD.okSl eoD.okHs eoD.okN (by decide)
      (fun q hq => ⟨(hBf q hq).1, (hBf q hq).2.1⟩) hSi htr hpreI hempty h1).mono
      fun _ h => h.imp_right .inl
  · -- the setup, then the pool's path from the lock
    refine Eventually.bind (poolSetup_step hp (lv := lvOf (run code jt Disp.iCuts 259 (onceS 2912)))
      (lv' := lvOf (run code jt [262] 3131 (callS 2912)))
      (Disp.dIni.trans (by rw [Disp.dIni]; rfl)) Disp.ok_dIni
      (Disp.dIniB.trans (by rw [Disp.dIniB]; rfl)) Disp.ok_dIniB Disp.ok_initKr eoD.okSl eoD.okHs hSp
      hinit hU hE h1) fun s2 h2 => ?_
    rcases h2 with h2 | ⟨σ1, p, wp, d1, hS, hT⟩
    · exact .done _ (.inl h2)
    have hK : AtHeadK eoK k (initCtx (eoCtx c X) p wp σ1.tls) σ1 (initLines line)
        ((hs.length + 1023) / 1024) ⟨d1, st.pc⟩ :=
      eo_headK_of (X := (initCtx (eoCtx c X) p wp σ1.tls).X) he2 hit hA (hS.regs.trans hrg)
        (hS.df.trans hdf) (fun i hi => (eo_setup56 hU hE hS hi).trans (hw i hi)) hS.inv
    obtain ⟨hd, hpreD⟩ := hdrain σ1 p wp d1 hS
    refine (disp_spec_atK (c := initCtx (eoCtx c X) p wp σ1.tls) (σc := σ1) (lines := initLines line)
      (n := (hs.length + 1023) / 1024) (sh := ⟨d1, st.pc⟩) (Bf := Bf) (Val := Val) (PreD := PreD) eoD hp
      (lv := lvOf (run code jt pCuts 262 (lockS 2912)))
      (Disp.dLock2.trans (by rw [Disp.dLock2]; rfl)) Disp.ok_dLock2 hSd hSw hwake
      (fun q hq => ⟨(hBf q hq).1, fun hsh => ?_⟩) hd hpreD ⟨hK, hT⟩).mono
      fun _ h => h.imp_right fun h => .inr ⟨σ1, p, wp, d1, hS, h⟩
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

/-- **`Plan::new`'s dispatch from `tlsC` with the pool not set up**: to a stop, the dispatch's end on
the inline path with `POOL` still not initialized (`AtDoneU`), or its end with the pool the setup
made (`AtDoneK` from the head's data after the setup). -/
theorem eo_disp_uninit (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64}
    {X : DispPool} (hit : TlsIt X tb) {Sp Sd Si Sw : Nat} (hSp : Sp + 8 ≤ c.S)
    (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S)
    (hinit : PoolInitSpecDf c.rt Sp (X.tbs 0) X.off) (hwake : FutexWakeSpec Sw) {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {σc : RtState} {line : BitVec 64 × Nat} (hU : HeadInvU eoK (eoCtx c X) σc line st.data)
    (hE : PoolSetupHead eoK (eoCtx c X) σc line st.data)
    (hBf : ∀ q, Bf q → ¬ eoK.Stk (eoCtx c X) q ∧ ¬ SharedU (eoCtx c X) line q ∧
      (st.data.dmem.get? q).isSome ∧ ¬ σc.own q)
    (hdrain : EoDrainInit k c X σc line ((hs.length + 1023) / 1024) Sd Bf Val PreD st.data)
    (htr : CallOrStop AtStop (Kraken.label! eoK.tramp)
      (fun m ↦ reg m .rdi = eoK.e (eoCtx c X) ∧ reg m .rsi = 0#64 ∧
        reg m .rdx = BitVec.ofNat 64 ((hs.length + 1023) / 1024) ∧ 0 < (hs.length + 1023) / 1024 ∧
        StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ WordAt m.dmem X.cell 8 X.w0 ∧
        X.w0 < X.T ∧ PreI σc (lineU line) m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc 1 X.tbs X.off (lineU line) Val))
    (hpreI : ∀ st', AtTrampU eoK k (eoCtx c X) ((hs.length + 1023) / 1024) st.data st' →
      PreI σc (lineU line) st'.data)
    (hempty : (hs.length + 1023) / 1024 = 0 →
      Val σc (lineU line) σc (lineU line) st.data st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ σ' lines', AtDoneU eoK k (eoCtx c X) σc line Bf Val st.data σ' lines' st') ∨
      ∃ σ1 p wp d1, SetupHead eoK (eoCtx c X) σc line st.data σ1 p wp d1 ∧
        ∃ σ' lines', AtDoneK eoK k (initCtx (eoCtx c X) p wp σ1.tls) σ1 (initLines line) Bf Val d1
          σ' lines' st') st := by
  obtain ⟨r1, r2, r3, r4, r5, r6, -, r8⟩ := eo_headRegs he2 hit hA rfl rfl fun _ _ => rfl
  have hstk : ∀ q, InRange (eoCtx c X).base eoK.fsz q → ¬ SharedU (eoCtx c X) line q :=
    fun q hq => hU.stackX q (hU.fr.frame_stk hq)
  have hH : AtHeadU eoK k (eoCtx c X) ((hs.length + 1023) / 1024) st :=
    { pc := hA.pc
      rsp := r1
      it := r2
      cnt := r3
      nLt := r4
      df := r5
      nt := r8
      regs := r6
      fr := hU.fr
      frMapped := fun i hi => hU.stkMapped _ (hU.fr.frame_stack hi)
      frIt := fun q hq e => hstk q hq (e ▸ sharedU_it)
      frTopo := fun q hq h => hstk q hq (.inr (.inl (.inl h)))
      topo := hU.pub.topo
      inTask := hU.pub.inTask
      topoNw := hU.pub.topoNw
      itStatics := hU.pub.itStatics }
  exact Eventually.bind (head_stepU eoH hp hH) fun _ h1 =>
    eo_disp_ends hp he2 hit hSp hSd hSi hSw hinit hwake hA rfl rfl (fun _ _ => rfl) hU hE hBf hdrain htr
      hpreI hempty h1

end

#guard_axioms eo_disp_ends
#guard_axioms eo_disp_uninit

end ProverX64V3Clmul.Execute.ExecOnce
