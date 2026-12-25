module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps5
public import ProverX64V3Clmul.Execute.ExecOnce.Disp

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch from `tlsC`, the kit's head and theorem

At `tlsC` (244, `PTls`) the machine is at the dispatch kit's head of the site `Disp.eoK`. The kit's
context (`eoCtx c X`): the call's runtime, the pool's parameters `X`, the kit's frame from
`c.fr.base - 8` (`2912` bytes up to and with the return address), the callees' `c.S` bytes below
`c.fr.base`.

- `eo_headK`: the kit's head (`AtHeadK`) from `tlsC`, `n = ⌈h / 1024⌉` tasks (ghost 49 in RBX), given
  the kit's context facts there (`HeadInv`) and `TlsIt`; `eo_headRegs`, `eo_headK_of`: the same at
  data with `tlsC`'s registers and frame word but other memory (the head after the pool's setup,
  `DispInit`);
- `eoVt_at`: the vtable's `call` slot at `tlsC`, from the image (`EoVt`);
- `eo_disp`: from `tlsC`, the kit's `disp_specK` at `Disp.eoD`, `Disp.eoI`: a stop or the dispatch's
  end (`AtDoneK`, 381).

The hypotheses this file names, each open:

- `TlsIt X tb`: `IN_TASK`'s address is `tb` plus `IN_TASK@DTPOFF`. Producer: `ExecuteOncePre`'s
  `ProveState` (`PoolReady`'s `PoolPre` takes `sc.tbs 0 + IN_TASK@DTPOFF` as `IN_TASK`, and
  `sc.tbs 0 = tb`).
- `EoVt c`: the job's vtable's `call` slot holds `Plan::new`'s closure, a read-only area of the entry.
  Producer: the image (`proveVtables`-style vtable fact, `ExecOnceStatics`).
- `EoPoolSite`: the kit's `HeadInv` at `tlsC` for some runtime state and scratches' lines. Producer:
  the caller's per-thread invariant (`ExecuteOncePre`'s `ProveState`/`EnvApart`, kept along P0 and P1),
  as `SegRun`'s dispatch's `PoolSite`; its vtable clause from `eoVt_at`.
- The drain set (`eo_disp`'s `hdrain`, `hpreD`, `htr`, `hpreI`, `hempty`, `hBf`, `hwake`): `drain`'s
  contract on `Plan::new`'s job in `DispPost`'s shape (from `DrainSpecRaceFree` and the job's
  race-free obligations, as `SegRun.Launch.drain_in`; the `SegRun` launch's owner), the trampoline's
  (`PlanClaimSpec`, lifted to `DispPost`'s shape; the `PlanJob` owner), the futex wake's
  (`FutexWakeSpec`, the runtime), the output's bytes off the call's stack and the shared bytes.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoI)

@[expose] public section

/-- **The kit's context of `execute_once`'s dispatch**: the call's runtime, the pool `X`, the kit's
frame from `c.fr.base - 8`, the callees' `c.S` bytes below `c.fr.base`. -/
def eoCtx (c : Call) (X : DispPool) : DispCtx :=
  ⟨c.rt, X, c.fr.base - 8#64, c.fr.base - BitVec.ofNat 64 c.S, c.S⟩

/-- **`IN_TASK`'s address** is the thread's block `tb` of its module plus `IN_TASK@DTPOFF`. -/
def TlsIt [Kraken.Labels] (X : DispPool) (tb : BitVec 64) : Prop :=
  X.it = tb + addrOf inTaskDtpoffLabel

/-- **The job's vtable at the entry**: its `call` slot holds `Plan::new`'s closure, the slot's
bytes a read-only area of the entry. -/
def EoVt [Kraken.Labels] (c : Call) : Prop :=
  VtableSlotAt c.m0.dmem (addrOf eoK.vt) vtableCall (Kraken.label! eoK.tramp) ∧
    c.fr.Area (addrOf eoK.vt + BitVec.ofNat 64 vtableCall) 8

/-- **The pool's facts at the dispatch's head**: at `tlsC`, the kit's `HeadInv` for some runtime
state and scratches' lines. -/
def EoPoolSite [Host] (k : Nat) (c : Call) (X : DispPool) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (tb : BitVec 64) : Prop :=
  ∀ g st, AtC k c tlsC (PTls c nc hs ctrl N tb) g st →
    ∃ σc lines, HeadInv eoK (eoCtx c X) σc lines st.data

end

public section

/-- A byte's test `x & x = 0` at width 8: its low byte zero. -/
theorem eq8_and_self (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) =
      decide (x.toNat % 256 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self, low_ext, low_zero]
  by_cases h : x.toNat % 256 = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    exact h
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [toNat_low] at this
    exact h this

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-- **The vtable's `call` slot at `tlsC`**, as at the entry. -/
theorem eoVt_at (he : Entry c) (hv : EoVt c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC P g st) :
    VtableSlotAt st.data.dmem (addrOf eoK.vt) vtableCall (Kraken.label! eoK.tramp) :=
  ⟨hv.1.1.of_agree fun _ hi => area_same he (more := []) rfl rfl hA hv.2 hi, hv.1.2⟩

/-- **The kit's head's registers at `tlsC`**, `⌈h / 1024⌉` tasks, for data `d` with `tlsC`'s
registers and direction flag and its frame word at the kit's `56` (`tlsC`'s own data, or the
setup's memory after the pool's setup, `DispInit`): RSP, `IN_TASK`'s address, the count, R13, the
inline path's test, fewer than two tasks (`AtHeadK`'s fields but `HeadInv`). -/
theorem eo_headRegs (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64} {X : DispPool}
    (hit : TlsIt X tb) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) {d : MachineData}
    (hrg : d.regs = st.data.regs) (hdf : d.df = st.data.df)
    (hw : ∀ i < 8, d.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) =
      st.data.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i))) :
    rspOf d = (eoCtx c X).base + 16#64 ∧
      eoK.itS.eval (eoK.headEnv (eoCtx c X) d) = X.it ∧
      eoK.nS.eval (eoK.headEnv (eoCtx c X) d) = BitVec.ofNat 64 ((hs.length + 1023) / 1024) ∧
      (hs.length + 1023) / 1024 < 2 ^ 64 ∧ d.df = false ∧
      (∀ r ∈ eoK.headRegs, reg d r.1 = r.2.eval (eoCtx c X) d) ∧
      (∀ env : Env, (∀ r ∈ eoK.zR, env.regs r.1 = r.2.eval (eoK.headEnv (eoCtx c X) d)) →
        eoK.cI.eval env = decide ((hs.length + 1023) / 1024 = 0)) ∧
      ∀ b, eoK.nt = some b →
        b.eval (eoK.headEnv (eoCtx c X) d) = decide ((hs.length + 1023) / 1024 < 2) := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hl := he2.hLt
  have hreg : ∀ r v, tlsC.S.reg r = some v →
      d.regs.get64 r = v.eval (tlsC.envAt k g st.data) := fun r v h => by
    rw [hrg]
    exact hA.m.regs r v h
  have hb0 : (tlsC.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (B := tlsC) (more := []) rfl hA)
  have hk56 : c.fr.base - 8#64 + BitVec.ofNat 64 56 = c.fr.base + BitVec.ofNat 64 48 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  -- the frame word at `48` (the kit's `56`): `n`, ghost 31
  have hw48 : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 48) 8 (g 31).toNat :=
    wordAt_of_digits (by have := (g 31).isLt; simpa using this) fun i hi => by
      have h := hA.m.known ⟨0, 48, 8, nS⟩ (List.mem_append_right idxWords List.mem_cons_self) i hi
      change st.data.dmem.get? ((tlsC.envAt k g st.data).base 0 + BitVec.ofNat 64 (48 + i)) =
        some (Sym.byteOf (g 31) i) at h
      rw [hb0, ← addr_add] at h
      rw [h, ProverX64V3Clmul.Hints.byteOf_eq']
  have hw48d : WordAt d.dmem (c.fr.base + BitVec.ofNat 64 48) 8 (g 31).toNat :=
    hw48.of_agree fun i hi => by
      rw [← hk56, add_add_ofNat]
      exact hw i hi
  refine ⟨?_, ?_, ?_, by omega, hdf.trans hP.df, ?_, fun env' hz => ?_, fun b h => ?_⟩
  · -- RSP: region `0`'s `8`, the kit's `16`
    show d.regs.get64 .rsp = c.fr.base - 8#64 + 16#64
    rw [hreg .rsp (.ptr 0 8) rfl]
    show (tlsC.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · -- `IN_TASK`'s address: RAX (ghost 51, `tb`) plus `IN_TASK@DTPOFF`
    show BinOp.apply .add .W64 (d.regs.get64 .rax) (Kraken.label! inTaskDtpoffLabel).toBitVec = X.it
    rw [ProverX64V3Clmul.Trace.add_apply, hreg .rax (.var 51) rfl]
    show g 51 + _ = _
    rw [hP.g51, hit]
    rfl
  · -- the task count: RBX, ghost 49
    show d.regs.get64 .rbx = _
    rw [hreg .rbx (.var 49) rfl]
    exact hP.g49
  · -- R13: the frame word at the kit's `56`, `n`
    intro r hr
    simp only [eoK, List.mem_singleton] at hr
    subst hr
    show d.regs.get64 .r13 =
      BitVec.ofNat 64 (wordOf d.dmem (c.fr.base - 8#64 + BitVec.ofNat 64 56) 8)
    rw [hreg .r13 nS rfl, hk56, hw48d.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · -- the inline path's test: R14's low byte set exactly with no chunk
    have h14 : env'.regs .r14 = g 50 := by
      rw [hz (.r14, .reg .r14) (List.mem_singleton_self _)]
      show d.regs.get64 .r14 = _
      exact hreg .r14 (.var 50) rfl
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env'.regs .r14) (env'.regs .r14))
      (BitVec.ofNat 64 0)) = _
    rw [h14, eq8_and_self]
    rcases hP.chunks with ⟨h0, -, h1⟩ | ⟨h0, h1⟩
    · rw [h1, h0]; rfl
    · rw [h1, decide_eq_false h0]; rfl
  · -- fewer than two tasks: `t < 1025` on R15, ghost 45
    simp only [eoK, Option.some.injEq] at h
    subst h
    show CmpOp.apply .ult .W64 (d.regs.get64 .r15) (BitVec.ofNat 64 1025) = _
    rw [hreg .r15 (.var 45) rfl]
    show CmpOp.apply .ult .W64 (g 45) (BitVec.ofNat 64 1025) = _
    rw [hP.g45, ProverX64V3Clmul.Trace.ult_apply (a := hs.length) (b := 1025) (by omega) (by decide)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- **The kit's head from `tlsC`'s registers**, `⌈h / 1024⌉` tasks, at data `d` as `eo_headRegs`
takes it, given the kit's context facts there. -/
theorem eo_headK_of (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64} {X : DispPool}
    (hit : TlsIt X tb) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) {d : MachineData}
    (hrg : d.regs = st.data.regs) (hdf : d.df = st.data.df)
    (hw : ∀ i < 8, d.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) =
      st.data.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)))
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} (hI : HeadInv eoK (eoCtx c X) σc lines d) :
    AtHeadK eoK k (eoCtx c X) σc lines ((hs.length + 1023) / 1024) ⟨d, st.pc⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := eo_headRegs he2 hit hA hrg hdf hw
  exact ⟨hA.pc, h1, h2, h3, h4, hI, h5, h6, .inl (by decide), .inr h7, h8⟩

/-- **The kit's head at `tlsC`**, `⌈h / 1024⌉` tasks, given the kit's context facts there. -/
theorem eo_headK (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64} {X : DispPool} (hit : TlsIt X tb)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} (hI : HeadInv eoK (eoCtx c X) σc lines st.data) :
    AtHeadK eoK k (eoCtx c X) σc lines ((hs.length + 1023) / 1024) st :=
  eo_headK_of he2 hit hA rfl rfl (fun _ _ => rfl) hI

/-- **`Plan::new`'s dispatch from `tlsC`**: the kit's `disp_specK` at `Disp.eoD` and `Disp.eoI`,
under the drain set, to a stop or the dispatch's end (`AtDoneK`, 381). -/
theorem eo_disp (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64} {X : DispPool}
    (hit : TlsIt X tb) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw) {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} (hI : HeadInv eoK (eoCtx c X) σc lines st.data)
    (hBf : ∀ q, Bf q → ¬ eoK.Stk (eoCtx c X) q ∧ ¬ (eoCtx c X).X.Shared lines st.data.dmem q)
    (hdrain : CallOrStop AtStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd X.T (eoK.job (eoCtx c X) ((hs.length + 1023) / 1024)) X.cell 0 X.w0 m ∧
        PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc X.T X.tbs X.off lines Val m m'))
    (hpreD : ∀ st', AtDrain eoK k (eoCtx c X) ((hs.length + 1023) / 1024) Sd st.data st' →
      PreD σc lines st'.data)
    (htr : CallOrStop AtStop (Kraken.label! eoK.tramp)
      (fun m ↦ reg m .rdi = eoK.e (eoCtx c X) ∧ reg m .rsi = 0#64 ∧
        reg m .rdx = BitVec.ofNat 64 ((hs.length + 1023) / 1024) ∧ 0 < (hs.length + 1023) / 1024 ∧
        StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ WordAt m.dmem X.cell 8 X.w0 ∧
        X.w0 < X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc X.T X.tbs X.off lines Val))
    (hpreI : ∀ st', AtTramp eoK k (eoCtx c X) ((hs.length + 1023) / 1024) st.data st' →
      PreI σc lines st'.data)
    (hempty : (hs.length + 1023) / 1024 = 0 → Val σc lines σc lines st.data st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ' lines', AtDoneK eoK k (eoCtx c X) σc lines Bf Val st.data σ' lines' st') st :=
  disp_specK eoD eoI k (eoCtx c X) ((hs.length + 1023) / 1024) Sd Si Sw Bf Val PreD PreI hp hSd hSi
    hSw hwake lines σc st hBf hdrain hpreD htr hpreI hempty (eo_headK he2 hit hA hI)

end

end ProverX64V3Clmul.Execute.ExecOnce
