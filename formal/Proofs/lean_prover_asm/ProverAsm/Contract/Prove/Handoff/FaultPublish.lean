module

public import ProverAsm.Contract.Prove.FaultRun
public import ProverAsm.Contract.Prove.Handoff.LatePublish
import all ProverX64V3Clmul.Shim.CpuProve
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Heavy

/-!
# `cpu::prove`'s return with a fault, or with a rate that it does not take, in a call of Prove (x86-64)

- `cpu_prove_fault`: from the contract of `execute_with` whose run fails with `e`, `cpu::prove` returns the error, with the shared memory in its state (`CpuSharedRet`). It never calls `prove_execution`;
- **`publish_fault`**: from `cpu::prove`'s entry in a call of Prove each run comes to its return with `e` (`CpuFaultReturn`), or to a stop of `execute_once`'s contract;
- `cpu_prove_rate`, **`publish_rate`**: a rate outside `1..=4` gives `InvalidRate`, before any call.
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverX64V3Clmul.Prove.CpuProve (code)

public section

/-- **A call of `cpu::prove` with a rate outside `1..=4`** (`hρ`) returns `InvalidRate`: its first test is the rate's. The other way of that test, to `execute_with`, is not taken. -/
theorem cpu_prove_rate [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k) {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {rt : Runtime} {S : Nat} {x : Input} {σ0 : RtState}
    {m0 : MachineData} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : ¬ (1 ≤ ρ ∧ ρ ≤ 4)) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hS : 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuProvePostM C rt S σ0 x program ρ m0 st.data) ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  have h9 : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  subst h9
  have hS1 : frameSize ≤ S := hS
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hA := (CpuProve.entry_at (k := k) hpre hS1).toRel (rel := rtRel σ0.own)
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hrate : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 9)
      (.lit 18446744073709551615)) (.lit 4)).eval (entry.envAt k (g0 m0) m0) = b →
      b = decide (1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) := fun h ↦ by
    have h9 : (entry.envAt k (g0 m0) m0).vars 9 = reg m0 .r9 := g0_reg .r9
    rw [← h]
    simp only [rate_spec, h9]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨h1, h2, hdf', hpost, -⟩ := exit_rt hpre hS1 hA hreg hm hpc (lim := [(0, 0, frameSize), (1, 0, 16)]) (by heavy_decide) (by heavy_decide) hA.p (rtAt_entry hpre.1)
    have hw := wordOf_at hm (region1 hreg) (off := 0) (v := .lit 9223372036854775808) (by decide) (by heavy_decide)
    refine .done _ ⟨h1, h2, σ0, hpost, hdf', fun _ h _ ↦ h, [], ?_, List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    rw [proveBytes_rate hρ]
    exact ⟨hw, rfl⟩
  · have hc1 : (SBool.not _).eval (entry.envAt k (g0 m0) m0) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hc1
    exact absurd (of_decide_eq_true (hrate hc1).symm) hρ

end

end ProverX64V3Clmul.Shim.CpuProve

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverAsm.Model.Execute (ExecError)

public section

variable [Host] {Block : Type} {V : ExecVocab} {PR : ProgramRepr} {XR : ExecRepr RunTrace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc : Nat} {x : Input} {e : ExecError}

/-- **A return of `cpu::prove` that the runtime with the shared memory sees**, from one that the view sees (`cpu_prove_seg`), with the shared memory `H0` at the entry: the runtime at the return in view
(`CpuSharedRet`). `hcall`: the call in the view. The proof is `cpu_prove_shared_or`'s, whose statement leaves the view's end out. -/
theorem cpu_shared_of {C : Callees (EntryTypes RunTrace Block)} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) {Stp : MachineState → Prop} {st0 : MachineState}
    (hcall : CpuProvePreGot PR (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) S (view σ0 H0 (outKept σ0 m0 H0)) x program bl ρ m0 → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ', CpuProveEnd C (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) S (view σ0 H0 (outKept σ0 m0 H0)) σ' x program ρ m0
        st.data ∧ RunSeg Z (view σ0 H0 (outKept σ0 m0 H0)) m0 σ' st.data) ∨ Stp st) st0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V C rt S Z x program ρ σ0 H0 m0 st.data) ∨ Stp st) st0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩ := hpre
  obtain ⟨hbl, wbl, hw, hw'⟩ := hin
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨(V.Sh.off hsh.1 p hp.1).1, (V.Sh.off hsh.1 p hp.1).2.1, (V.Sh.off hsh.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view h1 hsh.1 hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  have hpre' : CpuProvePreGot PR (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) S (view σ0 H0 (outKept σ0 m0 H0))
      x program bl ρ m0 :=
    ⟨hv, h2, h3, fun b hb ↦ mem_view.mpr ⟨h4 b hb, hbl b hb⟩, h5, h6,
      ⟨wbl, hw, fun b hb ↦ ⟨mem_view.mpr ⟨(hw' b hb).1, (hw' b hb).2.1⟩, fun i hi ↦ ((hw' b hb).2.2 i hi).1⟩⟩, h8, h9,
          h10,
      callerObjs_view h11 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).2, h12⟩
  refine (hcall hpre').mono fun _ ht ↦
    ht.imp_left fun ⟨a, b, σ', ⟨hr, e1, e2, e3⟩, hs⟩ ↦ ?_
  obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
  have e : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨
      HeldMem σ0 H0 p :=
    fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
  rw [e, e] at hc
  exact ⟨a, b, r', H', hc, e1, fun b hb hm ↦ mem_view.mp
    (e2 b (mem_view.mpr ⟨hb, hm⟩) (h1.2.2.1.2.2 b hb).2.2.2.2.1), hs', hs.unview hx', hr, e1, e2, e3⟩

/-- **A call of `cpu::prove` whose run fails with `e`**, with the shared memory `H0` at its entry: `cpu_prove_shared_or` with the runtime at the return in view (`CpuSharedRet`). -/
theorem cpu_prove_fault {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    {Stp : MachineState → Prop} (hex : ExecuteWithShared Stp V PR (faultCallees (Block := Block) e) XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      CpuSharedRet V (faultCallees (Block := Block) e) rt S Z x program ρ σ0 H0 m0 st.data) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_shared_of hpre hsh hin fun hpre' ↦ cpu_prove_seg hp hpre' hu hZ hO (fun d d' he ⟨T, ht⟩ ↦ ⟨T, ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht
    fun i hi ↦ he _ (.inl (.inl (.inr (.inl (.inl (V.topology hsh.1 _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))))))⟩)
    ((hex.seg fun _ hc ↦ call_not_src hpre.1 hS hc hl).spec hu hpre'.1.2.2.2.2.1) (fun _ _ _ _ _ hr ↦ nomatch congrArg Prod.fst hr) hmc (hfree.shared V.Sh _ _) hS

/-- **A call of `cpu::prove` with a rate that it does not take** (`hρ`), with the shared memory `H0` at its entry: it returns `InvalidRate`, and calls nothing. -/
theorem cpu_prove_rate_shared {C : Callees (EntryTypes RunTrace Block)} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : ¬ (1 ≤ ρ ∧ ρ ≤ 4)) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) (hS : 1024 ≤ S) {Stp : MachineState → Prop} :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V C rt S Z x program ρ σ0 H0 m0 st.data) ∨ Stp st) ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_shared_of hpre hsh hin fun ⟨h1, h2, h3, h4, h5, h6, ⟨wbl, h7, h7'⟩, h8, h9, h10, h11, h12⟩ ↦
    (CpuProve.cpu_prove_rate (C := C) hp hρ ⟨rtPre_seg h1 hu hZ, h2, h3, fun b hb ↦ mem_seg.mpr (h4 b hb), h5, h6, ⟨wbl, h7, fun b hb ↦ ⟨mem_seg.mpr (h7' b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10,
      callerObjs_seg h11 hu hO, h12⟩ hS).mono fun _ ⟨a, b, σ', hp, e1, e2, bl', e3, e4⟩ ↦ .inl (by
        obtain ⟨r, rfl, hp, hs⟩ := rtPostW_unseg h1 hu hZ hp
        exact ⟨a, b, r, ⟨hp, e1, fun b hb h0 ↦ mem_seg.mp (e2 b (mem_seg.mpr hb) h0), bl', e3, owned_unseg hu e4 hs⟩, hs⟩)

end

end ProverAsm.Contract.Prove.EntryImage

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (ExecError)

@[expose] public section

/-- **`cpu::prove` returned with the fault `e`** at `st`, from its entry `m` with the runtime at `σ` and the shared memory `H0`. `V`: the names of the shared memory. -/
def CpuFaultReturn [Host] (Block : Type) (V : ExecVocab) (rt : Runtime) (S : Nat) (σ : RtState) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ExecError) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CpuSharedRet V (faultCallees (Block := Block) e) rt S (callMine S m) x program x.rho σ H0 m st.data

end

public section

/-- `cpu::prove`'s result for a run that fails, for a rate that it takes. -/
theorem fault_bytes {Block : Type} (e : ExecError) (prog : LeanIsaProgram) (input : PublicInput) (program : ProverAsm.Model.Shim.Program) (hints : (EntryTypes RunTrace Block).Hints) {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) : ProverAsm.Model.End.proveBytes (faultCallees (Block := Block) e) prog input program hints ρ = .error (.execution e) :=
  ProverX64V3Clmul.Shim.CpuProve.proveBytes_err hρ rfl

variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off Sp k k' : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}

/-- **`publish_fault` with a fact `Q` of the shared bytes** that `execute_once` leaves: `V'` is the shared memory with it. -/
theorem publish_fault_fact {V' : ExecVocab} {Q : DataMem → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop} {e : ExecError}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hQ : (publishVocab tb off σ m m.dmem).Keeps Q) (hV : ∀ {σ' d H}, (publishVocab tb off σ m m.dmem).Sh.At σ' d H → Q d → V'.Sh.At σ' d H)
    (hone : ExecuteOnceFact Stp (publishVocab tb off σ m m.dmem) Q (shimRepr.only (· = program)) (faultRun e) (faultRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hfree : FreeSpec b.rt (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) (hS : 1024 ≤ b.S) :
    Eventually (step1 Host.exe) (fun st ↦ CpuFaultReturn Block V' b.rt b.S σ (Hm m.dmem) x program e m st ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  have hsh := A.shared
  have hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (shimRepr.only (· = program)) b.rt b.S σ x program bl x.rho m := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (shimRepr.only (· = program)) (Hm m.dmem) (fun _ ↦ False) b.S σ program bl m := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  exact cpu_prove_err_fact hQ hV (Z := callMine b.S m) (V := publishVocab tb off σ m m.dmem) (C := faultCallees (Block := Block) e) hp h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin hsh.hole
    (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) rfl (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_fact hpw (faultCallees_runs e x) hQ hone hSo) hmc hfree (by omega)

/-- **From `cpu::prove`'s entry `m` to its return with the fault.** -/
theorem publish_fault (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop} {e : ExecError}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (faultRun e) (faultRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hfree : FreeSpec b.rt (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) (hS : 1024 ≤ b.S) :
    Eventually (step1 Host.exe) (fun st ↦ CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m st ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  publish_fault_fact hp hpw A h (Q := fun _ ↦ True) .true (fun h _ ↦ h) hone.fact hmc hfree hSo hS

/-- **From `cpu::prove`'s entry `m` to its return with `InvalidRate`**, for a rate that it does not take. -/
theorem publish_rate {C : ProverAsm.Model.Orch.Callees (EntryTypes RunTrace Block)} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {σ : RtState} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hρ : ¬ (1 ≤ x.rho ∧ x.rho ≤ 4)) (hS : 1024 ≤ b.S) {Stp : MachineState → Prop} :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      CpuSharedRet (publishVocab tb off σ m m.dmem) C b.rt b.S (callMine b.S m) x program x.rho σ (Hm m.dmem) m st.data) ∨ Stp st) ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  cpu_prove_rate_shared (Z := callMine b.S m) (V := publishVocab tb off σ m m.dmem) hp hρ A.pre ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ A.shared.inputs A.shared.hole
    (fun _ ↦ .inl) (fun _ ↦ .inr) hS

end

#guard_axioms publish_fault
#guard_axioms publish_rate

end ProverAsm.Contract.Prove.Handoff
