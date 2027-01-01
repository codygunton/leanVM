module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.CpuProve
import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverAsm.Contract.Prove.ExecutionFreed
public meta import ProverX64V3Clmul.Shim.CpuProve
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `cpu::prove` from a contract of `prove_execution` that the code can meet

`ProveExecutionSpec`, a premise of `cpu_prove_spec` (`Shim/CpuProve.lean`), does not hold of the code: see
`Contract/Prove/ExecutionFreed.lean`. **`cpu_prove_freed_spec`** proves the same `CpuProveSpec` from
`ProveExecutionFreedSpec`. `okRunFreed_step` is the only step that changes: the call of `prove_execution`. It follows from **`okRunFreed_step_back`**: the run comes to that call, and from each of its returns the walk goes on. The run's and
the lanes' blocks were handed out since `cpu::prove`'s entry (`Owned`), so `cpu::prove`'s own contract stays as it is
when `prove_execution` frees them or returns one of them.

**`cpu_prove_freed_from`** is one call, where the callees' contracts may also ask `FromEntry`: what the walk knows of
the runtime since the entry. The run may also end in any set `Stp` of states where `prove_execution`'s contract may end.
With `prove_execution`'s entry in `Stp` this is the run up to that call (`cpu_prove_to_execution`,
`Contract/Prove/ToExecution.lean`).
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of word_of_bytes word_at rtpost_mono)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-- **What the walk knows at the call of `prove_execution`** at `m`, in the run of `cpu::prove` from `m0`: `K` of the
memory, and where the arguments are: the result, the program and the public input are the caller's own objects; the run
and the lanes' `Vec` are in the frame, which is above the callee's stack. No block of the program `bl` is one of the
blocks `new` handed out since. -/
structure AtCall (K : DataMem → Prop) (m0 : MachineData) (bl new : List HeapBlock) (m : MachineData) : Prop where
  known : K m.dmem
  fresh : ∀ b ∈ bl, b ∉ new
  rsp : rspOf m = base m0
  res : reg m .rdi = reg m0 .rdi
  prog : reg m .rsi = reg m0 .rsi
  pub : reg m .r8 = reg m0 .r8
  exec : reg m .rdx = base m0 + BitVec.ofNat 64 88
  lanes : reg m .rcx = base m0 + BitVec.ofNat 64 384

/-- `prove_execution`'s contract for its call in the run of `cpu::prove` from `m0` on `program` (its blocks `bl`) at the
rate `ρ`: at the entry also `FromEntry` and `AtCall`. The run may also end in `Stp`. -/
def ProveExecutionFrom [Host] (K : DataMem → Prop) (Stp : MachineState → Prop) (σ0 : RtState) (m0 : MachineData)
    (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) : Prop :=
  ∀ σ e ks ebl kbl,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    ∀ m, ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧ AtCall K m0 bl
      (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        ProveExecutionFreedPost C rt S σ x program e ks ebl kbl ρ m st.data) ∨ Stp st)
        ⟨m, Kraken.label! proveExecutionLabel⟩

/-- **The call of `prove_execution`** at `m` in the run of `cpu::prove` from `m0`, with the runtime at `σ0` and `S` bytes of stack: its stack, its arguments, and the
entry's data memory that is off the call's stack and not the runtime's, which is as it was. The runtime is at `σ` there: a block that was live at the entry is live, and none of the
blocks `new` that were handed out since. -/
structure ExecutionCall (σ0 : RtState) (S : Nat) (m0 : MachineData) (σ : RtState) (new : List HeapBlock) (m : MachineData) : Prop where
  rsp : rspOf m = base m0
  rdi : reg m .rdi = reg m0 .rdi
  rdx : reg m .rdx = base m0 + BitVec.ofNat 64 88
  rcx : reg m .rcx = base m0 + BitVec.ofNat 64 384
  rsi : reg m .rsi = reg m0 .rsi
  r8 : reg m .r8 = reg m0 .r8
  r9 : reg m .r9 = reg m0 .r9
  same : ∀ a, (m0.dmem.get? a).isSome → ¬ σ0.own a → ¬ scratchRet m0 S a → m.dmem.get? a = m0.dmem.get? a
  live : ∀ b ∈ σ0.live, b ∈ σ.live
  fresh : ∀ b ∈ σ0.live, b ∉ new

/-- `ProveExecutionFrom` for the blocks with `B`, with the call's facts, and with one more fact `G` of a return. With
`G := False` the run does not return. -/
def ProveExecutionFromAnd [Host] (K : DataMem → Prop) (B : List HeapBlock → List HeapBlock → Prop) (S0 : Nat) (G : Prop)
    (Stp : MachineState → Prop) (σ0 : RtState) (m0 : MachineData) (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) : Prop :=
  ∀ σ e ks ebl kbl,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    B ebl kbl → ∀ m, ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧
        ExecutionCall σ0 S0 m0 σ (ebl ++ kbl) m ∧ AtCall K m0 bl (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        ProveExecutionFreedPost C rt S σ x program e ks ebl kbl ρ m st.data ∧ G) ∨ Stp st)
        ⟨m, Kraken.label! proveExecutionLabel⟩

/-- `ProveExecutionFromAnd` for any step relation `tr`. -/
def ProveExecutionFromIn [Host] (tr : MachineState → (MachineState → Prop) → Prop) (K : DataMem → Prop) (B : List HeapBlock → List HeapBlock → Prop) (S0 : Nat) (G : Prop)
    (Stp : MachineState → Prop) (σ0 : RtState) (m0 : MachineData) (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) : Prop :=
  ∀ σ e ks ebl kbl,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    B ebl kbl → ∀ m, ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧
        ExecutionCall σ0 S0 m0 σ (ebl ++ kbl) m ∧ AtCall K m0 bl (ebl ++ kbl) m →
      Eventually tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        ProveExecutionFreedPost C rt S σ x program e ks ebl kbl ρ m st.data ∧ G) ∨ Stp st)
        ⟨m, Kraken.label! proveExecutionLabel⟩

sym_walk wOkRunFreed := run code (jumpTable code) cuts okRun.i okRun.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **The call of `prove_execution`, and what comes after its return.** From an `Execution` (directive 34) the run comes to this call, with the callee's precondition; and from *each* state `u` at its return, with
RSP restored and the callee's postcondition, the walk is at the cut 67 with `FinP`. `tr`: the step relation before the call. -/
theorem okRunFreed_step_back {tr : MachineState → (MachineState → Prop) → Prop} {rt0 : Runtime} {K : DataMem → Prop} {B : List HeapBlock → List HeapBlock → Prop}
    (hW : Walks tr code k (jumpTable code) cuts okRun) (hK : FromRuntime σ0 m0 K)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePreGot PR rt0 S σ0 x program bl (reg m0 .r9).toNat m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH okRun (OkP K B XR C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually tr (fun q ↦ ∃ (σ : RtState) (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (m : MachineData), q = ⟨m, Kraken.label! proveExecutionLabel⟩ ∧
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧ B ebl kbl ∧
      (ProveExecutionFreedPre PR XR rt Sc σ x program bl e ks ebl kbl (reg m0 .r9).toNat m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m ∧ AtCall K m0 bl (ebl ++ kbl) m) ∧
      ∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ProveExecutionFreedPost C rt Sc σ x program e ks ebl kbl (reg m0 .r9).toNat m u.data →
        ∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67) (FinP C rt σ0 m0 x program) g' u (rtRel σ0.own)) st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 1024 := rfl
  have hreg : (okRun.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  have hb0 := base0 hreg
  obtain ⟨⟨hS0, hS2, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨⟨hdf, hk, hr1, hr4, σ1, hrt, hkl, ebl, kbl, hB, hO, hle, hcap, hlanes, hkbl, hrun⟩, e, he⟩ := hA.p
  rw [he] at hrun
  obtain ⟨-, hexec⟩ := hrun
  obtain ⟨-, -, hprog, hlive, hoffs, -, -, -, hpub, -, hobjs, -⟩ := id hpre
  refine At2.walkW hW hA (cuts := cuts) (jt := jumpTable code) wOkRunFreed ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hptr : ∀ {r : Reg64} {o : Nat}, wOkRunFreed.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (okRun.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
    exact BitVec.add_zero _
  have hrdx : reg st1.data .rdx = base m0 + BitVec.ofNat 64 88 := hptr (by heavy_decide)
  have hrcx : reg st1.data .rcx = base m0 + BitVec.ofNat 64 384 := hptr (by heavy_decide)
  have hrdi : reg st1.data .rdi = reg m0 .rdi := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 1 0) (by heavy_decide)]
    show (okRun.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region1 hreg)]
    exact BitVec.add_zero _
  have hvar : ∀ {r : Reg64} {j : Nat}, wOkRunFreed.S0.reg r = some (.var j) →
      reg st1.data r = g j := fun h ↦ hm.regs _ _ h
  have hrsi : reg st1.data .rsi = reg m0 .rsi :=
    (hvar (j := Reg64.rsi.idx) (by heavy_decide)).trans (hA.fixed.regs .rsi)
  have hr8 : reg st1.data .r8 = reg m0 .r8 :=
    (hvar (j := Reg64.r8.idx) (by heavy_decide)).trans (hA.fixed.regs .r8)
  have hr9 : reg st1.data .r9 = reg m0 .r9 :=
    (hvar (j := Reg64.r9.idx) (by heavy_decide)).trans (hA.fixed.regs .r9)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw1 : writesWithin wOkRunFreed.S0 [(0, 0, frameSize)] = true := by heavy_decide
  have hso1 := hm.sameOutside_within hA.wf hw1
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data := hrt.walk hpre hS1
    (hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by decide) h) hk1
  have hfr1 : ∀ a, σ0.own a ∨ Unm m0 a → st1.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ leaf_keep_fr hpre hS1 hreg hm hA.wf hw1 (by decide) ha
  -- A caller's byte off the call stack is the entry's.
  have hkeep : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬scratchRet m0 S a →
      st1.data.dmem.get? a = m0.dmem.get? a := fun a h1 h2 h3 ↦
    (leaf_keep hpre hS1 hreg hm hA.wf hw1 (by decide) h3).trans
      (stable hpre hS1 hA hreg (by decide) h1 h2 h3)
  have hobjk : ∀ q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ i < q.2,
      st1.data.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ hkeep _ ((hobjs q hq).1 i hi) ((hobjs q hq).2.2 i hi).1
      ((hobjs q hq).2.2 i hi).2
  have hlive0 : ∀ b ∈ bl, ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hkeep _ ((hpre.1.2.2.1.2.2 b (hlive b hb)).1 i hi) (hpre.1.2.2.1.1 b (hlive b hb) i hi)
      (hoffs b hb i hi)
  -- The run, moved: `[80, 376)` of the frame holds `[672, 968)`.
  have hcopy : copyOk wOkRunFreed.S0 0 88 0 680 296 = true := by heavy_decide
  have hmove : ∀ i < 296,
      st1.data.dmem.get? (base m0 + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (base m0 + BitVec.ofNat 64 680 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add, addr_add]
    exact (leaf_copy hm (region0 hreg) (region0 hreg) (by omega) (by omega) hcopy hi).1
  have hebl : ∀ b ∈ ebl, ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hfr1 _ (owned_fr hO (List.mem_append_left _ hb) hi)
  have hexec1 : XR.execAt st1.data.dmem (base m0 + BitVec.ofNat 64 88) e ebl :=
    XR.execAt_move hexec hmove hebl
  -- The lanes' `Vec` at `376(%rsp)`.
  have hv : ∀ j < 3, fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) j = (g (20 + j)).toNat :=
    fun j hj ↦ by
      unfold fieldOf
      rw [addr_add]
      have : ∀ t < 8, findWrite 0 (384 + 8 * j + t) wOkRunFreed.S0.mem = some (.var (20 + j), t) := by
        interval_cases j <;> heavy_decide
      exact frame_word hreg hm (by omega) this
  have hlanes1 : XR.lanesAt st1.data.dmem (g 21) (g 22).toNat (runOf C x program).2 :=
    XR.lanesAt_frame hlanes fun i hi ↦ hfr1 _ (by
      have hc0 : (g 20).toNat ≠ 0 := fun h ↦ by
        rw [h] at hle
        have : (g 22).toNat = 0 := by omega
        rw [this] at hi
        omega
      have hk : (BitVec.ofNat 64 (g 21).toNat, 200 * (g 20).toNat) ∈ ebl ++ kbl := by
        rw [hkbl]
        simp [vecBlock, hc0]
      have := owned_fr hO hk (i := i) (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
      simpa using this)
  have hvec : XR.vecAt st1.data.dmem (base m0 + BitVec.ofNat 64 384) (runOf C x program).2 kbl := by
    unfold ExecRepr.vecAt
    have hv0 : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) 0 = (g 20).toNat :=
      hv 0 (by decide)
    have hv1 : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) 1 = (g 21).toNat :=
      hv 1 (by decide)
    have hv2 : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) 2 = (g 22).toNat :=
      hv 2 (by decide)
    rw [hv0, hv1, hv2]
    exact ⟨hle, hcap, by simpa using hlanes1, hkbl⟩
  have hfr1' : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a := hrt1.2.2.2
  have hnew : ∀ b ∈ ebl ++ kbl, ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨
      Unm m0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ owned_fr hO hb hi
  have hPre : ProveExecutionPre PR XR rt Sc σ1 x program bl e (runOf C x program).2 ebl kbl
      (reg m0 .r9).toNat st1.data := by
    refine ⟨rtpre_callee hpre.1 hS hrsp hk01 hrt1, by call_rule hm.df.trans hdf, ?_, ?_, ?_,
      fun b hb ↦ ?_, fun b hb i hi h ↦ ?_, fun j hj ↦ ?_, by rw [hr9], hr1, hr4, ?_⟩
    · rw [hrsi]
      exact ProgramRepr.programAt_copy hprog
          (fun i hi ↦ hobjk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i hi) hlive0
    · rw [hrdx]; exact hexec1
    · rw [hrcx]; exact hvec
    · rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact hkl _ (hlive b hb)
        · exact (hO.2 b (List.mem_append_left _ hb)).2.1
      · exact (hO.2 b (List.mem_append_right _ hb)).2.1
    · have h' := scratchRet_callee hpre.1 hS hrsp h
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact hoffs b hb i hi h'
        · exact stack_not_fr hpre.1 h' (hnew b (List.mem_append_left _ hb) i hi)
      · exact stack_not_fr hpre.1 h' (hnew b (List.mem_append_right _ hb) i hi)
    · rw [hr8, ← hpub j hj]
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hobjk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (8 * j + t) (by simp only; omega)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [hrdi]; exact caller_obj hpre hS hrsp hk01 hfr1' (List.mem_cons_self ..)
      · rw [hrsi]; exact caller_obj hpre hS hrsp hk01 hfr1' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rw [hrdx]
        exact frame_obj hpre hS hrsp hk01 hfr1' (o := 88) (n := 296) (by decide) (by decide)
          (by decide)
      · rw [hrcx]
        exact frame_obj hpre hS hrsp hk01 hfr1' (o := 384) (n := 24) (by decide) (by decide)
          (by decide)
      · rw [hr8]; exact caller_obj hpre hS hrsp hk01 hfr1'
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hnw1 := ((frame_facts hpre hS1).1 (reg m0 .rdi, 296) (by simp [frameRs])).1
  have hsub : ∀ {o n : Nat}, o + n ≤ 1024 → ∀ {a : BitVec 64}, InRange (base m0 + BitVec.ofNat 64 o) n a →
      InRange (base m0) frameSize a := fun {o n} ho {a} h ↦ by
    have ht : (base m0 + BitVec.ofNat 64 o).toNat = (base m0).toNat + o := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [ht]; omega), ht] at h
    rw [inRange_iff (by omega)]
    omega
  have hW : ∀ o ∈ [((reg st1.data .rdx, 296) : HeapBlock), (reg st1.data .rcx, 24), (reg st1.data .rdi, 296)],
      ∀ a, InRange o.1 o.2 a → W0 m0 a := fun o ho a h ↦ by
    simp only [hrdx, hrcx, hrdi, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact .inl (hsub (o := 88) (n := 296) (by decide) h)
    · exact .inl (hsub (o := 384) (n := 24) (by decide) h)
    · exact .inr h
  have hap : Apart (base m0) (frameSize + 8) (reg m0 .rdi) 296 :=
    (List.pairwise_cons.mp (frame_facts hpre hS1).2).1 (reg m0 .rdi, 296) (List.mem_cons_self ..)
  have hObj : ObjsApart (ebl ++ kbl) st1.data :=
    { pair := by
        have h1 : (base m0 + BitVec.ofNat 64 88).toNat = (base m0).toNat + 88 := toNat_add_ofNat _ _ (by omega)
        have h2 : (base m0 + BitVec.ofNat 64 384).toNat = (base m0).toNat + 384 := toNat_add_ofNat _ _ (by omega)
        unfold Apart at hap
        simp only [hrdx, hrcx, hrdi, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        unfold Apart
        rw [h1, h2]
        omega
      got := fun o ho l hl i hi hin ↦ (w0_facts hpre hS1 (hW o ho _ hin)).2.1 l hl i hi rfl
      blocks := fun b hb i hi o ho hin ↦ not_ent (hnew b hb i hi) (w0_facts hpre hS1 (hW o ho _ hin)).1
      nodup := hO.1 }
  -- The given blocks' bytes were the runtime's or not data memory at the entry.
  have hgv : ∀ a, (∃ b ∈ ebl ++ kbl, InRange b.1 b.2 a) → σ0.own a ∨ Unm m0 a := fun a ⟨b, hb, h⟩ ↦ by
    rw [inRange_iff (hrt1.2.1.2.2 b (hO.2 b hb).2.1).2.1] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact hnew b hb i hi
  -- The callee's footprint: the runtime's memory at `σ1`, its stack, the run's and the lanes'
  -- blocks, memory that was not data memory.
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨
    (∃ b ∈ ebl ++ kbl, InRange b.1 b.2 a) ∨ (st1.data.dmem.get? a).isNone
  have hRc : ∀ a, Rc a → Out σ0 S m0 a ∨ Unm m0 a := fun a h ↦ by
    rcases h with h | h | h | h
    · exact (hfr1' a h).imp_left .inl
    · exact .inl (scratch_out hpre.1 hS hrsp h)
    · exact (hgv a h).imp_left .inl
    · exact (hk01.isNoneRt h).imp_left .inl
  refine .done _ ⟨σ1, e, (runOf C x program).2, ebl, kbl, st1.data, congrArg (fun p ↦ (⟨st1.data, p⟩ : MachineState)) hpc.1, Prod.ext he rfl, hB,
    ⟨⟨hPre, hObj⟩, ⟨hk01.off, hfr1'⟩, ⟨hrsp, hrdi, hrdx, hrcx, hrsi, hr8, hr9, hkeep, hkl, fun b hb ↦ not_mem_owned hpre.1.2.2.1 hb hO⟩, hK _ _ hfr1 (hk e he),
      fun b hb ↦ not_mem_owned hpre.1.2.2.1 (hpre.2.2.2.1 b hb) hO, hrsp, hrdi, hrsi, hr8, hrdx, hrcx⟩,
    fun u u1 u2 u3 ↦ ⟨_, At2.call_result (H' := NoH) hA hm
    (Qc := fun m m' ↦ ProveExecutionFreedPost C rt Sc σ1 x program e (runOf C x program).2 ebl kbl (reg m0 .r9).toNat m m') rfl
    (B := tail 67) (P' := FinP C rt σ0 m0 x program) (σ := []) (res := []) (resM := []) (p := 4)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 88, 384), (0, 384, 408), (1, 0, 296)]) (cp := []) (Rc := Rc)
    (by heavy_decide) (u1.trans hpc.2) u2 u3 ?_⟩⟩
  intro st2 hq
  obtain ⟨σ', F, hpost, hF, hown', hdf2, -, hkl', rbl, hres, hnd, hrb, -⟩ := hq
  have hsrc : ∀ a, Source σ1 st1.data (· ∈ F) a → σ0.own a ∨ Unm m0 a := fun a h ↦ by
    rcases h with h | h | ⟨b, hb, h⟩
    · exact hfr1' a h
    · exact hk01.isNoneRt h
    · exact hgv a ⟨b, hF b hb, h⟩
  rw [hrdi, hrdx, hrcx] at hpost
  rw [hrdi] at hres
  have hInRes : ∀ a, InRange (reg m0 .rdi) 296 a →
      InLim (okRun.envAt k g st.data) [(0, 88, 384), (0, 384, 408), (1, 0, 296)] a := fun a h ↦
    inLim_res hreg (by decide) hnw1 h
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
      hpost.keepGive.map_rt (f := fun R a ↦ Rc a ∧ (R a ∨ Unm m0 a)) fun a h ↦
        h.elim (fun h ↦ ⟨.inl h, hfr1' a h⟩) fun ⟨b, hb, h⟩ ↦
          ⟨.inr (.inr (.inl ⟨b, hF b hb, h⟩)), hgv a ⟨b, hF b hb, h⟩⟩,
      hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : (tail 67).rs.length ≤ 4),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by heavy_decide)
      (h.elim id False.elim)), ?_⟩
  · -- the callee's writes
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases h with h | h | h | h
      · exact .inl (hInRes a h)
      · exact .inl (inLim_frame hpre hS1 hreg (o := 88) (n := 296) (by decide) h (by decide)
          (by decide))
      · exact .inl (inLim_frame hpre hS1 hreg (o := 384) (n := 24) (by decide) h (by decide)
          (by decide))
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · exact hRc a h
  · have he := (regions_ent hpre hS1 hreg hr).2 i hi
    rcases hRc _ h with h | h
    · exact he.2 h
    · have := he.1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `FinP`
    have hrt2 : RtAt rt σ0 m0 σ' st2.data := ⟨hpost.2.1, hpost.2.2.1,
      ⟨hpost.got, hpost.threads.1.trans hrt1.2.2.1.2.1, hpost.threads.2.trans hrt1.2.2.1.2.2⟩,
      fun a ha ↦ hsrc a (hown' a ha)⟩
    refine ⟨hdf2, σ', hrt2, fun b hb hpos ↦ ?_, rbl, ?_, hnd, fun b hb ↦
      ⟨(hrb b hb).1, (hrb b hb).2.1, fun i hi ↦ (hrb b hb).2.2.elim (fun h ↦ hnew b h.1 i hi) fun h ↦ hsrc _ (h i hi)⟩⟩
    · refine hkl' b (hkl b hb) hpos fun h ↦ not_mem_owned hpre.1.2.2.1 hb hO (hF b h)
    · rw [proveBytes_ok ⟨hr1, hr4⟩ he]
      exact hres

/-- **The call of `prove_execution`**: the run moved to `80(%rsp)`, the lanes' `Vec` to
`376(%rsp)`, then `prove_execution`'s contract to `tail 67`.
The blocks that it frees or hands on (`ProveExecutionFreedPost`) were handed out since `cpu::prove`'s entry, so they are
new for `cpu::prove`'s caller. -/
theorem okRunFreed_step_in {tr : MachineState → (MachineState → Prop) → Prop} {rt0 : Runtime} {K : DataMem → Prop} {B : List HeapBlock → List HeapBlock → Prop} {G : Prop}
    {Stp : MachineState → Prop} (hW : Walks tr code k (jumpTable code) cuts okRun) (hK : FromRuntime σ0 m0 K)
    (hpe : ProveExecutionFromIn tr K B S G Stp σ0 m0 PR C XR rt Sc x program bl (reg m0 .r9).toNat)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePreGot PR rt0 S σ0 x program bl (reg m0 .r9).toNat m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH okRun (OkP K B XR C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually tr (fun st' ↦ (∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67)
      (fun g d ↦ FinP C rt σ0 m0 x program g d ∧ G) g' st' (rtRel σ0.own)) ∨ Stp st') st := by
  refine Eventually.bindR (okRunFreed_step_back hW hK hS hpre hA) fun q ⟨σ, e, ks, ebl, kbl, m, hq, hr, hb, hm, back⟩ ↦ ?_
  subst hq
  refine Eventually.monoR (hpe σ e ks ebl kbl hr hb m hm) fun u hu ↦ hu.imp_left fun ⟨u1, u2, u3, hG⟩ ↦ ?_
  obtain ⟨g', h⟩ := back u u1 u2 u3
  exact ⟨g', { h with p := ⟨h.p, hG⟩ }⟩

/-- **The call of `prove_execution`** by the machine's steps. -/
theorem okRunFreed_step_and {rt0 : Runtime} {K : DataMem → Prop} {B : List HeapBlock → List HeapBlock → Prop} {G : Prop}
    {Stp : MachineState → Prop} (hp : Placed code k) (hK : FromRuntime σ0 m0 K)
    (hpe : ProveExecutionFromAnd K B S G Stp σ0 m0 PR C XR rt Sc x program bl (reg m0 .r9).toNat)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePreGot PR rt0 S σ0 x program bl (reg m0 .r9).toNat m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH okRun (OkP K B XR C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67)
      (fun g d ↦ FinP C rt σ0 m0 x program g d ∧ G) g' st' (rtRel σ0.own)) ∨ Stp st') st :=
  okRunFreed_step_in (walks_exe hp) hK hpe hS hpre hA

/-- **From an `Execution`** (directive 34) to the return of `prove_execution` (67). -/
theorem okRunFreed_step {K : DataMem → Prop} {B : List HeapBlock → List HeapBlock → Prop}
    {Stp : MachineState → Prop} (hp : Placed code k) (hK : FromRuntime σ0 m0 K)
    (hpe : ProveExecutionFrom K Stp σ0 m0 PR C XR rt Sc x program bl (reg m0 .r9).toNat)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH okRun (OkP K B XR C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67)
      (FinP C rt σ0 m0 x program) g' st' (rtRel σ0.own)) ∨ Stp st') st :=
  (okRunFreed_step_and (G := True) hp hK (fun σ e ks ebl kbl hr _ m h ↦
    (hpe σ e ks ebl kbl hr m ⟨h.1, h.2.1, h.2.2.2⟩).mono fun _ h ↦ h.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c, trivial⟩) hS hpre hA).mono
    fun _ h ↦ h.imp_left fun ⟨g, h⟩ ↦ ⟨g, h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, h.p.1⟩

end

/-- **A call of `cpu::prove`** from `m0`, from the callees' contracts for their calls in this run. -/
theorem cpu_prove_freed_from [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {K : DataMem → Prop} (hK : FromRuntime σ0 m0 K)
    {Stp : MachineState → Prop} (hex : ExecuteWithFrom K S Stp σ0 m0 PR C XR rt Sc x)
    (hpe : ProveExecutionFrom K Stp σ0 m0 PR C XR rt Sc x program bl ρ) (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      CpuProvePostM C rt S σ0 x program ρ m0 st.data) ∨ Stp st) ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  have hρ : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  subst hρ
  have hS' : Sc + frameSize ≤ S := hS
  have hS1 : frameSize ≤ S := by omega
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step (XR := XR) hp hex hS' hpre) fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  refine Eventually.bind (afterExec_step hp hK hmc hS' hpre h) fun st h ↦ ?_
  obtain ⟨g, h⟩ := h
  refine Eventually.bind (afterCopy_step hp h) fun st h ↦ ?_
  rcases h with ⟨g, h⟩ | ⟨g, h⟩
  · refine Eventually.bind (okRunFreed_step hp hK hpe hS' hpre h) fun st h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · exact Eventually.mono (tail_step hp hpre hS1 (.inl rfl) h) fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · refine Eventually.bind (errRun_step hp hfree hS' hpre h) fun st h ↦ ?_
    rcases h with h | ⟨g, h⟩
    · exact .done _ (.inl h)
    · exact Eventually.mono (tail_step hp hpre hS1 (.inr rfl) h) fun _ h ↦ .inl h

/-- **`cpu::prove` meets `CpuProveSpec`**, from `execute_with`'s contract, `prove_execution`'s with the blocks that it
frees, `memcpy`'s and `free`'s, the callees' stack `Sc` with `Sc + 1024 ≤ S`. -/
theorem cpu_prove_freed_spec [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} (hex : ExecuteWithSpec PR C XR rt Sc x)
    (hpe : ProveExecutionFreedSpec PR C XR rt Sc x) (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : Sc + 1024 ≤ S) : CpuProveSpec PR C rt S x := by
  intro σ0 program bl ρ _ m0 hpre
  exact cpu_prove_freed_from hp hpre (K := fun _ ↦ True) (fun _ _ _ h ↦ h)
    (fun σ p b m h ↦ (hex σ p b m h.1).mono fun _ h ↦
      h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun _ _ ↦ trivial⟩)
    (fun σ e ks ebl kbl hr m h ↦ hpe σ program bl e ks ebl kbl ρ hr m h.1) hmc hfree hS

#guard_axioms cpu_prove_freed_from
#guard_axioms cpu_prove_freed_spec

end

end ProverX64V3Clmul.Shim.CpuProve
