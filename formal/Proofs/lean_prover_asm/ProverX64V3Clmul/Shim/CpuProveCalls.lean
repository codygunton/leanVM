module

public import ProverX64V3Clmul.Shim.CpuProveMid
public meta import ProverX64V3Clmul.Shim.CpuProve
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Shim.CpuProve
import ProverAsm.Heavy

/-!
# `cpu::prove`, cut at its call of `execute_with` and at that call's return (x86-64)

`cpu_prove_mid` goes from `cpu::prove`'s entry over the call of `execute_with`. Here it is in two parts, with the call's state between them:

- `with_called`: at a rate in `1..=4` the run from the entry comes to that call (`AtWith`);
- `AtWith.pre`: `execute_with`'s precondition there, with `FromEntry` and `ExecuteCall`;
- `AtWith.rest_back`: from a return with its postcondition the run comes to `prove_execution`'s call, and from *each* return of this call to `cpu::prove`'s return;
- `AtWith.rest`: from a return with its postcondition the run goes on to where the premise on `prove_execution`'s call ends;
- `AtWith.rest_back_known`: the same with a fact on the runtime's bytes at that call;
- **`AtWith.rest_err`**: from a return with an error, which is directive 23, to `cpu::prove`'s return. It has what `execute_with` left (`hR`), as `rest_back` has.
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

/-- **The state at `cpu::prove`'s call of `execute_with`**, in the call of `cpu::prove` at `m0`: what the walk from the entry gives. -/
def AtWith [Host] (k : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  Match (entry.envAt k (g0 m0) m0) wEntry.S1 st.data ∧ Stop.Ok (entry.envAt k (g0 m0) m0) k st (.call executeWithLabel afterExec.i)

end

public section

variable {Trace Block : Type}

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {K : DataMem → Prop}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
  {st1 st2 : MachineState}

theorem AtWith.pc (h : AtWith k m0 st1) : st1.pc = Kraken.label! executeWithLabel := h.2.1

/-- **From `cpu::prove`'s entry to its call of `execute_with`**, for a rate in `1..=4`. -/
theorem with_called (hp : Placed code k) (hS : frameSize ≤ S) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0) : Eventually (step1 Host.exe) (AtWith k m0) ⟨m0, Host.addrOf k⟩ := by
  have hrate : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 9)
      (.lit 18446744073709551615)) (.lit 4)).eval (entry.envAt k (g0 m0) m0) = b →
      b = decide (1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) := fun h ↦ by
    have h9 : (entry.envAt k (g0 m0) m0).vars 9 = reg m0 .r9 := g0_reg .r9
    rw [← h]
    simp only [rate_spec, h9]
  refine At2.walk hp ((entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)) (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have hc1 : (SBool.not _).eval (entry.envAt k (g0 m0) m0) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hc1
    exact absurd hρ (of_decide_eq_false (hrate hc1).symm)
  · intro st1 ⟨hm, _, hpc⟩
    exact .done _ ⟨hm, hpc⟩

/-- **What holds at that call**: `execute_with`'s precondition, and a return with its postcondition is at `afterExec` with the call's result. -/
private theorem with_facts {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} (hEx : ∀ m d ebl kbl, Ex bl m d ebl kbl → ∀ e, (runOf C x program).1 = .ok e → K d.dmem)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) (h : AtWith k m0 st1) :
    (ExecuteWithPre PR rt Sc σ0 x program bl st1.data ∧ FromEntry σ0 m0 σ0 st1.data ∧ ExecuteCall S m0 st1.data) ∧
    ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 →
      ExecuteWithPostB (Ex bl st1.data st2.data) C XR rt Sc σ0 x program st1.data st2.data →
      ∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH afterExec
        (fun g d ↦ RunP K (fun ebl kbl ↦ ∃ m, ExecuteCall S m0 m ∧ Ex bl m d ebl kbl) XR C rt σ0 m0 x program 384 g d) g' st2 (rtRel σ0.own) := by
  obtain ⟨hm, hpc⟩ := h
  have hS1 : frameSize ≤ S := by omega
  have hA := (entry_at (k := k) hpre hS1).toRel (rel := rtRel σ0.own)
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hfs : frameSize = 1024 := rfl
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id hpre.1
  have hb0 := base0 hreg
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1r : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel hk1
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
  have hkeep : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ keep_off hpre hS1 hreg hso1 (by decide) ha
  have hrt1 : RtAt rt σ0 m0 σ0 st1.data := (rtAt_entry hpre.1).walk hpre hS1
    (hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by decide) h) hk1
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 384 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 384) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 384 = _
    rw [hb0]
    rfl
  have hr9 : reg st1.data .r9 = base m0 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 0 8) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    rfl
  have hrsi : reg st1.data .rsi = reg m0 .rsi :=
    (hm.regs .rsi (.var Reg64.rsi.idx) (by heavy_decide)).trans (g0_reg .rsi)
  have hrdx : reg st1.data .rdx = reg m0 .rdx :=
    (hm.regs .rdx (.var Reg64.rdx.idx) (by heavy_decide)).trans (g0_reg .rdx)
  have hrcx : reg st1.data .rcx = reg m0 .rcx :=
    (hm.regs .rcx (.var Reg64.rcx.idx) (by heavy_decide)).trans (g0_reg .rcx)
  have hr8 : reg st1.data .r8 = reg m0 .r8 :=
    (hm.regs .r8 (.var Reg64.r8.idx) (by heavy_decide)).trans (g0_reg .r8)
  obtain ⟨-, -, hprog, hlive, hoffs, -, ⟨wbl, hwit, hwoff⟩, hlen, hpub, -, hobjs, -⟩ := id hpre
  have hoffO : ∀ q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ i < q.2,
      ¬scratchRet m0 S (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦ ((hobjs q hq).2.2 i hi).2
  -- The `Vec` is in the frame, so on the call's stack.
  have hfb : ∀ {o n : Nat}, o + n ≤ frameSize → ∀ q, InRange (base m0 + BitVec.ofNat 64 o) n q →
      InRange (base m0) frameSize q := fun {o n} ho q h ↦ by
    have hbt := base_toNat (m0 := m0) (by omega)
    obtain ⟨⟨_, hS2, -⟩, -⟩ := id hpre.1
    have ht : (base m0 + BitVec.ofNat 64 o).toNat = (base m0).toNat + o := toNat_add_ofNat _ _ (by omega)
    have hn : 0 < n := by unfold InRange at h; omega
    rw [inRange_iff (by rw [ht]; omega), ht] at h
    rw [inRange_iff (by omega)]
    omega
  have hvs : ∀ q, InRange (reg st1.data .r9) 24 q → scratchRet m0 S q := fun q h ↦ by
    rw [hr9] at h
    have hbt := base_toNat (m0 := m0) (by omega)
    obtain ⟨⟨_, hS2, -⟩, -⟩ := id hpre.1
    have h := hfb (by decide) q h
    rw [inRange_iff (by omega)] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := q) (n := frameSize) h.1 h.2
    exact scratchRet_frame hpre.1 hS1 (by omega)
  have hPre : ExecuteWithPre PR rt Sc σ0 x program bl st1.data := by
    refine ⟨rtpre_callee hpre.1 hS hrsp hk1r hrt1, hm.df.trans hA.p, ?_, hlive,
      fun b hb i hi h ↦ hoffs b hb i hi (scratchRet_callee hpre.1 hS hrsp h), ?_,
      ⟨wbl, fun d' hd' ↦ ?_, fun b hb ↦ ⟨(hwoff b hb).1, fun i hi ↦ ⟨fun h ↦ (hwoff b hb).2 i hi
        (scratchRet_callee hpre.1 hS hrsp h), fun h ↦ (hwoff b hb).2 i hi (hvs _ h)⟩⟩⟩,
      by rw [hrcx]; exact hlen, fun j hj ↦ ?_, ?_, ?_, fun q hq ↦ ?_, ?_,
      by rw [hrsp]; exact align_frame hpre.align rfl⟩
    · rw [hrsi]
      exact ProgramRepr.programAt_copy hprog
        (fun i hi ↦ hkeep _ (hoffO _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i hi)) fun b hb i hi ↦
            hkeep _ (hoffs b hb i hi)
    · rw [hrdx]
      exact hwit _ fun b hb i hi ↦ hkeep _ ((hwoff b hb).2 i hi)
    · rw [hrdx]
      exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hkeep _ ((hwoff b hb).2 i hi))
    · rw [hr8, ← hpub j hj]
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add, hkeep _ (hoffO _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            _ (by omega))]
    · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 0) (v := .lit 0) (by decide)
        (by heavy_decide)
      rw [hr9]
      unfold fieldOf
      rw [addr_add, hv]
      rfl
    · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 2) (v := .lit 0) (by decide)
        (by heavy_decide)
      rw [hr9]
      unfold fieldOf
      rw [addr_add, hv]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [hrdi]
        exact frame_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (o := 384) (n := 296) (by decide)
          (by decide) (by decide)
      · rw [hrsi]
        exact caller_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rw [hr8]
        exact caller_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · rw [hr9]
        exact frame_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (o := 8) (n := 24) (by decide)
          (by decide) (by decide)
    · have hbt := base_toNat (m0 := m0) (by omega)
      have h8 : (base m0 + BitVec.ofNat 64 8).toNat = (base m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      have h384 : (base m0 + BitVec.ofNat 64 384).toNat = (base m0).toNat + 384 := toNat_add_ofNat _ _ (by omega)
      have hfar : ∀ q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], 0 < q.2 →
          Apart q.1 q.2 (base m0 + BitVec.ofNat 64 8) 24 := fun q hq h0 ↦ by
        have h := apart_frame hpre.1 hS1 h0 (hoffO q hq)
        unfold Apart at h ⊢
        rw [h8]
        omega
      refine ⟨fun o ho ↦ ?_, fun o ho l hl i hi hin ↦ ?_, fun b hb i hi h ↦ hoffs b hb i hi (hvs _ h), ?_,
        by rw [hrsi]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.1.2⟩
      · simp only [hr9, hrdi, hrsi, hr8, List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with rfl | rfl | rfl
        · unfold Apart
          rw [h8, h384]
          omega
        · exact hfar _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Nat.succ_pos _)
        · exact hfar _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Nat.succ_pos _)
      · refine (w0_facts hpre hS1 (.inl ?_)).2.1 l hl i hi rfl
        simp only [hr9, hrdi, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hfb (o := 384) (n := 296) (by decide) _ hin
        · exact hfb (o := 8) (n := 24) (by decide) _ hin
      · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 1) (v := .lit 8) (by decide)
          (by heavy_decide)
        have e : fieldOf st1.data.dmem (reg st1.data .r9) 1 = 8 := by
          rw [hr9]
          unfold fieldOf
          rw [addr_add, hv]
          rfl
        rw [e]
        decide
  refine ⟨⟨hPre, ⟨hk1r.off, fun _ h ↦ .inl h⟩, hrsp, hrdi, hr9, hrsi, hr8, hkeep, hk1⟩, fun st2 hpc2 hsp2 hq ↦
    ⟨_, At2.call_result (Qc := fun m m' ↦ ExecuteWithPostB (Ex bl m m') C XR rt Sc σ0 x program m m') (H' := NoH) hA hm (i := afterExec.i) rfl
    (σ := []) (res := []) (resM := [(0, 8, 20), (0, 16, 21), (0, 24, 22)]) (p := 4)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 8, 32), (0, 384, 680)]) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
    (B := afterExec) (P' := fun g d ↦ RunP K (fun ebl kbl ↦ ∃ m, ExecuteCall S m0 m ∧ Ex bl m d ebl kbl) XR C rt σ0 m0 x program 384 g d) (by heavy_decide)
    (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩
  clear hq hsp2 hpc2 st2
  intro st2 hq
  obtain ⟨σ', ⟨hpost, hown'⟩, hdf2, -, hkl, ebl, kbl, hB, hvec, hO, hrun⟩ := hq
  have hk2 : KeptRel (rtRel σ0.own) m0.dmem st2.data.dmem :=
    hk1r.trans_rt hpost.keep (fun _ h ↦ h) fun _ h ↦ .inl h
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
      hpost.keep.map_rt (f := fun R a ↦ (σ0.own a ∨ scratch st1.data Sc a ∨
        (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun _ h ↦ ⟨.inl h, .inl h⟩,
      hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : afterExec.rs.length ≤ 4),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)])
      (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
  · -- the callee's footprint
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases h with h | h
      · rw [hrdi] at h
        exact .inl (inLim_frame hpre hS1 hreg (o := 384) (n := 296)
          (by decide) h (by decide) (by decide))
      · rw [hr9] at h
        exact .inl (inLim_frame hpre hS1 hreg (o := 8) (n := 24) (by decide) h (by decide)
          (by decide))
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (scratch_out hpre.1 hS hrsp h)
    · exact .inr (ProverAsm.Runtime.X64.FinishGrow.unm_of_kept hk1 h)
  · have he := (regions_ent hpre hS1 hreg hr).2 i hi
    rcases h with h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (scratch_out hpre.1 hS hrsp h)
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `RunP` at the slot
    rw [hr9] at hvec
    rw [hrdi] at hrun
    obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
    have hf : ∀ j < 3, (word st2.data.dmem (base m0 + BitVec.ofNat 64 (8 + 8 * j))).toNat =
        fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) j := fun j hj ↦ by
      rw [word_toNat fun i hi ↦ by
        rw [addr_add]; exact ent_kept hk2 (ent_frame hpre.1 hS1 (by omega))]
      unfold fieldOf
      rw [addr_add]
    have h20 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] (entry.envAt k (g0 m0) m0)
        st2.data 20).toNat = fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) 0 := by
      show (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8)).toNat = _
      rw [hb0]
      exact hf 0 (by decide)
    have h21 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] (entry.envAt k (g0 m0) m0)
        st2.data 21).toNat = fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) 1 := by
      show (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 16)).toNat = _
      rw [hb0]
      exact hf 1 (by decide)
    have h22 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] (entry.envAt k (g0 m0) m0)
        st2.data 22).toNat = fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) 2 := by
      show (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 24)).toNat = _
      rw [hb0]
      exact hf 2 (by decide)
    rw [← h21, ← h22, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hlanes
    rw [← h20, ← h21] at hkbl
    rw [← h20, ← h22] at hle
    rw [← h20] at hcap
    exact ⟨hdf2, hEx _ _ _ _ hB, hρ.1, hρ.2, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2,
      fun a ha ↦ (hown' a ha).imp_right (ProverAsm.Runtime.X64.FinishGrow.unm_of_kept hk1)⟩, hkl, ebl, kbl, ⟨st1.data, ⟨hrsp, hrdi, hr9, hrsi, hr8, hkeep, hk1⟩, hB⟩, owned_up hk1r hO,
      hle, hcap, hlanes, hkbl, hrun⟩

/-- No run in memory. -/
private def noRepr (Trace Block : Type) : ExecRepr Trace Block where
  execAt _ _ _ _ := False
  execAt_move h _ _ := h
  lanesAt _ _ _ _ := False
  lanesAt_frame h _ := h
  lanesAt_ptr h := h.elim

theorem AtWith.pre (C : Callees (EntryTypes Trace Block)) (h : AtWith k m0 st1) (hS : Sc + frameSize ≤ S) (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) :
    ExecuteWithPre PR rt Sc σ0 x program bl st1.data ∧ FromEntry σ0 m0 σ0 st1.data ∧ ExecuteCall S m0 st1.data :=
  (with_facts (C := C) (XR := noRepr _ _) (K := fun _ ↦ True) (Ex := fun _ _ _ _ _ ↦ True) (fun _ _ _ _ _ _ _ ↦ trivial) hS hpre hρ h).1

/-- **`AtWith.rest_back` with a fact `K` on the runtime's bytes** (`hK`), which holds at the return of `execute_with` (`hKE`), and so at `prove_execution`'s call. Nothing is asked of it after that call. -/
theorem AtWith.rest_back_known {ι : Type} (h : AtWith k m0 st1) (hp : Placed code k) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop}
    {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {K : DataMem → Prop} (hK : FromRuntime σ0 m0 K) (hKE : ∀ m d ebl kbl, Ex bl m d ebl kbl → K d.dmem)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem)
    (hmc : MemcpySpec rt' Sc) (hS' : Sc + frameSize ≤ S) (h1 : st2.pc = retOf st1.data) (h2 : rspOf st2.data = rspOf st1.data + 8#64)
    (h3 : ExecuteWithPostB (Ex bl st1.data st2.data) C XR rt Sc σ0 x program st1.data st2.data) :
    ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st2 ∧ (XR' i).execAt st2.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
      Eventually (step1 Host.exe) (fun q ↦ ∃ (σ : RtState) (m : MachineData), q = ⟨m, Kraken.label! proveExecutionLabel⟩ ∧
        (ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl (reg m0 .r9).toNat m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m ∧ K m.dmem) ∧
        (∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ProveExecutionFreedPost C rt' Sc σ x program e ks ebl kbl (reg m0 .r9).toNat m u.data →
          Eventually (step1 Host.exe) (Done C rt' S σ0 m0 x program) u)) st2 := by
  obtain ⟨g, h⟩ := (with_facts (K := fun _ ↦ True) (fun _ _ _ _ _ _ _ ↦ trivial) hS' hpre hρ h).2 st2 h1 h2 h3
  clear h1 h2 h3
  rename MachineState => st
  obtain ⟨p1, -, p2, p3, σ1, p4, p5, ebl, kbl, ⟨m, hc, hE⟩, p6, p7⟩ := h.p
  have hro : runOf C x program = (.ok e, ks) := hrun
  obtain ⟨q1, q2, q3, q4, q5⟩ := p7
  rw [hro] at q5
  obtain ⟨t1, t2⟩ := q5
  obtain ⟨i, t3⟩ := hX t2
  -- the state at 23
  have hreg : (afterExec.envAt k g st.data).regions = frameRs m0 := mk_regions h
  have hrsp : rspOf st.data = rspOf m0 - 1016#64 := by
    rw [show rspOf st.data = _ from h.m.regs .rsp (.ptr 0 8) rfl]
    show (afterExec.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [base0 hreg]
    show rspOf m0 - 1024#64 + 8#64 = _
    bv_omega
  have hr12 : reg st.data .r12 = reg m0 .rsi := (h.m.regs .r12 (.var Reg64.rsi.idx) rfl).trans (h.fixed.regs .rsi)
  refine ⟨i, ebl, kbl, ⟨h.pc, hrsp, p1, hr12, m, hc, hE⟩, t3, ?_⟩
  -- the steps after it, for these blocks
  have hB : At2 k m0 frameSize (Out σ0 S m0) NoH afterExec
      (RunP K (fun a b ↦ a = ebl ∧ b = kbl) (XR' i) C rt' σ0 m0 x program 384) g st (rtRel σ0.own) :=
    ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, p1, fun _ _ ↦ hKE _ _ _ _ hE, p2, p3, σ1,
      ⟨hR p4.1 hE, p4.2⟩, p5, ebl, kbl, ⟨rfl, rfl⟩, p6, q1, q2, hL i q3, q4, by rw [hro]; exact ⟨t1, t3⟩⟩
  refine Eventually.bind (afterExec_step hp hK hmc hS' hpre hB) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bind (afterCopy_step hp h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩
  · refine (okRunFreed_step_back (walks_exe hp) hK hS' hpre h2).mono fun q ⟨σ, e', ks', ebl', kbl', m', hq, hr, hb, hm, hback⟩ ↦ ?_
    obtain ⟨rfl, rfl⟩ := hb
    rw [hrun] at hr
    obtain ⟨he, rfl⟩ := Prod.ext_iff.1 hr
    cases he
    refine ⟨σ, m', hq, ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.known⟩, fun u u1 u2 u3 ↦ ?_⟩
    obtain ⟨g3, h3⟩ := hback u u1 u2 u3
    exact tail_step_in_at (walks_exe hp) hpre (show frameSize ≤ S by omega) (.inl rfl) h3
  · obtain ⟨-, e', he⟩ := h2.p
    have : (.ok e : Except (EntryTypes Trace Block).ExecError _) = .error e' := (congrArg Prod.fst hrun).symm.trans he
    cases this

/-- **From the return of `execute_with`** with the run `e` to `prove_execution`'s call, and from *each* return of this call with its postcondition to `cpu::prove`'s return. The premises are those of `cpu_prove_mid`.
That return is at the runtime `rt'`, so it has what `execute_with` left (`hR`). -/
theorem AtWith.rest_back {ι : Type} (h : AtWith k m0 st1) (hp : Placed code k) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop}
    {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem)
    (hmc : MemcpySpec rt' Sc) (hS' : Sc + frameSize ≤ S) (h1 : st2.pc = retOf st1.data) (h2 : rspOf st2.data = rspOf st1.data + 8#64)
    (h3 : ExecuteWithPostB (Ex bl st1.data st2.data) C XR rt Sc σ0 x program st1.data st2.data) :
    ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st2 ∧ (XR' i).execAt st2.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
      Eventually (step1 Host.exe) (fun q ↦ ∃ (σ : RtState) (m : MachineData), q = ⟨m, Kraken.label! proveExecutionLabel⟩ ∧
        (ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl (reg m0 .r9).toNat m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m) ∧
        (∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ProveExecutionFreedPost C rt' Sc σ x program e ks ebl kbl (reg m0 .r9).toNat m u.data →
          Eventually (step1 Host.exe) (Done C rt' S σ0 m0 x program) u)) st2 :=
  by
  obtain ⟨i, ebl, kbl, a, b, hc⟩ := h.rest_back_known hp hρ hpre hrun hX hL (K := fun _ ↦ True) (fun _ _ _ h ↦ h) (fun _ _ _ _ _ ↦ trivial) hR hmc hS' h1 h2 h3
  exact ⟨i, ebl, kbl, a, b, hc.mono fun _ ⟨σ, m, hq, ⟨g1, g2, g3, _⟩, g4⟩ ↦ ⟨σ, m, hq, ⟨g1, g2, g3⟩, g4⟩⟩

/-- **From the return of `execute_with`** with the run `e` to `Stp'`, where the premise on `prove_execution`'s call ends (`hpe`). The premises are those of `cpu_prove_mid`. -/
theorem AtWith.rest {ι : Type} (h : AtWith k m0 st1) (hp : Placed code k) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop}
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem)
    (hpe : ∀ i σ ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl (reg m0 .r9).toNat m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt' Sc) (hS' : Sc + frameSize ≤ S) (h1 : st2.pc = retOf st1.data) (h2 : rspOf st2.data = rspOf st1.data + 8#64)
    (h3 : ExecuteWithPostB (Ex bl st1.data st2.data) C XR rt Sc σ0 x program st1.data st2.data) :
    ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st2 ∧ (XR' i).execAt st2.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
      Eventually (step1 Host.exe) (Stp' i ebl kbl) st2 := by
  obtain ⟨i, ebl, kbl, a, b, hc⟩ := h.rest_back hp hρ hpre hrun hX hL hR hmc hS' h1 h2 h3
  refine ⟨i, ebl, kbl, a, b, hc.bind fun q ⟨σ, m, hq, hm, _⟩ ↦ ?_⟩
  subst hq
  exact hpe i σ ebl kbl m hm

/-- **From a return of `execute_with` with an error to `cpu::prove`'s return.** `st2`: directive 23. The return is at the runtime `rt'`, so it has what `execute_with` left (`hR`). -/
theorem AtWith.rest_err (h : AtWith k m0 st1) (hp : Placed code k) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0) {e : (EntryTypes Trace Block).ExecError} (hrun : (runOf C x program).1 = .error e)
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem)
    (hmc : MemcpySpec rt' Sc) (hfree : FreeSpec rt' Sc) (hS' : Sc + frameSize ≤ S) (h1 : st2.pc = retOf st1.data) (h2 : rspOf st2.data = rspOf st1.data + 8#64)
    (h3 : ExecuteWithPostB (Ex bl st1.data st2.data) C XR rt Sc σ0 x program st1.data st2.data) :
    st2.pc = Host.addrOf (k + 23) ∧ Eventually (step1 Host.exe) (Done C rt' S σ0 m0 x program) st2 := by
  obtain ⟨g, h⟩ := (with_facts (K := fun _ ↦ True) (Ex := Ex) (fun _ _ _ _ _ _ _ ↦ trivial) hS' hpre hρ h).2 st2 h1 h2 h3
  obtain ⟨p1, -, p2, p3, σ1, p4, p5, ebl, kbl, ⟨m, hc, hE⟩, p6, q1, q2, q3, q4, q5⟩ := h.p
  have hB : At2 k m0 frameSize (Out σ0 S m0) NoH afterExec (RunP (fun _ ↦ True) (fun _ _ ↦ True) XR C rt' σ0 m0 x program 384) g st2 (rtRel σ0.own) :=
    ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, p1, fun _ _ ↦ trivial, p2, p3, σ1, ⟨hR p4.1 hE, p4.2⟩, p5, ebl, kbl, trivial, p6, q1, q2, q3, q4, q5⟩
  refine ⟨h.pc, Eventually.bind (afterExec_step hp (fun _ _ _ h ↦ h) hmc hS' hpre hB) fun st ⟨g1, h1⟩ ↦ Eventually.bind (afterCopy_step hp h1) fun st h2 ↦ ?_⟩
  rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩
  · obtain ⟨-, e', he⟩ := h2.p
    cases hrun.symm.trans he
  · exact Eventually.bind (errRun_step_at hp hfree hS' hpre h2) fun st h ↦ h.elim (.done _) fun ⟨g, h⟩ ↦ tail_step_in_at (walks_exe hp) hpre (by omega) (.inr rfl) h

end

end

end ProverX64V3Clmul.Shim.CpuProve

#guard_axioms ProverX64V3Clmul.Shim.CpuProve.with_called
#guard_axioms ProverX64V3Clmul.Shim.CpuProve.AtWith.pre
#guard_axioms ProverX64V3Clmul.Shim.CpuProve.AtWith.rest
#guard_axioms ProverX64V3Clmul.Shim.CpuProve.AtWith.rest_err
#guard_axioms ProverX64V3Clmul.Shim.CpuProve.AtWith.rest_back_known
