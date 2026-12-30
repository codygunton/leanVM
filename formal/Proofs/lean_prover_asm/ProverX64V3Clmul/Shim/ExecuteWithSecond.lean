module

public import ProverX64V3Clmul.Shim.ExecuteWithCalls
public meta import ProverX64V3Clmul.Shim.ExecuteWith
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWithKit
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import all ProverX64V3Clmul.Shim.ExecuteWith
import all Init.Data.Nat.Power2.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# `execute_with`, cut at its second call of `execute_once` and at that call's return (x86-64)

A first call with the result `None` truncates the `Vec` and calls `execute_once` again, without segments. `after1_step` goes over this call. Here it is in two parts, with the call's state between them:

- `AtSecondOnce`: the state at that call, with `execute_once`'s precondition, and the state from which `after2_step` starts for each return with the postcondition;
- `AtFirstOnce.slot`: where the first call's result is;
- `second_called`: from the first call's return to `execute_with`'s return, or to that call;
- `AtSecondOnce.rest`: from the second call's return to `execute_with`'s return.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (stack_ok word_toNat wordOf_at wordOf_known copyOk leaf_copy fieldOf_move
  fieldOf_zero resultAt_exec)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-- **The state at `execute_with`'s second call of `execute_once`**, in the call of `execute_with` at `m0`: the first call's result was `None`, with the blocks `ks`. The precondition is that of a run with no
segments, for the runtime `σ1` and the heap `H1` that the first call left. Each return with the postcondition is at `after2` with the second call's result. -/
def AtSecondOnce [Host] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (PR : ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime)
    (S Sc : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m0 : MachineData) (k : Nat) (st1 : MachineState) : Prop :=
  ∃ σ1 H1 ks, R program true (.ok none) ks ∧ st1.pc = Kraken.label! executeOnceLabel ∧ retOf st1.data = Host.addrOf (k + after2.i) ∧
    ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
    ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data →
      ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after2 (OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32) g' st2 (rtRel (Rl V H0 σ0 m0))

end

public section

section
variable {Trace Block : Type}
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- The first call's result is in the frame's slot: its address is that call's `rdi`. -/
theorem AtFirstOnce.slot {st1 : MachineState} (h : AtFirstOnce k m0 st1) : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := by
  show st1.data.regs.get64 _ = _
  rw [h.1.regs _ (.ptr 0 328) (by heavy_decide)]
  show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
  rw [base0 (entry_regions m0)]
  rfl

/-- **From the first call's return**: an error or an execution returns from `execute_with`; `None`, whose first word is `2 ^ 64 - 1`, comes to the second call. -/
theorem second_called (hp : Placed code k) (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g st (rtRel (Rl V H0 σ0 m0))) :
    Eventually (step1 Host.exe) (fun st' ↦ (fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 ≠ 2 ^ 64 - 1 ∧ Done V C XR rt S σ0 H0 x program m0 st') ∨
      fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 ∧ AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k st') st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hreg : after1.regions g = frameRs m0 := mk_regions hA
  have hreg' : (after1.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rtp
  have hbt := base_toNat (m0 := m0) (by omega)
  have h30 := ghost30 hA hreg (off := 328) (by heavy_decide)
  have hv30 : (after1.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter1 ⟨rfl, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `ja` on `0 > len`: never
    rintro st1 ⟨-, hc, -⟩
    have h0 : ((SBool.cmp .ult .W64 (.lit 0) (.var 22)).not.and
        (SBool.cmp .eq .W64 (.lit 0) (.var 22)).not).eval (after1.envAt k g st.data) = true := hc.1
    rw [ja0_spec] at h0
    cases h0
  · -- `None`: the rerun
    rintro st1 ⟨hm, hc, hpc⟩
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = true := hc.2.1
    rw [eqLit_spec (by decide), hv30, h30] at hc2
    have hn1 : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 :=
      of_decide_eq_true hc2
    obtain ⟨σ1, H1, o, ks, ebl, kbl, N, hR, hvec, hslot, -⟩ := hA.p
    -- the first run is `None`
    have ho : o = .ok none := by
      match o, hslot with
      | .ok none, _ => rfl
      | .ok (some r), hs => exact absurd hn1 hs.1
      | .error e, hs => exact absurd (hs.1.symm.trans hn1) (by decide)
    subst ho
    have hptr : ∀ {r : Reg64} {o : Nat}, wAfter1.S1.reg r = some (.ptr 0 o) →
        reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
      show st1.data.regs.get64 _ = _
      rw [hm.regs _ _ h]
      show (after1.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
      rw [hb0]
      rfl
    have hvar : ∀ (r : Reg64), wAfter1.S1.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
      fun r h ↦ (hm.regs _ _ h).trans (hA.fixed.regs r)
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 32 := hptr (by heavy_decide)
    have hr9 : reg st1.data .r9 = reg m0 .r9 := by
      show st1.data.regs.get64 .r9 = _
      rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
      show (after1.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region2 hreg')]
      exact BitVec.add_zero _
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hw1 : writesWithin wAfter1.S1 [(0, 0, frameSize), (2, 16, 24)] = true := by heavy_decide
    have hso1 := hm.sameOutside_within hA.wf hw1
    have hso1' : SameOutside st.data.dmem st1.data.dmem (W0 m0) :=
      hso1.mono fun a h ↦ inLim_w0' H hS1 hreg' (by decide) h
    obtain rfl : ebl = [] := hslot.2
    have N1 := N.walk H hS1 hm.df hA.kept hk1 hso1'
    have hfix : ∀ a, Fix V H0 σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha ↦
      (hm.sameOutside_within hA.wf hw1 a fun h ↦
        (inLim_frame_vec H hS1 hreg' (by decide) h).elim ha.2.2.1 ha.2.2.2.1).trans
            (stable H hS1 hA hreg (by decide) ha)
    -- the `Vec`: its capacity and buffer as the first run left them, its length `0`
    have hvk : ∀ i < 16, st1.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
      leaf_keep_vec H hS1 hreg' hm hA.wf hw1 (lo := 16) (by decide) hi (by omega)
    have hvf : ∀ j < 2, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf st.data.dmem (reg m0 .r9) j :=
      fun j hj ↦ fieldOf_move (N := 16) hvk (by omega)
    have hv2 : fieldOf st1.data.dmem (reg m0 .r9) 2 = 0 := by
      have := field_at hm (region2 hreg') (off := 16) (v := .lit 0) (by decide) (by heavy_decide)
      unfold fieldOf at this ⊢
      rw [BitVec.add_zero] at this
      rw [show 8 * 2 = 16 from rfl, this]
      rfl
    obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
    have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (false : Bool).toNat := by
      have hb := hm.mem 0 _ _ (region0 hreg') 8 (by decide)
      rw [show memByte (after1.envAt k g st.data) wAfter1.S1.mem 0 (base m0) 8 =
        some (Sym.byteOf ((Sym.lit 0).eval (after1.envAt k g st.data)) 0) by
          unfold memByte; rw [show findWrite 0 8 wAfter1.S1.mem = some (.lit 0, 0) by heavy_decide]]
        at hb
      rw [hrsp, show (false : Bool).toNat = (Sym.byteOf ((Sym.lit 0).eval
        (after1.envAt k g st.data)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
      exact wordAt1 hb
    have hkb : [] ++ kbl = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1) := by
      rw [hvf 0 (by decide), hvf 1 (by decide), ← hkbl]
      rfl
    have hPre : ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data :=
      once_pre H hS N1 hrsp hk01 hfix (hvar .rsi (by heavy_decide)) (hvar .rdx (by heavy_decide))
        (hvar .rcx (by heavy_decide)) (hvar .r8 (by heavy_decide)) hr9 hrdi (by decide) (by decide) hv2
        (by rw [hvf 0 (by decide)]; exact hcap) (by rw [hvf 1 (by decide)]; exact XR.lanesAt_ptr hlanes) hkb hflag
    refine .done _ (.inr ⟨hn1, σ1, H1, ks, hR, hpc.1, hpc.2, hPre, fun st2 hpc2 hsp2 hq ↦ ⟨_, At2.call_result (Qc := ExecuteOncePost V R XR rt Sc σ1 H1 program false) (H' := NoH) hA hm (i := after2.i) rfl
      (σ := []) (res := []) (resM := resOf 0 32 30 37) (p := 3)
      (lim := [(0, 0, frameSize), (2, 16, 24)]) (clim := [(0, 32, 328), (2, 0, 24)]) (cp := [])
      (Rc := fun a ↦ Out V H0 σ0 S m0 a ∨ Unm m0 a)
      (B := after2) (P' := OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32)
      (by heavy_decide) (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩)
    clear hq hsp2 hpc2 st2
    intro st2 hq
    obtain ⟨hP, hsv, hso2⟩ := once_post H hS N1 hrsp hk01 hr9 hrdi (by decide) hkb hq
    refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
        not_ent h ((regions_ent H hS1 hreg' hr).2 i hi), hsv.kept.map_rt fun _ h ↦ h, hsv.regs⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : after2.rs.length ≤ 3),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 0 32 30 37))
        (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h | h
      · exact .inl (inLim_frame H hS1 hreg' (o := 32) (n := 296) (by decide) h (by decide) (by decide))
      · exact .inl (inLim_vec H hreg' (by decide) h)
      · exact .inr (.inl h)
    · obtain ⟨σ2, H2, on, ks2, ebl2, kbl2, h1, h2, h3⟩ := hP
      exact ⟨σ2, H2, on, ks2, ebl2, kbl2, h1, ⟨h2, ks, hR⟩, h3⟩
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ (.inl ⟨fun h ↦ absurd (h.symm.trans (h30.symm.trans (of_decide_eq_true hc1))) (by decide), exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inr ⟨by heavy_decide, by heavy_decide, of_decide_eq_true hc1⟩)⟩)
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = false := hc.2.1
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ (.inl ⟨fun h ↦ of_decide_eq_false hc2 (h30.trans h), exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inl ⟨by heavy_decide, of_decide_eq_false hc2, of_decide_eq_false hc1⟩)⟩)

theorem AtSecondOnce.pc {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k st1) : st1.pc = Kraken.label! executeOnceLabel := by
  obtain ⟨_, _, _, -, h, -⟩ := h
  exact h

/-- **From the second call's return to `execute_with`'s.** The second call has no segments, so its result is never `None`. -/
theorem AtSecondOnce.rest {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k st1) (hp : Placed code k) (hrun : OnceRuns C R x program)
    (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    ∃ σ1 H1 ks, R program true (.ok none) ks ∧ ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data →
        Eventually (step1 Host.exe) (Done V C XR rt S σ0 H0 x program m0) st2 := by
  obtain ⟨σ1, H1, ks, h1, -, -, h2, h3⟩ := h
  exact ⟨σ1, H1, ks, h1, h2, fun st2 a b c ↦ (h3 st2 a b c).elim fun _ hA ↦ after2_step hp hrun hS H hA⟩

end

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.second_called
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtSecondOnce.rest
