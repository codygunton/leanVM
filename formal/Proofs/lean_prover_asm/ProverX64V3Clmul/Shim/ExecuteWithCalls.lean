module

public import ProverX64V3Clmul.Shim.ExecuteWith
public meta import ProverX64V3Clmul.Shim.ExecuteWith
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWithKit
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import all ProverX64V3Clmul.Shim.ExecuteWith
import all Init.Data.Nat.Power2.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# `execute_with`, cut at its first call of `execute_once` and at that call's return (x86-64)

`entry_step` goes from `execute_with`'s entry over the first call of `execute_once` to the state after its return. Here it is in two parts, with the call's state between them:

- `once_called`: the run from the entry comes to that call (`AtFirstOnce`);
- `AtFirstOnce.pre`: `execute_once`'s precondition there; `AtFirstOnce.back`: a return with its postcondition is the state from which `after1_step` starts;
- `after_first`: from that state to `execute_with`'s return, or to a stop of the second call.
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

/-- **The state at `execute_with`'s first call of `execute_once`**, with segments, in the call of `execute_with` at `m0`: what the walk from the entry gives. -/
def AtFirstOnce [Host] (k : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  Match (entry.envAt k (g0 m0) m0) wEntry.S0 st.data ∧ Stop.Ok (entry.envAt k (g0 m0) m0) k st (.call executeOnceLabel after1.i)

end

public section

section
variable {Trace Block : Type}
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}
 {st1 st2 : MachineState}

theorem AtFirstOnce.pc (h : AtFirstOnce k m0 st1) : st1.pc = Kraken.label! executeOnceLabel := h.2.1

theorem AtFirstOnce.ret (h : AtFirstOnce k m0 st1) : retOf st1.data = Host.addrOf (k + after1.i) := h.2.2

/-- **From `execute_with`'s entry to its first call of `execute_once`.** -/
theorem once_called (hp : Placed code k) (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    Eventually (step1 Host.exe) (AtFirstOnce k m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.walk hp (entry_at (k := k) H hS) (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  exact .done _ ⟨hm, hpc⟩

/-- No run in memory. -/
private def noRepr : ExecRepr Unit Unit where
  execAt _ _ _ _ := False
  execAt_move h _ _ := h
  lanesAt _ _ _ _ := False
  lanesAt_frame h _ := h
  lanesAt_ptr h := h.elim

/-- **What holds at that call**: `execute_once`'s precondition, and a return with its postcondition is at `after1` with the call's result. -/
private theorem first_once (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h : AtFirstOnce k m0 st1) :
    ExecuteOncePre V Z σz mz PR rt Sc σ0 H0 x program bl true st1.data ∧
    ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ0 H0 program true st1.data st2.data →
      ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g' st2 (rtRel (Rl V H0 σ0 m0)) := by
  obtain ⟨hm, hpc⟩ := h
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hA := entry_at (k := k) H hS1
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rtp
  have hbt := base_toNat (m0 := m0) (by omega)
  have hb0 := base0 hreg
  have hptr : ∀ {r : Reg64} {o : Nat}, wEntry.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hvar : ∀ (r : Reg64), wEntry.S0.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
    fun r h ↦ (hm.regs _ _ h).trans (g0_reg r)
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := hptr (by heavy_decide)
  have hr9 : reg st1.data .r9 = reg m0 .r9 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1r : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem st1.data.dmem := Kept.toRel hk1
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
  have hkeepS : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ hso1 a fun h ↦ ha (inLim_stack H hS1 hreg h)
  have hso1' : SameOutside m0.dmem st1.data.dmem (W0 m0) :=
    hso1.mono fun a h ↦ inLim_w0' H hS1 hreg (by decide) h
  -- the `Vec`, off the stack: as at the entry
  obtain ⟨hmv, hnwv, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hvk : ∀ j < 3, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf m0.dmem (reg m0 .r9) j :=
    fun j hj ↦ by
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hkeepS _ (hov _ (by omega)).2
  have hv0' : fieldOf st1.data.dmem (reg m0 .r9) 0 = 0 := (hvk 0 (by decide)).trans H.pre.2.2.2.2.2.2.2.2.2.1
  have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (true : Bool).toNat := by
    have hb := hm.mem 0 _ _ (region0 hreg) 8 (by decide)
    rw [show memByte (entry.envAt k (g0 m0) m0) wEntry.S0.mem 0 (base m0) 8 =
      some (Sym.byteOf ((Sym.lit 1).eval (entry.envAt k (g0 m0) m0)) 0) by
        unfold memByte; rw [show findWrite 0 8 wEntry.S0.mem = some (.lit 1, 0) by heavy_decide]]
      at hb
    rw [hrsp, show (true : Bool).toNat = (Sym.byteOf ((Sym.lit 1).eval
      (entry.envAt k (g0 m0) m0)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
    exact wordAt1 hb
  have N1 := H.now.walk H hS1 hm.df (Kept.toRel (Kept.refl _)) hk1 hso1'
  have hkb : ([] : List HeapBlock) = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
      (fieldOf st1.data.dmem (reg m0 .r9) 1) := by rw [hv0']; rfl
  have hPre : ExecuteOncePre V Z σz mz PR rt Sc σ0 H0 x program bl true st1.data :=
    once_pre H hS N1 hrsp hk1r (fun a ha ↦ hkeepS a ha.2.2.1) (hvar .rsi (by heavy_decide))
      (hvar .rdx (by heavy_decide)) (hvar .rcx (by heavy_decide)) (hvar .r8 (by heavy_decide)) hr9
      hrdi (by decide) (by decide) ((hvk 2 (by decide)).trans H.pre.2.2.2.2.2.2.2.2.2.2.1)
          (by rw [hv0']; decide) (by rw [hvk 1 (by decide)]; exact H.vec.ptr) hkb hflag
  refine ⟨hPre, fun st2 hpc2 hsp2 hq ↦ ⟨_, At2.call_result (Qc := ExecuteOncePost V R XR rt Sc σ0 H0 program true) (H' := NoH) hA hm (i := after1.i) rfl
    (σ := []) (res := []) (resM := resOf 2 0 20 3 ++ resOf 0 328 30 37) (p := 3)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 328, 624), (2, 0, 24)]) (cp := [])
    (Rc := fun a ↦ Out V H0 σ0 S m0 a ∨ Unm m0 a)
    (B := after1) (P' := OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328)
    (by heavy_decide) (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩
  clear hq hsp2 hpc2 st2
  intro st2 hq
  obtain ⟨hP, hsv, hso2⟩ := once_post H hS N1 hrsp hk1r hr9 hrdi (by decide) hkb hq
  refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
      not_ent h ((regions_ent H hS1 hreg hr).2 i hi), hsv.kept.map_rt fun _ h ↦ h, hsv.regs⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : after1.rs.length ≤ 3),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 2 0 20 3 ++ resOf 0 328 30 37))
      (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | h
    · exact .inl (inLim_frame H hS1 hreg (o := 328) (n := 296) (by decide) h (by decide) (by decide))
    · exact .inl (inLim_vec H hreg (by decide) h)
    · exact .inr (.inl h)
  · exact hP

theorem AtFirstOnce.pre (h : AtFirstOnce k m0 st1) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    ExecuteOncePre V Z σz mz PR rt Sc σ0 H0 x program bl true st1.data := by
  exact (first_once (Trace := Unit) (Block := Unit) (R := fun _ _ _ _ ↦ False) (XR := noRepr) hS H h).1

theorem AtFirstOnce.back (h : AtFirstOnce k m0 st1) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h1 : st2.pc = retOf st1.data)
    (h2 : rspOf st2.data = rspOf st1.data + 8#64) (h3 : ExecuteOncePost V R XR rt Sc σ0 H0 program true st1.data st2.data) :
    ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g' st2 (rtRel (Rl V H0 σ0 m0)) :=
  (first_once hS H h).2 st2 h1 h2 h3

/-- **From the first call's return to `execute_with`'s**, or to a stop of the second call. -/
theorem AtFirstOnce.rest {Stp : MachineState → Prop} (h : AtFirstOnce k m0 st1) (hp : Placed code k) (hone : ExecuteOnceSharedIn Stp V PR R XR rt Sc x Z σz mz)
    (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h1 : st2.pc = retOf st1.data)
    (h2 : rspOf st2.data = rspOf st1.data + 8#64) (h3 : ExecuteOncePost V R XR rt Sc σ0 H0 program true st1.data st2.data) :
    Eventually (step1 Host.exe) (fun st ↦ Done V C XR rt S σ0 H0 x program m0 st ∨ Stp st) st2 := by
  obtain ⟨g, hA⟩ := h.back hS H h1 h2 h3
  refine (after1_step (C := C) hp hone hrun hS H hA).bind fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  · exact (after2_step hp hrun (by omega) H h).mono fun _ h ↦ .inl h

end

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.once_called
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.pre
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.rest
