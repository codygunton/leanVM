module

public import ProverX64V3Clmul.Execute.ErrNew.Front
public import ProverX64V3Clmul.Execute.ErrNew.Calls
import ProverAsm.Heavy

/-!
# `ExecError::new` meets its contract (x86-64)

`execErrorNew_run`: `ExecErrorNewSpec`'s pre and post with `S' + 144` bytes of stack under any run `E` (`RunCfg.Ok`), given `format_inner`'s contract on
the site's template under `E`, with `S'`: the frame is `144` bytes. Its stops are `format_inner`'s and the allocation failure of its `malloc`. The run is the
cuts of `Cuts.lean` chained: the entry and the site lookup (`Front.lean`), then the calls and the end (`Calls.lean`).

- `execErrorNew_E`: `ExecErrorNewE`, a claim's.
- `execErrorNew_spec`: `ExecErrorNewSpec`, the program's own run.
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.ExecErrorNew (code)

public section

/-- **`ExecError::new` under the run `E`**, given `format_inner`'s contract with `S'` bytes of stack, with `S' + 144`. -/
theorem execErrorNew_run [Host] {k : Nat} (hp : Placed code k) {E : RunCfg} (hE : E.Ok) {Stp : MachineState → Prop}
    (hstp : ∀ st, ProverAsm.Statement.AtAllocFailure st → ProverAsm.Runtime.AbortStop st ∧ Host.refuses → Stp st) {S' : Nat} (hb : E.rt.budget ≤ S')
    (hfmt : ∀ σ, SiteFormatFn Stp E E.rt S' σ) (σ0 : RtState) (m0 : MachineData) (hpre : Pre E E.rt (S' + 144) σ0 m0) :
    Eventually E.tr (Done Stp E.rt (S' + 144) σ0 m0) ⟨m0, Kraken.label! execErrorNewLabel⟩ := by
  rw [show Kraken.label! execErrorNewLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hS : 144 ≤ S' + 144 := Nat.le_add_left _ _
  have hS' : S' + 144 ≤ S' + 144 := Nat.le_refl _
  have htail := tail_step (Stp := Stp) hp hE hpre hS
  have hstr := str_step hp hE hpre hS htail
  have hmal' := mal_step hp hE hpre hS' (fun σ ↦ hE.mallocFn hb σ)
    (malRet_step hstp hp hE hpre hS (mcp_step hp hE hpre hS' (hE.memcpyFn hb) rfl hstr))
  have hfmt' := fmt_step hp hE hpre hS' hfmt (fmtRet_step hp hE hpre hS htail)
  have hno := noLine_step hp hE hpre hS hmal' (loopN_run hp hE hpre hS hmal' hstr)
  have hline := line_step hp hE hpre hS hno hfmt' (loopL_run hp hE hpre hS hfmt')
  exact Eventually.bindR (entry_step hp hE hpre hS) fun st ⟨g, hA⟩ ↦
    hdr_step hp hE hpre hS hline hno g st hA

/-- **`ExecError::new`'s contract under the run `E`.** -/
theorem execErrorNew_E [Host] {k : Nat} (hp : Placed code k) {E : RunCfg} (hE : E.Ok) {S' : Nat} (hb : E.rt.budget ≤ S')
    (hfmt : ∀ σ, SiteFormatFn E.Stp E E.rt S' σ) : ExecErrorNewE E E.rt (S' + 144) := fun σ m hm ↦
  execErrorNew_run hp hE hE.stop hb hfmt σ m ⟨hm.1, hm.2⟩

/-- **`ExecError::new`'s sequential contract** (`ExecErrorNewSpec`), its stops an allocation failure, given `format_inner`'s of the same form. -/
theorem execErrorNew_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} (hC : (seqCfg rt).Ok) {S' : Nat} (hb : rt.budget ≤ S')
    (hfmt : ∀ σ, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! formatInnerLabel) (SiteFormatPre rt S' σ) (SiteFormatPost rt S' σ)) (σ : RtState) :
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! execErrorNewLabel) (ErrNewPre rt (S' + 144) σ)
      (fun m m' ↦ ErrNewPost rt (S' + 144) σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m') := fun m hm ↦
  execErrorNew_run (E := seqCfg rt) (Stp := ProverAsm.Statement.AtAllocFailure) hp hC (fun _ h _ ↦ h) hb (fun σ m h ↦ hfmt σ m h.1.1) σ m
    ⟨hm, ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h, .inl fun _ h ↦ h⟩⟩

end

#guard_axioms execErrorNew_E
#guard_axioms execErrorNew_spec

end ProverX64V3Clmul.Execute.ErrNew
