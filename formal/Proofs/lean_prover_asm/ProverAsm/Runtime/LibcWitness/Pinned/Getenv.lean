module

public import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
public import ProverAsm.Runtime.LibcWitness.AnyHost
public import ProverAsm.Runtime.X64.EnvLookup.Env
meta import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
meta import NativeRustcX64.Mem.Common
import ProverAsm.Heavy

/-!
# `getenv`'s contract on any host that places the witness's `getenv`

`getenv_anyHost`: `GetenvDbgProfSpec`, for each runtime and each stack. The host's other code can be any code. This
shows that the contract can be met. That the process's own environment has no `DBG_PROF` stays an assumption.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

set_option Elab.async false

sym_block e_gv0 := exec gv0 (init [])
sym_block e_gv1 := exec gv1 sRet

/-- `getenv`'s contract on a host whose steps keep the direction flag. -/
theorem getenv_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed getenvCode k) (hdf : DfKept) (rt : Runtime) (S : Nat) :
    GetenvDbgProfSpec rt S := by
  intro σ m hm
  refine (spec_df' hdf (P := GetenvDbgProfPre rt S σ) (Q := fun m m' ↦
    (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ reg m' .rax = 0)
    (fun _ h ↦ h.2.1) (fun m hm ↦ ?_) m hm).mono fun _ ⟨h1, h2, ⟨h3, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h5, h4⟩
  have b0 : gv0.IsInfixAt Host.prog k :=
    (List.isInfixAt_flatten (ls := getenvBlocks) (i := 0) rfl).trans hp.1 (by simp [gv0])
  have b1 : gv1.IsInfixAt Host.prog (k + gv0.length) :=
    (List.isInfixAt_flatten (ls := getenvBlocks) (i := 1) rfl).trans hp.1 (by simp [gv1])
  rw [show Kraken.label! "getenv" = Host.addrOf k from hp.label (j := 0) rfl]
  refine exec_at (st := ⟨m, Host.addrOf k⟩) b0 e_gv0 (Env.wf_nil _) (fun _ h ↦ nomatch h) rfl (match_nil _)
    fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hr1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have ha1 : reg st1.data .rax = 0#64 := hm1.regs .rax _ rfl
  refine (ret_then b1 e_gv1 rfl rfl rfl (by decide) hpc1 (stackOk_zero hm.1.1) hr1 fun _ _ ↦ by rw [hd1]).mono
    fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ?_
  exact ⟨h1, h2, ⟨σ, rtPost_same hm.1 (hs1.trans h5) (h3.trans hd1) _, rfl, holeKept_of_eq (h3.trans hd1)⟩, h4.trans ha1⟩

/-- **`getenv`'s contract holds on each host that places this `getenv`.** -/
theorem getenv_anyHost [h : Host] {k : Nat} (hp : NativeRustcX64.Placed getenvCode k) (rt : Runtime) (S : Nat) :
    GetenvDbgProfSpec rt S := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have e := @getenv_spec (stripZmmsDfHost h) _ (hp.toStripZmmsDf (by decide +kernel)) (dfKept_stripZmmsDf h) rt S
  unfold GetenvDbgProfSpec at e
  rw [hL] at e
  exact fun σ ↦ spec_of_strip (e σ)

end

#guard_axioms getenv_anyHost

end ProverAsm.Runtime.LibcWitness
