module

public import ProverX64V3Clmul.Runtime.BodyStep
public meta import ProverX64V3Clmul.Runtime.BodyStep
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import ProverAsm.Layout.X64.Frag.Spec
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverX64V3Clmul.Shim.CpuProve
public import ProverX64V3Clmul.Shim.ProveExec.Entry
public import ProverAsm.Layout.X64.Frag.Spec
import ProverAsm.Heavy

/-!
# The stretches of `cpu::prove` and `cpu::prove_execution` to 23, 69 and 118, in their own code (x86-64)

Each of the three stretches makes one call and else runs in its function's own first directives:

- `cpu::prove` from its entry to 23: the call of `execute_with`, which returns to 23 (`OnTo23`);
- from 23 to 67 of `cpu::prove`, where it calls `prove_execution`, and that one's head to 69: the call of `memcpy`, which returns to 31 (`OnTo69`);
- `prove_execution` from 69 to 118 or 112: the call of `layout_of`, which returns to 104 (`OnTo118`).

The premise of the proofs for any step relation on the function's own walks (`Walks`) holds there for the machine's steps from these directives alone (`stepOn`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim ProverX64V3Clmul.Shim.ProveExec
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_len)

@[expose] public section

/-- The instructions of `cpu::prove` before 23. -/
def OnTo23 [Host] (kp : Nat) : Int64 → Prop := InBody kp 23

/-- The instructions of `cpu::prove` before 67, and those of `prove_execution` before 69. -/
def OnTo69 [Host] (kp ke : Nat) (a : Int64) : Prop := InBody kp 67 a ∨ InBody ke 69 a

/-- The instructions of `prove_execution` before 112. -/
def OnTo118 [Host] (ke : Nat) : Int64 → Prop := InBody ke 112

end

public section

/-- The condition on which `cpu::prove`'s entry goes to `InvalidRate`. -/
private def badRate : SBool × Bool := (.not (.cmp .ult .W64 (.bin .add .W64 (.var 9) (.lit 18446744073709551615)) (.lit 4)), true)

/-- The conditions on which the stretch from 69 goes to its panic: a length is not a power of two. -/
private def badLengths : List (SBool × Bool) := [1, 2].map fun r ↦ (.not (.cmp .eq .W32 (.un .popcnt .W64 (.load r 0 8)) (.lit 1)), true)

private theorem entry_ok : bodyOk Prove.CpuProve.code 23 (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.entry [badRate] = true := by heavy_decide

private theorem afterExec_ok : bodyOk Prove.CpuProve.code 67 (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.afterExec [] = true := by heavy_decide

private theorem afterCopy_ok : bodyOk Prove.CpuProve.code 67 (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.afterCopy [] = true := by heavy_decide

private theorem okRun_ok : bodyOk Prove.CpuProve.code 67 (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.okRun [] = true := by heavy_decide

private theorem c0_ok : bodyOk Prove.CpuProveExecution.code 112 ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.c0 badLengths = true := by heavy_decide

private theorem cL_ok : bodyOk Prove.CpuProveExecution.code 112 ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.cL [] = true := by heavy_decide

variable [H : Host] {kp ke : Nat}

/-- `cpu::prove`'s entry to its first call, at a rate of 1 to 4. -/
theorem entry_body {m : MachineData} (hp : Placed Prove.CpuProve.code kp) (hρ : 1 ≤ (reg m .r9).toNat ∧ (reg m .r9).toNat ≤ 4) :
    WalksAt (stepOn (OnTo23 kp)) (fun env ↦ env.vars 9 = reg m .r9) Prove.CpuProve.code kp (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.entry := by
  refine walks_body entry_ok (fun env hc c h ↦ ?_) (fun _ h ↦ h) hp
  obtain rfl := List.mem_singleton.1 h
  show SBool.eval env (.not _) ≠ true
  rw [SBool.eval, CpuProve.rate_spec, hc, decide_eq_true hρ]
  decide

theorem afterExec_body (hp : Placed Prove.CpuProve.code kp) : Walks (stepOn (OnTo69 kp ke)) Prove.CpuProve.code kp (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.afterExec := walks_body afterExec_ok (fun _ _ _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ .inl h) hp

theorem afterCopy_body (hp : Placed Prove.CpuProve.code kp) : Walks (stepOn (OnTo69 kp ke)) Prove.CpuProve.code kp (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.afterCopy := walks_body afterCopy_ok (fun _ _ _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ .inl h) hp

theorem okRun_body (hp : Placed Prove.CpuProve.code kp) : Walks (stepOn (OnTo69 kp ke)) Prove.CpuProve.code kp (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.okRun := walks_body okRun_ok (fun _ _ _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ .inl h) hp

/-- From 69 to the call of `layout_of`, where both lengths are powers of two. -/
theorem c0_body {d : MachineData} (hp : Placed Prove.CpuProveExecution.code ke) (hd : ProverAsm.Layout.X64.Frag.PowLens d) :
    WalksAt (stepOn (OnTo118 ke)) (ProverAsm.Layout.X64.Frag.LengthsIn d) Prove.CpuProveExecution.code ke ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.c0 := by
  refine walks_body c0_ok (fun env hc c h ↦ ?_) (fun _ h ↦ h) hp
  have key : ∀ (r : Nat) {n : Nat}, n < 2 ^ 64 → n = 2 ^ n.log2 → env.load r 0 8 = BitVec.ofNat 64 n → SBool.eval env (.not (.cmp .eq .W32 (.un .popcnt .W64 (.load r 0 8)) (.lit 1))) ≠ true := fun r n h1 h2 h3 ↦ by
    have h4 := ProverAsm.Layout.X64.Frag.popcnt_of_pow h1 h2
    rw [← h3] at h4
    show (!(CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (env.load r 0 8)) (BitVec.ofNat 64 1))) ≠ true
    rw [h4]
    decide
  rcases List.mem_cons.1 h with rfl | h
  · exact key 1 (LibcWitness.wordOf_lt _ _) hd.1 hc.1
  · obtain rfl := List.mem_singleton.1 h
    exact key 2 (LibcWitness.wordOf_lt _ _) hd.2 hc.2

theorem cL_body (hp : Placed Prove.CpuProveExecution.code ke) : Walks (stepOn (OnTo118 ke)) Prove.CpuProveExecution.code ke ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.cL := walks_body cL_ok (fun _ _ _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h) hp

/-- **The head of `prove_execution` to 69**, by its own steps. -/
theorem head_body {rt : Runtime} {S : Nat} {σ : RtState} {a' : RunMem} {B : BitVec 64 → Nat} {m : MachineData} (hp : Placed pe ke) (h : HeadPre rt S σ a' B m) (hu : a'.urLen = 0) :
    Eventually (stepOn (OnTo69 kp ke)) (fun st ↦ st.pc = Host.addrOf (ke + 69) ∧ At69 m st.data) ⟨m, Host.addrOf ke⟩ := by
  have hl := pe_len
  have hp1 : @Placed (H.bodyAt m.fsBase) pe ke := hp
  have hp' : @Placed ((H.bodyAt m.fsBase).mask (OffBody ke 69)) (pe.take 69) ke := Placed.mask (H := H.bodyAt m.fsBase) (@Placed.take (H.bodyAt m.fsBase) _ _ hp1 69) fun j hj _ h ↦ h ⟨j, by rw [List.length_take] at hj; omega, rfl⟩
  have h1 := @head_ok_of ((H.bodyAt m.fsBase).mask (OffBody ke 69)) rt S σ a' B m ke ?_ ?_ (by
    have h3 : @HeadPre (@instLabelsOfHost (H.bodyAt m.fsBase)) rt S σ a' B m := h
    rw [mask_inst (H := H.bodyAt m.fsBase) (M := OffBody ke 69)]
    exact h3) hu
  · have e : @Host.addrOf ((H.bodyAt m.fsBase).mask (OffBody ke 69)) ke = Host.addrOf ke := mask_addrOf (H := H.bodyAt m.fsBase) (M := OffBody ke 69) ke
    rw [e] at h1
    have h2 := unmask_body (k := ke) (n := 69) (s := ⟨m, Host.addrOf ke⟩) h1
    refine Eventually.of_imp (fun _ _ h ↦ ⟨.inr h.1, h.2⟩) (Eventually.monoR h2 fun _ h ↦ ⟨h.1.trans (mask_addrOf _), ?_⟩ : Eventually (stepOn (InBody ke 69)) _ _)
    have h3 := h.2
    rw [mask_inst (H := H.bodyAt m.fsBase) (M := OffBody ke 69)] at h3
    exact h3
  · refine List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_
    rw [sl_len (by omega)] at hi
    have h2 := List.isInfixAt_iff_getElem?.1 hp'.1 i (by rw [List.length_take]; omega)
    rw [Nat.add_zero, h2, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [sl, List.drop_zero, List.getElem?_take]
    rw [ite_pos (by omega), ite_pos (by omega)]
  · rw [mask_inst (H := H.bodyAt m.fsBase) (M := OffBody ke 69), mask_addrOf (H := H.bodyAt m.fsBase) (M := OffBody ke 69)]
    exact hp.label pe_labels.2.2.2.2.2.2.2

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.head_body
