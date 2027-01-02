import ProverX64V3Clmul.Runtime.Witness.Joint.P04

/-!
# The rule on the library's data holds at a real call (x86-64)

`DataRule` is the calling rule at the entry of `memcpy`, `memset` and `memmove`, with the bytes that the C library reads as it left them. It is a premise of the
library's contracts, so a proof of a call must give it. This file shows that it can be given, for a runtime that fixes bytes:

- `wrt_fixes`: the model runtime fixes four bytes. They are the upper half of the heap's end, which stays below `2 ^ 32`, so they are `0` in every state.
- **`dataRule_joint`**: on the joint host, the pinned `prove_execution` calls `memcpy` (directive 2631) from a state that meets the runtime's precondition. One step
  later the code is at the entry of `memcpy`, and `DataRule` holds there for the bytes that `memcpy` may write: the destination and its stack.

The state before the call is the one of `p04_copy_joint`. It is not shown to be a state of a run.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverX64V3Clmul.Shim.P04

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **The model runtime fixes bytes**: bytes 4 to 7 of the heap's end are `0` in each of its states. -/
theorem wrt_fixes (B : Nat) {i : Nat} (h4 : 4 ≤ i) (h8 : i < 8) : (wrt B).Fixes (bumpW + BitVec.ofNat 64 i) (some 0) := fun σ d ⟨h, hi⟩ ↦ by
  refine ⟨hi.ownBump i (by omega), ?_⟩
  have hh : h < 256 ^ 4 := Nat.lt_of_le_of_lt hi.hi (by decide)
  rw [hi.bump.byte h8, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) h4))]
  rfl

set_option maxRecDepth 100000 in
/-- **`DataRule` at the entry of `memcpy`, called by the pinned `prove_execution` on the joint host.** The runtime fixes the byte `bumpW + 4`. -/
theorem dataRule_joint : ∃ (k : Nat) (σ : RtState) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    RtPre (wrt 64) (64 + 8) σ m ∧ (wrt 64).Fixes (bumpW + 4#64) (some 0) ∧
    step1 Host.exe ⟨m, Host.addrOf (k + 2631)⟩ fun st ↦ st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + 2632) ∧
      (reg st.data .rdx).toNat = 296 ∧ MemcpyPre st.data ∧ DataRule (wrt 64) (CopyMem 64 st.data) st.data := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨hs, h2, h3⟩ := call_base (m := mCpy) no_data rfl rfl
  have hoff : ∀ q, InRange 0x20002000#64 296 q → ¬ scratchRet mCpy (64 + 8) q ∧ ¬ sT.own q := fun q hq ↦
    area_off hs (A := 0x20002000) (n := 296) (by decide) (by decide) hq
  refine ⟨k, sT, mCpy, hk, h2, wrt_fixes 64 (by decide) (by decide),
    step1_mono (NativeRustcX64.Sym.StepRel.lift (NativeRustcX64.Sym.instr_off (hk.1.getElem?_of (i := 2631) rfl rfl)) (got_edge (S := 64) (i := 2631) (st := ⟨mCpy, Host.addrOf (k + 2631)⟩) (l := "memcpy") hk (by decide) (by decide +kernel) memcpy_ok h2 rfl)) fun c e ↦ ?_⟩
  have ed : reg c.data .rdi = 0x20002000#64 := e.args .rdi (by simp)
  have es : reg c.data .rsi = 0x20003000#64 := e.args .rsi (by simp)
  have en : reg c.data .rdx = 296#64 := e.args .rdx (by simp)
  have hpre : MemcpyPre c.data := by
    unfold MemcpyPre
    rw [ed, es, en, e.rsp]
    exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono (e.stack h2.1) (Nat.zero_le _),
      fun i hi ↦ e.kept _ (dT_mapped no_data (A := 0x20002000) (n := 296) (by decide) i hi),
      fun i hi ↦ e.kept _ (dT_mapped no_data (A := 0x20003000) (n := 296) (by decide) i hi),
      by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold Apart; decide,
      show Apart 0x20002000#64 296 (0x20100000#64 - 8#64) 8 by unfold Apart; decide⟩
  refine ⟨e.pc, e.ret, by rw [en]; rfl, hpre, .of_rt (.of_push h3 e.rsp (e.df.trans rfl)) (e.rtPre h2) fun q hq ↦ (hoff q ?_).2⟩
  rw [ed, en] at hq
  exact hq

/-- **So the fixed bytes are off what the call writes**: `memcpy` may not write the byte `bumpW + 4`, and it is `0` at the entry. -/
theorem dataRule_says {m : MachineData} (h : DataRule (wrt 64) (CopyMem 64 m) m) : m.dmem.get? (bumpW + 4#64) = some 0 ∧ ¬ CopyMem 64 m (bumpW + 4#64) :=
  h.2 _ _ (wrt_fixes 64 (i := 4) (by decide) (by decide))

#guard_axioms wrt_fixes
#guard_axioms dataRule_joint
#guard_axioms dataRule_says

end ProverX64V3Clmul.Runtime.Witness.Joint
