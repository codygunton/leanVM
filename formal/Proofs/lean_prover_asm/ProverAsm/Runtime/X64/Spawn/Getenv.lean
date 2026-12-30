module

public import ProverAsm.Runtime.X64.EnvLookup.Closure
public import ProverAsm.Runtime.X64.Spawn.Contract
import ProverAsm.Runtime.X64.Spawn.Kit
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# `getenv`'s closure in the spawn loop's form

`EnvLookup/Closure.lean` proves the function at a variable that is not set; this is its contract as an `Eff`. The spawn loop
reads `RUST_MIN_STACK`, the stack size of a new thread.

**Open**: `GetenvUnsetSpec`, the C library's `getenv` returns `0` at this variable. It is a premise about the process's
environment: nothing sets the variable. A process that sets it is not covered.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.X64

public section

/-- **`getenv`'s closure answers "no value"** at a variable that is not set, with 48 bytes of stack besides `getenv`'s `S0`. -/
theorem getenv0_unset [Host] {rt : Runtime} {S S0 k : Nat} {ks : List UInt8}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k) (hge : EnvLookup.Closure.GetenvUnsetSpec ks rt S0)
    (hS : S0 + 48 ≤ S) : Getenv0UnsetSpec rt S ks := by
  rintro σ m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have own : ∀ {a : BitVec 64} {n : Nat}, CallerBytes σ S m a n → 0 < n → OwnBlk S σ m (a, n) := fun hc h0 ↦
    ⟨h0, hc.2.1, fun i hi ↦ ⟨hc.1 i hi, hc.2.2 i hi⟩⟩
  refine (EnvLookup.Closure.closure_spec_at hp hge hS σ m
    { rtp := h1.1.1, df := h1.1.2.1, align := h1.1.2.2, out := own h2.1 (by decide), outGot := h2.2
      lock := own h3.1 (by decide), lockGot := h3.2, free := h5, slot := own h6.2.1 (by decide), bound := h6.1
      outLock := h4, outSlot := h6.2.2 _ List.mem_cons_self
      lockSlot := h6.2.2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      key := h7, keyNw := h8.2.1
      keyOff := fun i hi ↦ ⟨(h8.2.2 i hi).1, (h8.2.2 i hi).2, h9 i hi⟩ }).mono fun st ⟨e1, e2, σ', hb, hw⟩ ↦ ?_
  have e := Eff.of_same hb.post hb.gift hb.same hb.hole hb.df
  have hnw : envLock.toNat + 12 ≤ 2 ^ 64 := h3.1.2.1
  refine ⟨e1, e2, σ', e, e.word h1.1.1 ⟨fun i hi ↦ h3.1.1 i (by omega), Nat.le_trans (Nat.add_le_add_left (by decide) _) hnw,
    fun i hi ↦ h3.1.2.2 i (by omega)⟩ (fun i hi hq ↦ ?_) (fun _ _ ↦ not_inBlks_nil) h5,
    wordAt_of_digits (by decide) fun i hi ↦ (hw i hi).trans ?_⟩
  · exact not_inRange_of_apart h3.1.2.1 h2.1.2.1 (Or.symm h4) (Hrk.inRange_at h3.1.2.1 (by omega))
      (Nat.lt_of_lt_of_le hq (by decide))
  · unfold NativeRustcX64.Sym.byteOf
    rw [Nat.pow_mul]
    rfl

#guard_axioms getenv0_unset

end

end ProverAsm.Runtime.Spawn
