module

public import ProverX64V3Clmul.Shim.ProveExec.Layout
public import ProverAsm.Contract.Prove.ImageCommit

/-!
# `cpu::prove_execution` from its entry to 69: a piece of the run to the commitment

`At69.seg` is stage 4's `RunSeg`: the code calls nothing, so the runtime's state is the entry's, and it writes only the
2936 bytes of stack below the entry's RSP. `At69.stack`: the commitment's frame and the stack below it, at the RSP of
69, are in the entry's stack.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Contract.Prove.EntryImage (RunSeg)
open ProverX64V3Clmul.Shim.Drop

public section

/-- **Stage 4's piece of the run**: from the entry `m` to directive 69, for a memory `Z` that has the call's stack, as
`CallZ` does. -/
theorem At69.seg [Host] {rt : Runtime} {S : Nat} {σ : RtState} {a : RunMem} {B : BitVec 64 → Nat} {m d : MachineData}
    (h : HeadPre rt S σ a B m) (hA : At69 m d)
    {Z : BitVec 64 → Prop} (hZ : ∀ q, scratchRet m (S + hF.P + 8) q → Z q) : RunSeg Z σ m σ d where
  own _ hq := .inl hq
  live b hb _ hq := .inr (.inr (.inl ⟨b, hb, hq⟩))
  gone _ hq := .inr (.inl (isNone_of_kept hA.kept hq))
  same q hq := hA.same q fun hf ↦ hq (.inr (.inr (.inr (hZ q (scratch_ret (frame_in h.run hf))))))
  hole := HoleKept.of_sameOutside hA.same fun _ hq ↦ (h.stack (scratch_ret (frame_in h.run hq))).2

/-- The frame at 69, with the return slot, and `n` bytes of stack below it are in the entry's stack. -/
theorem At69.stack [Host] {rt : Runtime} {S : Nat} {σ : RtState} {a : RunMem} {B : BitVec 64 → Nat}
    {m d d' : MachineData} (h : HeadPre rt S σ a B m) (hA : At69 m d) (hr : rspOf d' = rspOf d) {n : Nat}
    (hn : n ≤ S + 8) {q : BitVec 64} (hq : scratch d' n q ∨ InRange (rspOf d' - BitVec.ofNat 64 8) (2888 + 8) q) :
    scratchRet m (S + hF.P + 8) q := by
  have hd : rspOf d' = rspOf m - BitVec.ofNat 64 hF.P := hr.trans hA.rsp
  rcases hq with hq | hq
  · refine low_in h.run hd ?_
    have hnum := rsp_num h.run hd
    have hT := h.run.T
    have htop := h.run.top
    rw [scratch_iff (by omega)] at hq
    rw [scratchRet_iff (by omega) (by omega)]
    omega
  · exact local_in h.run hd hq

end

#guard_axioms At69.seg

end ProverX64V3Clmul.Shim.ProveExec

-- rebuild
