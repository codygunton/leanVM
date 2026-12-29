module

public import ProverAsm.Layout.X64.Build.Disp.Cut

/-!
# The blocks that the build gives back (x86-64)

`taken_byte`, `taken_line`: their bytes are off the pool, the stack, the frame and `IN_TASK`, and they are no worker's
lines.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {q : BitVec 64}

/-- **A byte of a block that the build gives back** is no byte of the pool, of the stack, of the frame, of `IN_TASK`,
and is data memory and none of the runtime's at the start. -/
theorem taken_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hq : InRegions a.taken
    q) :
    ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧
        ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      ¬ (σ0.own q ∨ Unm m0 q) := by
  have hl : LooseA σ0 T sc a m0 q := .inr hq
  refine ⟨fun hb ↦ (pool_byte h hb).2.2.2.2.2.2 hq, fun hs ↦ (stack_firm h hs).2 hl, fun hf ↦
      (frame_firm h hS8 (.inl hf)).2 hl,
    fun hf ↦ (frame_firm h hS8 (.inr hf)).2 hl, fun hx ↦ ?_⟩
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨j, hj, rfl⟩ := inRange_eq hin
  have hlv := taken_live h hb
  rcases hx with hx | hx
  · exact h.rtPre.2.2.1.1 b hlv j hj hx
  · exact unm_none hx ((h.rtPre.2.2.1.2.2 b hlv).1 j hj)

/-- A block that the build gives back is no worker's line. -/
theorem taken_line (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {b : BitVec 64 × Nat}
    (hb : b ∈ a.taken) {i : Nat} (hi : i < T) :
    b ≠ lineBlock (sc.lines i) := fun he ↦ by
  have h0 := (h.rtPre.2.2.1.2.2 b (taken_live h hb)).2.2.2.2.1
  have hin : InRange b.1 b.2 b.1 := by simp [InRange, h0]
  refine h.scratchPre b.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, by
      rw [← he]; exact hin⟩
    ⟨b, ?_, hin⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))

end

end

#guard_axioms taken_byte
#guard_axioms taken_line

end ProverAsm.Layout.X64.Build.S3
