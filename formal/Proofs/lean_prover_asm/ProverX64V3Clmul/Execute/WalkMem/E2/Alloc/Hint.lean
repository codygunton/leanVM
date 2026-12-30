module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Run
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Disp
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Chain
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Alloc` handler (x86-64): `HintOk`

`hintOk_alloc`: `RHint::Alloc { ptr, size }` (tag `2`) enters at `.LBB484_28` (270), the shared
dispatch (`disp_step`) to `.LBB484_405` (2450), then the allocation (`alloc_step`) of `size` cells
with the model's `allocate`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint runHint)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- **`AllocAt` past the dispatch**: at `jtTarget 1 (t - 1)` (`AtDisp`) with R15 `ptr` and R13
`size`, both `u32`s, the loop still at the entry's `s`, nothing done. -/
theorem AtDisp.allocAt (H : HintPre c s L i n hp sp h sid m) {t ptr size : Nat}
    {st : MachineState} (hD : AtDisp k m t ptr size st) (hptr : ptr < 2 ^ 32)
    (hsize : size < 2 ^ 32) : AllocAt c s L m ptr size s st.data := by
  obtain ⟨-, hd, hrsp, hdf, -, hrbp, -, h15, h13⟩ := hD
  have hon : On c s L st.data := H.on.congr hd hrsp hdf
  refine ⟨E2.PutSt.start H.on hon (Step.of_fixed H.on (fun p hp ↦ by rw [hd]; exact hp)
      (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim))
      (fun p _ ↦ by rw [hd]), h15, h13, hrbp.trans H.rbp, hptr, hsize⟩

end

/-- **`Alloc`'s handler** (`RHint`'s tag `2`), given the callees' contracts. -/
public theorem hintOk_alloc [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hX : MemExtendSpec rt S) (hN : MemNoteSpec rt S)
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S) :
    HintOk K rt S 2 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨p, sz, rfl⟩ : ∃ p sz, h = .alloc p sz := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, rfl⟩
  have hF : allocFields m.dmem (hintAt hp i) p sz := H.hint.1
  have hpLt : p < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hsLt : sz < 2 ^ 32 := by have := lt_of_wordAt hF.2; simpa using this
  refine (disp_step hpl H (by rw [ht]; decide) (by rw [ht]; decide) hF.1 hF.2).bind
    fun st hD ↦ ?_
  have hpc : st.pc = Host.addrOf (k + 2450) := by
    rw [hD.1, ht]; rfl
  exact alloc_step hpl hE hX hN hG hC hSp H (hD.allocAt H hpLt hsLt) rfl hpc

#guard_axioms hintOk_alloc

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
