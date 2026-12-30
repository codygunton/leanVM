module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.Tail
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): `HintOk`

`hintOk_log2Ceil`: from `HintPre` at the handler's entry (`.LBB484_183`, 1086), `HintPost`.
`bits_base` (`bits_step`), the word's loop (`setup_step`, `loop_run`), then `cl`, `g_pow` and the
put (`tail_step`), and the model (`runHint_log2Ceil`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new` and `heap_base::<Mem>` (`MemHeapBaseSpec`); the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells runHint bitsBase)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt bitsBase_ok_le)

@[expose] public section

variable [Host]

/-- **`Log2Ceil`'s handler** (`RHint`'s tag `8`), given the callees' contracts. -/
theorem hintOk_log2Ceil {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) (hH : MemHeapBaseSpec rt S) : HintOk K rt S 8 := by
  have hbaby := babyBlocksPos
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨bits, dst, nbits, floor, rfl⟩ :
      ∃ bits dst nbits floor, h = .log2Ceil bits dst nbits floor := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, _, rfl⟩
  have hnb : nbits ≤ 128 := H.wf
  -- The model, past `bits_base`.
  have hrun : ∀ {bb : Nat} {x0 : Mem GPow}, bitsBase s.mem s.r.fp bits nbits = .ok (bb, x0) →
      runHint s.mem s.r (.log2Ceil bits dst nbits floor) sid =
        (tailRes x0 s.r.fp dst bb nbits floor).map (·, s.r) := by
    intro bb x0 hb
    rw [E2.runHint_log2Ceil, hb]
    simp only [tailRes, muOf]
    split <;> rfl
  have hrunE : ∀ {f : Fault}, bitsBase s.mem s.r.fp bits nbits = .error f →
      runHint s.mem s.r (.log2Ceil bits dst nbits floor) sid = (Except.error f).map (·, s.r) := by
    intro f hb
    rw [E2.runHint_log2Ceil, hb]
    rfl
  refine (bits_step hpl hE hH hbaby H).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨bb, x0, hbb, h1⟩ | ⟨f, hbb, hend⟩ | hstop
  · have hle := bitsBase_ok_le hbb
    have tail : ∀ st, AtTail c k s L m x0 (hintAt hp i) bb nbits st →
        Eventually (step1 Host.exe) (HintPost c k s L (.log2Ceil bits dst nbits floor) sid m) st :=
      fun st hT ↦ (tail_step put_cell hpl hG hC hSp hE hbaby H hT).mono fun st' h' ↦
        h'.post (hrun hbb)
    rcases h1 with ⟨hnb0, hA⟩ | hT
    · obtain ⟨s1, hx0, hrunL⟩ := setup_step hpl H.on hnb0 hle hA
      subst hx0
      refine hrunL.bind fun st2 h2 ↦ (loop_run hpl H.on hnb hle 0 st2 h2).bind fun st3 h3 ↦ ?_
      rcases h3 with hT | hstop
      · exact tail st3 hT
      · exact .done _ (.inr hstop)
    · exact tail st1 hT
  · exact .done _ (hend.post (hrunE hbb))
  · exact .done _ (.inr hstop)

#guard_axioms hintOk_log2Ceil

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil
