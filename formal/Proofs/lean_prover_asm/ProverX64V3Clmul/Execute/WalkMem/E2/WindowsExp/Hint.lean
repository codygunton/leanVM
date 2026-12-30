module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): `HintOk`

`hintOk_windowsExp`: from `HintPre` at the handler's entry (`.LBB484_63`, 446), `HintPost`. The
entry and its assert (`entry_step`), the cell past `MAX_CELLS` (`err_step`) or `Mem::get`
(`get_word`), `bits_base` of `at.saturating_add(count)` cells (`word_step`, `heap_step`), the loop
(`start_step`, `loop_run` of `body_step`: each window by `window_step`, `g_pow` by
`ExpPow.pow_run`, the put by `put_cell`), and the model (`runHint_windowsExp`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new` and `heap_base::<Mem>` (`MemHeapBaseSpec`); the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putEach runHint bitsBase)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt bitsBase_ok_le)

@[expose] public section

variable [Host]

/-- **`WindowsExp`'s handler** (`RHint`'s tag `12`), given the callees' contracts. -/
theorem hintOk_windowsExp {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) (hH : MemHeapBaseSpec rt S) : HintOk K rt S 12 := by
  have hbaby := babyBlocksPos
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨value, dest, pos, start, width, count, rfl⟩ :
      ∃ value dest pos start width count, h = .windowsExp value dest pos start width count := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, _, _, _, rfl⟩
  have hw64 : width ≤ 64 := H.wf.1
  refine (entry_step hpl H).bind fun st0 h0 ↦ ?_
  rcases h0 with hstop | ⟨h0, hend⟩
  · exact .done _ (.inr hstop)
  obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id h0
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_word hpl get_walks H h0 hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | hG1
    · exact .done _ (.inr hstop)
    refine (word_step hpl hE hbaby H hG1).bind fun st2 h2 ↦ ?_
    have hbits : Eventually (step1 Host.exe) (BitsOut c k s L m dest
        (min (pos + count) (2 ^ 32 - 1)) (s.mem.word (s.r.fp + value)) (hintAt hp i) count) st2 := by
      rcases h2 with h2 | ⟨ptr, rfl, hH2⟩
      · exact .done _ h2
      · exact heap_step hpl hE hH hbaby H hH2
    refine hbits.bind fun st3 h3 ↦ ?_
    have hrun : ∀ {res : Except Fault (Mem GPow)} {bbr : Except Fault (Nat × Mem GPow)},
        bitsBase s.mem s.r.fp dest (min (pos + count) (2 ^ 32 - 1)) = bbr →
        (match bbr with
          | .error e => Except.error e
          | .ok (bb, m') => putEach m' (bb + pos) count
              (E2.windowOf (s.mem.word (s.r.fp + value)) start width)) = res →
        runHint s.mem s.r (.windowsExp value dest pos start width count) sid = res.map (·, s.r) := by
      intro res bbr hb hres
      rw [E2.runHint_windowsExp, hb, ← hres]
      simp only [hlt, ↓reduceIte]
      rcases bbr with e | ⟨bb, m'⟩ <;> rfl
    rcases h3 with ⟨bb, x0, hbb, hS3⟩ | ⟨f, hbb, hend'⟩ | hstop
    · have hle := bitsBase_ok_le hbb
      have hnb : bb + pos + count ≤ maxCells := by unfold maxCells at hle ⊢; omega
      refine ((start_step hpl H.on (W := ⟨x0, s.mem.word (s.r.fp + value), hintAt hp i, bb, pos,
        count, start, width⟩) hnb hS3).bind fun st5 h5 ↦ ?_).mono
        fun st6 (h6 : EndAt c k s L m _ st6) ↦ h6.post (hrun hbb rfl)
      rcases h5 with h5 | h5
      · exact loop_run (body_step put_cell hpl hG hC hSp H rfl hw64 hend hnb) 0 st5 h5
      · exact .done _ h5
    · exact .done _ (hend'.post (hrun hbb rfl))
    · exact .done _ (.inr hstop)
  · exact err_step hpl hE hbaby H h0 hpc0 hge

#guard_axioms hintOk_windowsExp

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
