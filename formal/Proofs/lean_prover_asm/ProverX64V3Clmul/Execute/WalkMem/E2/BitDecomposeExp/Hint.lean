module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Heap
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
public import ProverAsm.Model.Execute.Dlog

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): `HintOk`

`hintOk_bitDecomposeExp`: from `HintPre` at the handler's entry (`.LBB484_176`, 1055), `HintPost`.
The entry (`entry_step`), the cell past `MAX_CELLS` (`err_step`) or `Mem::get` (`get_word`),
`in_k` and `bounded_dlog` (`dlog_step`), its result and `bits_base` (`dlogOut_step`, `heap_step`),
the loop (`start_step`, `loop_run` of `body_step`), and the model (`runHint_bitDecomposeExp`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new`, `heap_base::<Mem>` (`MemHeapBaseSpec`) and `bounded_dlog` (`Hints.DlogSpec`);
the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putEach runHint bitsBase inK)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt bitsBase_ok_le)

@[expose] public section

/-- `bounded_dlog`'s result is below `2^128`, for `nbits < 81`. -/
theorem dlog_lt {x : LeanVM.Parameters.K} {nbits nv : Nat} (hn : nbits < 81)
    (h : LeanVM.Prover.Exec.boundedDlog x nbits = some nv) : nv < 2 ^ 128 := by
  have hs := (ProverAsm.Model.Execute.boundedDlog_sound h).2
  have hle : 2 ^ 17 * (0 + if 17 < nbits then 2 ^ (nbits - 17) else 1) ≤ 2 ^ 128 := by
    split
    · rw [zero_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · norm_num
  omega

variable [Host]

/-- **`BitDecomposeExp`'s handler** (`RHint`'s tag `10`), given the callees' contracts. -/
theorem hintOk_bitDecomposeExp {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) (hH : MemHeapBaseSpec rt S) {Sd : Nat}
    (hSd : Sd + dlogFrame = S) (hD : DlogSpec rt Sd) : HintOk K rt S 10 := by
  have hbaby := babyBlocksPos
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨value, bits, nbits, rfl⟩ : ∃ value bits nbits, h = .bitDecomposeExp value bits nbits := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, rfl⟩
  have hn81 : nbits < 81 := H.wf
  refine (entry_step hpl H).bind fun st0 h0 ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id h0
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_word hpl get_walks H h0 hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | hG1
    · exact .done _ (.inr hstop)
    refine (dlog_step hpl hE hbaby hSd hD H hlt hG1).bind fun st2 h2 ↦ ?_
    rcases h2 with hpost | ⟨x, hx, hA2⟩
    · exact .done _ hpost
    refine (dlogOut_step hpl hE hbaby H hA2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨hdl, hend⟩ | ⟨nv, hdl, h3⟩
    · refine .done _ (hend.post ?_)
      rw [E2.runHint_bitDecomposeExp]
      simp only [hlt, ↓reduceIte, hx, hdl]
      rfl
    have hnv := dlog_lt hn81 hdl
    have hbits : Eventually (step1 Host.exe) (BitsOut c k s L m bits nbits nv) st3 := by
      rcases h3 with h3 | ⟨ptr, rfl, hH3⟩
      · exact .done _ h3
      · exact heap_step hpl hE hH hbaby H hH3
    refine hbits.bind fun st4 h4 ↦ ?_
    have hrun : ∀ {res : Except Fault (Mem GPow)} {bbr : Except Fault (Nat × Mem GPow)},
        bitsBase s.mem s.r.fp bits nbits = bbr →
        (match bbr with
          | .error e => Except.error e
          | .ok (bb, m') => putEach m' bb nbits (expBitOf nv)) = res →
        runHint s.mem s.r (.bitDecomposeExp value bits nbits) sid = res.map (·, s.r) := by
      intro res bbr hb hres
      rw [E2.runHint_bitDecomposeExp, hb, ← hres]
      simp only [hlt, ↓reduceIte, hx, hdl]
      rcases bbr with e | ⟨bb, m'⟩ <;> rfl
    rcases h4 with ⟨bb, x0, hbb, hS4⟩ | ⟨f, hbb, hend⟩ | hstop
    · have hle := bitsBase_ok_le hbb
      refine ((start_step hpl H.on hle hS4).bind fun st5 h5 ↦ ?_).mono
        fun st6 (h6 : EndAt c k s L m _ st6) ↦ h6.post (hrun hbb rfl)
      rcases h5 with h5 | h5
      · exact loop_run (body_step put_cell hpl hG hC hSp H.on hnv (by omega) hle) 0 st5 h5
      · exact .done _ h5
    · exact .done _ (hend.post (hrun hbb rfl))
    · exact .done _ (.inr hstop)
  · exact err_step hpl hE hbaby H h0 hpc0 hge

#guard_axioms dlog_lt
#guard_axioms hintOk_bitDecomposeExp

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
