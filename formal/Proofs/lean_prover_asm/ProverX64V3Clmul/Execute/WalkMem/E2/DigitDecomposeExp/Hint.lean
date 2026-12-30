module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Value
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): `HintOk`

`hintOk_digitDecomposeExp`: from `HintPre` at the handler's entry (`.LBB484_43`, 343), `HintPost`.
The value's cell, `in_k` and `bounded_dlog` (`value_step`), the start (`start_step`), `bits_base`
(`bits_step`), the digits' loop (`loop0_step`, `loop_run` of `body_step`), and the model
(`runHint_digitDecomposeExp`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new`, `heap_base::<Mem>` (`MemHeapBaseSpec`) and `bounded_dlog` (`Hints.DlogSpec`);
the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putEach runHint bitsBase)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt bitsBase_ok_le)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (dlog_lt)

@[expose] public section

variable [Host]

/-- **`DigitDecomposeExp`'s handler** (`RHint`'s tag `11`), given the callees' contracts. -/
theorem hintOk_digitDecomposeExp {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) (hH : MemHeapBaseSpec rt S) {Sd : Nat}
    (hSd : Sd + dlogFrame = S) (hD : DlogSpec rt Sd) : HintOk K rt S 11 := by
  have hbaby := babyBlocksPos
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨value, dst, nbits, ndigits, digitBits, start, startCell, rfl⟩ :
      ∃ value dst nbits ndigits digitBits start startCell,
        h = .digitDecomposeExp value dst nbits ndigits digitBits start startCell := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  obtain ⟨hn81, hdb64⟩ : nbits < 81 ∧ digitBits ≤ 64 := H.wf
  have hF : digitDecomposeExpFields m.dmem (hintAt hp i) value dst nbits ndigits digitBits start
    startCell := H.hint.1
  refine (value_step hpl hE hbaby hSd hD H).bind fun st1 h1 ↦ ?_
  rcases h1 with hpost | ⟨hlt, x, hx, d0, hd0, hA1⟩
  · exact .done _ hpost
  refine (start_step hpl hE hbaby hSd hD H hlt hx hd0 hA1).bind fun st2 h2 ↦ ?_
  rcases h2 with hpost | ⟨nv, sv, hdl, hsv, hsv32, hA2⟩
  · exact .done _ hpost
  have hnv := dlog_lt hn81 hdl
  refine (bits_step hpl hE hH hbaby H hA2).bind fun st3 h3 ↦ ?_
  -- The model, past `bits_base`.
  have hrun : ∀ {res : Except Fault (Mem GPow)} {bbr : Except Fault (Nat × Mem GPow)},
      bitsBase s.mem s.r.fp dst ndigits = bbr →
      (match bbr with
        | .error e => Except.error e
        | .ok (bb, m') => putEach m' bb ndigits (E2.digitOf nv sv digitBits)) = res →
      runHint s.mem s.r (.digitDecomposeExp value dst nbits ndigits digitBits start startCell)
        sid = res.map (·, s.r) := by
    intro res bbr hb hres
    rw [E2.runHint_digitDecomposeExp, hb, ← hres]
    simp only [hlt, ↓reduceIte, hx, hdl, hsv]
    rcases bbr with e | ⟨bb, m'⟩ <;> rfl
  rcases h3 with ⟨bb, x0, hbb, hA3⟩ | ⟨f, hbb, hend⟩ | hstop
  · have hle := bitsBase_ok_le hbb
    let D : Dig := ⟨x0, bb, nv, sv, ndigits, digitBits, hintAt hp i⟩
    -- The hint's `digit_bits` at every `HintInv` machine.
    have hDH : DigHint c s L m D := fun {d s1} hI ↦ by
      obtain ⟨hon, hstep, -⟩ := hI
      have hb5 : (c.env d [(hintAt hp i, 40)] [5] 0).regions[5]? = some (hintAt hp i, 40) := rfl
      have h4 := H.word_kept hstep hon hF.2.2.2.1 (by decide)
      have h1 := (WordAt.split (p := 1) (q := 3) h4).1
      rw [Nat.mod_eq_of_lt (by norm_num; omega)] at h1
      exact ⟨hon.env_wf_ro (H.ex_ok hstep hon) (fun j hj ↦ by simp at hj; subst hj; simp),
        load_of_wordAt (Env.base_eq hb5) h1, load_of_wordAt (Env.base_eq hb5) h4⟩
    refine ((loop0_step (D := D) hpl H.on hdb64 (fun hI ↦ (hDH hI).2.1) (fun hI ↦ (hDH hI).1)
      hsv32 (show ndigits < 2 ^ 32 by unfold maxCells at hle; omega) hA3).bind fun st5 h5 ↦ ?_).mono
        fun st6 (h6 : EndAt c k s L m _ st6) ↦ h6.post (hrun hbb rfl)
    rcases h5 with h5 | h5
    · exact loop_run (body_step put_cell hpl hG hC hSp H.on H.iter hDH hdb64 hnv hsv32 hle) 0 st5
        h5
    · exact .done _ h5
  · exact .done _ (hend.post (hrun hbb rfl))
  · exact .done _ (.inr hstop)

#guard_axioms hintOk_digitDecomposeExp

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
