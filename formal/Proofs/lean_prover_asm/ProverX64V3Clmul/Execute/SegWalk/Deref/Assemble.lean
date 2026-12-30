module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Emit
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the pieces composed

`deref_of_pieces`: the five pieces' contracts (`ReadSpec`, `A2Spec`, `A3Spec`, `WriteSpec`,
`BumpsSpec`, `Pieces.lean`) give the handler's `Spec`, along the model's `deref_read` (`readE`,
`a2Res` of the first `g_log_below`, then `tailM_seg`: `cellAt fp o3`, `writeOf`, `bumpsRow`). The
run `r` is the walk's (`r.pc`, `r.fp` the frame's).

The kernel trap: the composition chains the model on `SegMem GPow`, where a definitional check that
reaches a `match` on `g_log_below`'s result makes the kernel evaluate `SegMem.gLogBelow` (out of
memory: this module's first version, a `simp` reducing `fun x ↦ …` at the read's triple beside
`a2Res (….gLogBelow …)`, died at 6 GB). The rule here and in every later module that chains pieces
on `SegMem`: only `rw` with named lemmas proved over `[Machine M]` and instantiated through the
instance's field lemmas (`deref_read`, `contM_seg`, `tailM_seg`, `ok_bind'`, `error_bind'`); no
`simp`, no `rfl` and no definitional step across `SegMem` terms.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan runOpS maxCells)
open ProverAsm.Model.Execute.Except (ok_bind' error_bind')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run}
  {o1 o2 o3 : Nat} {mode : DerefMode}

/-- **The handler's contract from its pieces'.** -/
theorem deref_of_pieces (hRd : ReadSpec E k c o1 o2 o3 mode) (hA : A2Spec E k c) (h3 : A3Spec E k c)
    (hW : WriteSpec E k c) (hB : BumpsSpec E k c) (hpre : OpPre c) (hfr : DerefFrame c)
    (hat : DerefAt c o1 o2 o3 mode) (hfit : CountsFit 3 c.s)
    (hpcLt2 : c.pc + 2 < 2 ^ 32)
    (hrows : c.s.seg.rows 3 < 2 ^ 32) (hcnt : c.cnt < 2 ^ 32) (hpc : r.pc = c.pc) (hfp : r.fp = c.fp)
    (hroom : Room E c.s 6 64) :
    Spec E k c plan ks r o1 o2 o3 mode := by
  have hstep := deref_read plan ks r o1 o2 o3 mode c.s
  rw [hfp] at hstep
  refine Eventually.bindR (hRd hpre hfr hat hfit) fun st h ↦ ?_
  obtain ⟨d1, pc1⟩ := st
  rcases h with ⟨hpc1, pAddr, p, s1, hrd, hA2⟩ | ⟨e, he, hpc1, f, hrd, hE⟩ | hs
  · -- the read done: `a2`
    dsimp only at hpc1 hA2
    subst hpc1
    have hr1 : Room E s1 6 63 := hroom.uses (n := 6) (k := 0) (r := 63) (j := 1) (readE_uses hrd)
    -- the model after the read
    have hrun : runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) c.s =
        (a2Res (s1.gLogBelow pAddr maxCells) pAddr o2 p).bind (tailM ks r o3 mode) := by
      rw [hstep, hrd, ok_bind', contM_seg]
    refine Eventually.bindR (hA _ _ _ _ _ _ d1 hA2 (hr1.mono (by decide) (by decide))) fun st h ↦ ?_
    obtain ⟨d2, pc2⟩ := st
    rcases h with ⟨hpc2, a2, s2, ha2, hA3⟩ | ⟨hpc2, f, ha2, hE⟩ | hs
    · -- `a2` done: `a3`
      dsimp only at hpc2 hA3
      subst hpc2
      have hr2 : Room E s2 6 63 := hr1.same (a2Res_uses ha2)
      have hrun2 : runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) c.s =
          (ProverAsm.Model.Execute.cellAt c.fp o3).bind fun a3 ↦
            .ok (({ r with pc := r.pc + 1 }, ks),
              bumpsRow (writeOf mode c.pc c.fp s2 a2 a3) a2 a3) := by
        rw [hrun, ha2, ok_bind', tailM_seg, hfp, hpc]
      refine Eventually.bindR (h3 _ _ _ _ d2 hA3 (hr2.mono (by decide) (by decide))) fun st h ↦ ?_
      obtain ⟨d3, pc3⟩ := st
      rcases h with ⟨hpc3, a3, ha3, hWP⟩ | ⟨hpc3, ha3, hE⟩ | hs
      · -- `a3` below `MAX_CELLS`: the write, then the bumps
        dsimp only at hpc3 hWP
        subst hpc3
        refine Eventually.bindR (hW hpcLt2 _ _ _ _ d3 hWP (hr2.mono (by decide) (by decide))) fun st h ↦ ?_
        rcases h with ⟨hpc4, hBP⟩ | hs
        · obtain ⟨d4, pc4⟩ := st
          dsimp only at hpc4 hBP
          subst hpc4
          refine (hB hpre (Nat.lt_of_succ_lt hpcLt2) hrows hcnt hfit _ _ _ d4 hBP
            ((hr2.uses (n := 5) (k := 1) (r := 61) (j := 2) (writeOf_uses _ mode _ _ hWP.a2Lt hWP.a3Lt)).mono (by decide) (by decide))).monoR fun st h ↦ ?_
          rcases h with ⟨hpc5, hN⟩ | hs
          · refine .inl ⟨hpc5, { r with pc := r.pc + 1 },
              bumpsRow (writeOf mode c.pc c.fp s2 a2 a3) a2 a3, a2, by rw [hrun2, ha3, ok_bind'], ?_,
              fun prog e he ↦ by
                rw [← hfp] at hrd ⊢
                exact deref_emit hrd ha2 he⟩
            -- the run's projections (`Run`, not the machine)
            show OpNext c (fw c) _ (r.pc + 1) r.fp _ _ st.data
            rw [hpc, hfp]
            have ha3' : a3 = c.fp + o3 := by
              unfold ProverAsm.Model.Execute.cellAt ProverAsm.Model.Execute.runAt at ha3
              split at ha3
              · exact (Except.ok.inj ha3).symm
              · cases ha3
            rw [deref_counts (fp := c.fp) (o1 := o1) (by rw [hat.2.1]) hrd ha2, hat.2.1, ha3'] at hN
            rw [ha3']
            exact hN
          · exact .inr (.inr hs)
        · exact .done _ (.inr (.inr hs))
      · -- `a3` past `MAX_CELLS`
        exact .done _ (.inr (.inl ⟨9884, by decide, hpc3, .outOfMemory, by
          rw [hrun2, ha3, error_bind'], hE⟩))
      · exact .done _ (.inr (.inr hs))
    · -- `a2`'s `WildPointer`
      exact .done _ (.inr (.inl ⟨9580, by decide, hpc2, f, by
        rw [hrun, ha2, error_bind'], hE⟩))
    · exact .done _ (.inr (.inr hs))
  · -- the read's fault
    have he' : e ∈ errExits := by
      simp only [readErrExits, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    exact .done _ (.inr (.inl ⟨e, he', hpc1, f, by
      rw [hstep, hrd, error_bind'], hE⟩))
  · exact .done _ (.inr (.inr hs))

end

#guard_axioms deref_of_pieces

end ProverX64V3Clmul.Execute.SegWalk.Deref
