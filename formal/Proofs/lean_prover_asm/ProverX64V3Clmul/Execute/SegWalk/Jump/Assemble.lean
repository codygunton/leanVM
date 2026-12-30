module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.ModelUses
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): the pieces composed

`jump_of_pieces`: the four pieces' contracts (`CellsSpec`, `ReadsSpec`, `RowSpec`, `TailSpec`,
`Pieces.lean`) give the handler's `Spec`, along the model: `jump_step` (the cells or
`OutOfMemory`), then `jumpRun_reads` (`readsE`, the row, `branchE`). The run `r` is the walk's
(`r.pc`, `r.fp` the frame's), the program's length is in memory (`PlanLen`), the machine's counts
leave room for the three reads (`CountsFit 3`), table `4`'s rows are below `2^32` (the reads keep
them, `readsE_rows`), the read-only data is outside the rows' blocks (the loop's `regionsRo`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan runOpS maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith (CellsOk)

public section

/-- **The reads keep the rows.** -/
theorem readsE_rows {s s3 : SegMem GPow} {ac ad af : Nat} {x : K × K × K}
    (h : readsE s ac ad af = .ok (x, s3)) : s3.seg.rows = s.seg.rows := by
  unfold readsE readK at h
  simp only [kRes_eq] at h
  rcases h1 : ProverAsm.Model.Execute.inK (s.read ac).1 with e | cv
  · simp [h1] at h
  rcases h2 : ProverAsm.Model.Execute.inK ((s.read ac).2.2.read ad).1 with e | dv
  · simp [h1, h2] at h
  rcases h3 : ProverAsm.Model.Execute.inK (((s.read ac).2.2.read ad).2.2.read af).1 with e | fv
  · simp [h1, h2, h3] at h
  simp only [h1, h2, h3, ProverAsm.Model.Execute.Except.ok_bind', Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [Arith.Reads.rows_read]

/-- **The reads use three counts.** -/
theorem readsE_uses {s s3 : SegMem GPow} {ac ad af : Nat} {x : K × K × K} (hac : ac < maxCells) (had : ad < maxCells) (haf : af < maxCells)
    (h : readsE s ac ad af = .ok (x, s3)) : ProverAsm.Model.Segments.Uses 0 3 s s3 := by
  unfold readsE readK at h
  simp only [kRes_eq] at h
  rcases h1 : ProverAsm.Model.Execute.inK (s.read ac).1 with e | cv
  · simp [h1] at h
  rcases h2 : ProverAsm.Model.Execute.inK ((s.read ac).2.2.read ad).1 with e | dv
  · simp [h1, h2] at h
  rcases h3 : ProverAsm.Model.Execute.inK (((s.read ac).2.2.read ad).2.2.read af).1 with e | fv
  · simp [h1, h2, h3] at h
  simp only [h1, h2, h3, ProverAsm.Model.Execute.Except.ok_bind', Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ((ProverAsm.Model.Segments.Uses.read s hac).trans (.read _ had)).trans (.read _ haf)

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run}
  {oc od of : Nat}

/-- **The handler's contract from its pieces'.** -/
theorem jump_of_pieces (hcs : CacheSound c.s) (hC : CellsSpec E k c oc od of) (hR : ReadsSpec E k c) (hW : RowSpec E k c)
    (hT : TailSpec E k c plan ks r) (hJ : JumpAt c oc od of) (hcnt : c.cnt < 2 ^ 32) (hpre : OpPre c) (hroom : Room E c.s 1 4) (hfr : JumpFrame c) (hplan : PlanLen c plan)
    (hpcLt : c.pc + 1 < 2 ^ 32) (hrows : c.s.seg.rows 4 < 2 ^ 32) (hfit : CountsFit 3 c.s)
    (hRo : ∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p)
    (hpc : r.pc = c.pc) (hfp : r.fp = c.fp) :
    Spec E k c plan ks r oc od of := by
  have hcl : [c.fp + oc, c.fp + od, c.fp + of] = cellsOf c := by
    unfold cellsOf; rw [hJ.1, hJ.2.1, hJ.2.2]
  have hstep := jump_step plan ks r oc od of c.s
  rw [hfp] at hstep
  refine Eventually.bindR hC fun st h ↦ ?_
  obtain ⟨dm, pcm⟩ := st
  rcases h with ⟨hpc1, hok, hD⟩ | ⟨e, he, hpc1, hno, hE⟩ | hs
  · -- the cells below `MAX_CELLS`: the reads
    dsimp only at hpc1 hD
    subst hpc1
    have hrun : runOpS (M := SegMem GPow) plan ks r (.jump oc od of) c.s =
        (readsE c.s (c.fp + oc) (c.fp + od) (c.fp + of)).bind fun p ↦
          branchE plan ks r p.1.1 p.1.2.1 p.1.2.2 (p.2.row 4) := by
      rw [hstep]
      simp only [hok.1, hok.2.1, hok.2.2, and_self, ↓reduceIte, jumpRun_reads]
    refine Eventually.bindR (hR _ _ _ dm hpre hfr hok.1 hok.2.1 hok.2.2 hroom hfit hcl hD) fun st h ↦ ?_
    rcases h with ⟨hpc2, cv, d, f, s3, hrd, hRP⟩ | ⟨hpc2, e, hrd, hE⟩ | hs
    · -- the row, then the tail
      obtain ⟨d2, pc2⟩ := st
      dsimp only at hpc2 hRP
      subst hpc2
      have hco := readsE_core hrd
      have r3 : Room E s3 1 1 := hroom.uses (k := 0) (j := 3) (readsE_uses hok.1 hok.2.1 hok.2.2 hrd)
      have hrows3 : s3.seg.rows 4 < 2 ^ 32 := by rw [readsE_rows hrd]; exact hrows
      refine Eventually.bindR (hW _ _ _ _ d2 hpre hco.1 r3 hRo hrows3 hcnt hRP) fun st h ↦ ?_
      rcases h with ⟨hpc3, hTP⟩ | hs
      · obtain ⟨d3, pc3⟩ := st
        dsimp only at hpc3 hTP
        subst hpc3
        refine (hT _ _ _ _ d3 hpre (hco.trans (SegMem.row_core s3 4)).1 (r3.uses (k := 0) (j := 0) (row_uses s3 4)) (hcs.core (hco.trans (SegMem.row_core s3 4))) hplan hpcLt hpc hfp hTP).monoR fun st h ↦ ?_
        rcases h with ⟨hpc4, r', s', hb, hN⟩ | ⟨hpc4, e, hb, hE⟩ | hs
        · exact .inl ⟨hpc4, r', s', by
            rw [hrun, hrd]
            exact hb, by
              have e : rowFs c = drowFields c.pc c.fp (ProverAsm.Model.Trace.readCountsN
                  [c.fp + oc, c.fp + od, c.fp + of] (ProverAsm.Model.Segments.segCnt c.s)) c.cnt := by
                unfold rowFs cntsOf; rw [← hcl]
              rw [← e]; exact hN⟩
        · exact .inr (.inl ⟨9580, by decide, hpc4, e, by
            rw [hrun, hrd]
            exact hb, hE⟩)
        · exact .inr (.inr hs)
      · exact .done _ (.inr (.inr hs))
    · -- a read's fault
      exact .done _ (.inr (.inl ⟨10053, by decide, hpc2, e, by rw [hrun, hrd]; rfl, hE⟩))
    · exact .done _ (.inr (.inr hs))
  · -- a cell past `MAX_CELLS`
    have he' : e ∈ errExits := by
      simp only [cellsErrExits, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    exact .done _ (.inr (.inl ⟨e, he', hpc1, .outOfMemory, by
      have hno' : ¬ (c.fp + oc < maxCells ∧ c.fp + od < maxCells ∧ c.fp + of < maxCells) := hno
      rw [hstep]
      simp only [hno', ↓reduceIte], hE⟩))
  · exact .done _ (.inr (.inr hs))

end

#guard_axioms readsE_rows
#guard_axioms readsE_uses
#guard_axioms jump_of_pieces

end ProverX64V3Clmul.Execute.SegWalk.Jump
