module

public import ProverAsm.Model.Segments.MergeStep
public import ProverAsm.Model.Segments.SerialEmits

/-!
# A dispatch's rows are the serial run's

A dispatch's rows (`SegsRows`): each segment's rows (`SegRows`), from its start, in serial order,
which `finish` appends (`segments.rs:448`), before the fixups and offsets that make their counts
the serial ones.

`dispatch_rows`: a merged dispatch from a state the statement's run tracks leaves a state related to
a serial state `t` (the merge's claim, `DispatchSoundRel`), and the serial passes from the
dispatch's start to `t` push the dispatch's rows' emits, in order: each merge's step
(`mergeInv_step_rows`) gives its segment's piece, chained by `dispatchSound_of_merges_chain`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError Arms
  maxIndex StRelG MemRel)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A dispatch's rows**: from segment `c`, which starts at `s`, each segment's rows from its
start, in serial order (`segments.rs:299`, `finish`). -/
inductive SegsRows (plan : Plan) (prog : LeanIsaProgram) (p : Prediction Arg) (bs : List Nat) :
    Nat → WalkState T → List Execute.PassRow → Prop
  | done {c : Nat} {s : WalkState T} : bs.length ≤ c + 1 → SegsRows plan prog p bs c s []
  | ran {c : Nat} {s s1 : WalkState T} {g : SegOut}
      {r : Except ExecError (Bool × (WalkState T × SegOut))} {rs rest : List Execute.PassRow} :
      c + 1 < bs.length →
      Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) r →
      segOut (segMachine plan) r = some (s1, g) →
      SegRows plan prog (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) rs →
      SegsRows plan prog p bs (c + 1) s1 rest → SegsRows plan prog p bs c s (rs ++ rest)

/-- The piece of segment `c`: the serial walk through its iterations, whose passes push the
segment's rows' emits. -/
def SegPiece (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (v : WalkState T)
    (p : Prediction Arg) (n : Nat) (c : Nat) (t t' : WalkState T) : Prop :=
  Walk (execInterp plan) (p.stop (bound n (segmentCount n threads) (c + 1))) t (.ok (true, t')) ∧
    ∀ si rs, RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si →
      SegRows plan prog (p.stop (bound n (segmentCount n threads) (c + 1)))
        (segInit si p (bounds n (segmentCount n threads)) c) rs →
      WalkRows (execInterp plan) (memEmit plan prog)
        (p.stop (bound n (segmentCount n threads) (c + 1))) t (rs.map (·.emit))

/-- The chained pieces push the dispatch's rows' emits. -/
theorem segsRows_reach {plan : Plan} {prog : LeanIsaProgram} {threads : Nat} {v : WalkState T}
    {p : Prediction Arg} {n : Nat} :
    ∀ {c : Nat} {si : WalkState T} {rows : List Execute.PassRow} {tc t : WalkState T} {k : Nat},
      RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si →
      SegsRows plan prog p (bounds n (segmentCount n threads)) c si rows →
      PChain (SegPiece plan prog threads v p n) c tc t k → c + k = segmentCount n threads →
      ReachRows (execInterp plan) (memEmit plan prog) tc t (rows.map (·.emit)) := by
  intro c si rows tc t k hat hrows hch hk
  induction hrows generalizing tc k with
  | done hle =>
    rw [bounds_length] at hle
    cases hch with
    | nil => exact .refl _
    | cons => omega
  | @ran c s s1 g r rs rest hlt hw ho hrs _ ih =>
    rw [bounds_length] at hlt
    cases hch with
    | nil => omega
    | @cons _ _ t' _ k hP hch' =>
      obtain ⟨hwp, hrp⟩ := hP
      have hb : (bounds n (segmentCount n threads)).getD (c + 1) 0 =
          bound n (segmentCount n threads) (c + 1) := bounds_getD (by omega)
      rw [hb] at hrs
      have h1 := (hrp s rs hat hrs).reach hwp
      have hat' : RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
          (dispatchStart plan v p n) (c + 1) s1 :=
        hat.snoc (M := segMachine plan) (by simpa [segMachine] using hw) ho
      rw [List.map_append]
      exact h1.trans (ih hat' hch' (by omega))

variable [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx}
  {plan : Plan} {threads : Nat}

/-- **A merged dispatch's rows are the serial run's**: from a dispatch start `v` the statement's run
tracks, a merged dispatch leaves `w` related to a serial state `t` the serial run reaches from `v`
(`DispatchSoundRel`'s claim), and the serial passes from `v` to `t` push the dispatch's rows'
emits, in order. -/
theorem dispatch_rows (Ar : Arms T) (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram)
    {s v w : WalkState T} {p : Prediction Arg} {n : Nat} {σ : Exec.St}
    (hσ : StRelG names C v.1 v.2.1 σ) (hvok : v.1.SerialOk)
    (hq : prep (execDriver plan) threads s (.ready p n v))
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
      ((execDriver plan).prepare v (reach p n)) (some w))
    {rows : List Execute.PassRow}
    (hrows : SegsRows plan prog p (bounds n (segmentCount n threads)) 0
      ((execDriver plan).prepare v (reach p n)) rows) :
    ∃ t, Reaches (execInterp plan) v t ∧ WalkRel t w ∧ LawfulGPowTable.Inv w.1.g ∧
      ReachRows (execInterp plan) (memEmit plan prog) v t (rows.map (·.emit)) := by
  have hc := dispatchSound_of_merges_chain (D := execDriver (T := T) plan) (M := segMachine plan)
    (threads := threads)
    (R := fun v w t ↦ ∀ σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      WalkRel t w ∧ LawfulGPowTable.Inv w.1.g)
    (fun v ↦ (∃ σ, StRelG names C v.1 v.2.1 σ) ∧ v.1.SerialOk) (MergeInvG plan threads)
    (fun v p n _ c t t' ↦ SegPiece plan prog threads v p n c t t')
    (fun _ _ _ _ _ _ ⟨⟨σ, hσ⟩, hc⟩ hq hr ↦
      ⟨mergeInv_start hq hr fun _ hx ↦ MemRel.linked_of_self hσ.1.mem hx,
        ⟨σ.mem, hσ.1.mem⟩, fun _ _ h ↦ ⟨h, rfl⟩, hσ.2, hc.1, hc.2.1, hc.2.2, le_rfl,
        prep_pc hq, rfl⟩)
    (fun v p n gs c m t g m' ⟨⟨σ, hσ⟩, hc⟩ hi hg hm ↦ by
      obtain ⟨t', hw, hi', hr⟩ := mergeInv_step_rows Ar hsz hσ hc hi hg hm
      rw [execDriver_toInterp] at hw
      exact ⟨t', by rw [execDriver_toInterp]; exact hw, hi', hw, hr prog⟩)
    (fun _ _ _ _ _ _ _ hi σ hσ _ ↦ (mergeInv_fin hi.1).imp_right fun h ↦ h hσ.2)
  obtain ⟨s', gs, t, -, hlen, hr, hR, hch⟩ := hc s p n v w ⟨⟨σ, hσ⟩, hvok⟩ hq hd
  obtain ⟨hwr, hg⟩ := hR σ hσ hvok
  refine ⟨t, by rw [← execDriver_toInterp]; exact hr, hwr, hg, ?_⟩
  exact segsRows_reach .here hrows hch (by omega)

end

end ProverAsm.Model.Segments
