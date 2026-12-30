module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Assemble
public import ProverX64V3Clmul.Execute.SegWalk.Set.Exit
public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpRowOf
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Plan
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Set` handler (x86-64): the loop's obligation

`set_ok`: op `2` (`Set`) meets `Loop.OpOk`, given the handler's callees' contracts (`Callees`) on
the callees' stack below the walk's frame. From the loop's `OpPre` and `OpModel`, the handler's
precondition (`OpPre.toOp`), its op's fields (`LoopKit.opAt_set`), the frame's `RawVec` words
(`ArithFrame`, the loop's fixed locals), room for one bump (`CountsFit 1`, from `OpModel.fit`), the
next pc and table `2`'s rows below `2^32` (`OpModel`); then the handler's contract (`set_spec`),
lifted by `op_post` with the error exit's `exit_10452`. The model: `runOpS` of the op is
`setMem`'s (`set_step`), which records one row and drains the pending counts (`setMem_rows`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Arith (ArithFrame)
open ProverX64V3Clmul.Execute.WalkMem (opTag)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

public section

/-- **`SET`'s machine records one row** (table `2`'s) and drains the pending counts. -/
theorem setMem_rows (s : SegMem GPow) (c : Nat) (k : E) :
    (∀ t, (setMem s c k).seg.rows t ≤ s.seg.rows t + 1) ∧ (setMem s c k).seg.pending = #[] ∧
      (setMem s c k).seg.nbump = 0 := by
  rw [setMem_eq]
  refine ⟨fun t ↦ ?_, rfl, rfl⟩
  simp only [SegMem.row, ProverAsm.Model.Segments.setAt, RowKit.bump_rows,
    SegMem.put_rows]
  by_cases ht : t = 2
  · subst ht
    simp
  · simp [ht]

/-- **The cell `SET`'s emit names.** -/
theorem set_cells {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram}
    {ks ks' : Array LeanVM.Semantics.KeccakState} {r r' : ProverAsm.Model.Execute.Run} {o : Nat}
    {v : E} {mem mem' : SegMem GPow} {e : ProverAsm.Model.Trace.Emit} (ho : r.fp + o < maxCells)
    (h : ProverAsm.Model.Execute.runOpE plan prog ks r (.set o v) mem =
      .ok (((r', ks'), e), mem')) : e.cells = [r.fp + o] := by
  simp only [ProverAsm.Model.Execute.runOpE, Arith.cellAt_ok ho] at h
  cases h
  rfl

variable [Host] {ρ : RunCfg}

/-- **`Set` from the loop**: at the handler's entry (directive 4650) in the loop's `OpPre` for
`.set o v`, the op's state `OpModel`, the handler's callees' contracts on the callees' stack:
`OpPost`. -/
theorem set_post (hR : ρ.Ok) (hF : ρ.Full) {k : Nat} (hpl : Placed code k) {c : Ctx} {s : LS} {o : Nat} {v : E}
    {m : MachineData} (hC : Callees ρ c.rt c.hS) (hI : LoopIn ρ c s m) (hroom : Room ρ s.mem 6 64) (P : Loop.OpPre c s (.set o v) m)
    (M : OpModel s) :
    Eventually ρ.tr (OpPost ρ c k s (.set o v) m) ⟨m, Host.addrOf (k + 4650)⟩ := by
  have h := P.on
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hS0 : SetAt (c.opc s m) o v := by
    obtain ⟨ho, h0, h1, h2⟩ := c.LK.opAt_set _ _ _ _ P.opBytes.2
    exact ⟨ho.2, h0.2, h1.2, h2.2⟩
  have hfr : ArithFrame (c.opc s m) :=
    ⟨h.slot (w := (176, 8, (c.sa + 48#64).toNat)) (by simp [slotWords]),
      h.slot (w := (488, 8, (c.sa + 24#64).toNat)) (by simp [slotWords]),
      h.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords])⟩
  have hrows : s.mem.seg.rows 2 < 2 ^ 32 :=
    lt_of_le_of_lt (M.rows _) (lt_trans M.lim (by decide))
  have hfit : CountsFit 1 s.mem := fun x ↦ by
    have := M.fit x
    omega
  refine (set_spec hpl hR hF (hI.octx hroom _ _) hC (P.toOp M) (hroom.mono (by decide) (by decide)) hS0 hfr hfit M.pcNext hrows M.cnt_lt).bindR fun st hst ↦
    op_post (fw := fw (c.opc s m)) (exits := [10452]) (sc := []) hR hI P
      (fun p hw hk ↦ frameW_free (by decide) hnw hw hk) (by decide)
      (fun e he ↦ by rw [List.mem_singleton.1 he]; exact exit_10452 hR hpl) (by decide) ?_
  rcases hst with ⟨hpc, hlt, hN⟩ | ⟨hpc, hge, hE⟩ | hs
  · have hlt' : s.r.fp + o < maxCells := hlt
    obtain ⟨hr, hp, hn⟩ := setMem_rows s.mem (s.r.fp + o) v
    exact .inl ⟨hpc, { s.r with pc := s.r.pc + 1 }, setMem s.mem (s.r.fp + o) v, _, _,
      by simp only [set_step, hlt', ↓reduceIte], hN,
      opFields_of (by have := M.pcNext; omega) (lt_of_wordAt4 (P.toOp M).opLocals.fp32)
        (fun _ _ ↦ set_cells hlt') (fun ins hi ↦ by
          cases ins <;> first | exact ⟨rfl, rfl⟩ | exact False.elim hi) (by decide),
      ⟨rfl, rfl, rfl, rfl⟩, M.pcNext, hr, hp, hn⟩
  · have hge' : ¬ s.r.fp + o < maxCells := by
      have : maxCells ≤ s.r.fp + o := hge
      omega
    exact .inr (.inl ⟨10452, List.mem_singleton_self _, hpc, .outOfMemory, _,
      by simp only [set_step, hge', ↓reduceIte], hE⟩)
  · exact .inr (.inr hs)

/-- **`Set` meets the loop's obligation** (`OpOk`, op `2`), given the handler's callees'
contracts (`Callees`) on the callees' stack below the walk's frame and its return slot. -/
theorem set_ok {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hR : ρ.Ok) (hF : ρ.Full) (hC : Callees ρ rt (S - (walkFrame + 8))) : OpOk ρ K LK rt S 2 := by
  intro k hpl c s op m hIs htag P M hI hroom _
  obtain ⟨-, -, hrt, hS⟩ := hIs
  have hC' : Callees ρ c.rt c.hS := by
    subst hrt hS
    exact hC
  obtain ⟨o, v, rfl⟩ : ∃ o v, op = .set o v := by
    cases op with
    | set o v => exact ⟨o, v, rfl⟩
    | _ => simp only [opTag] at htag; omega
  exact set_post hR hF hpl hC' hI hroom P M

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Set.setMem_rows
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Set.set_ok

end ProverX64V3Clmul.Execute.SegWalk.Set
