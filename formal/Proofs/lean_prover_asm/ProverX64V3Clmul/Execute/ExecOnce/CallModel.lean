module

public import ProverX64V3Clmul.Execute.ExecOnce.CallObjs
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.PartsShared
import ProverX64V3Clmul.Execute.ExecOnce.Loop2
import ProverAsm.Heavy

/-!
# The plan's model at 1229 (x86-64)

The loop's data `planPCx` numbers the parts of `Plan::new`'s lists, so its model `modelAt` at the end is the fold of
`planNew` (`modelAt_plan`). From it, for the plan `planNew cp wit` of a compiled program with `cp`'s hints `hs`:

- `streams_call`: the run's first streams are the plan's (`CallRest.streamsLen`);
- `marks_call`: each mark names a stream long enough for a loop (`CallRest.marks`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)
open LeanVM.Parameters (E)

public section

variable [Kraken.Labels] {c : Call} {nc : Nat} {hs : List (Nat × List RHint)}
  {wit : List (String × List (List E))} {g : Nat → BitVec 64} {Es : List Region} {F : DataMem → Prop}
  {ph : Nat → PartHdr} {pn : Nat → Nat → BitVec 64} {hp : BitVec 64} {cp : Compiled}

/-- `planNew`'s fold over the parts. -/
@[expose] def planFold (cp : Compiled) (wit : List (String × List (List E))) : RenState :=
  ((chunks (cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0)).2.1).map fun run ↦
    numberTask (run.flatMap (·.1))).foldl (renumberStep wit) ([], [], [], [], false)

omit [Kraken.Labels] in
/-- The plan's streams are the fold's. -/
theorem planNew_streams : (planNew cp wit).1.streams = (planFold cp wit).2.1.toArray := rfl

/-- **The loop's model at the end is `planNew`'s fold.** -/
theorem modelAt_plan (hn : cp.prog.size = nc) (hh : cp.hints = hs) :
    modelAt (planPCx c nc hs wit g Es F ph pn hp) (eoTasks hs) = planFold cp wit := by
  subst hn hh
  have hl : (eoLists cp.prog.size cp.hints).length = cp.hints.length := hmFold_len (Nat.le_refl _)
  have he : (cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0)).2.1 = eoLists cp.prog.size cp.hints := by
    unfold eoLists
    rw [hmFold_full]
  unfold modelAt planFold
  rw [he, chunks, List.map_map, List.foldl_map, hl]
  rfl

/-- **The run's first streams are the plan's.** -/
theorem streams_call (hn : cp.prog.size = nc) (hh : cp.hints = hs) (mf : Nat) :
    (startRun (planPCx c nc hs wit g Es F ph pn hp) mf).streams = (planNew cp wit).1.streams := by
  rw [planNew_streams, ← modelAt_plan (c := c) (g := g) (Es := Es) (F := F) (ph := ph) (pn := pn) (hp := hp) hn hh]
  rfl

omit [Kraken.Labels] in
/-- Each mark of the plan names a stream that may be a loop. -/
theorem planNew_mark {pc st : Nat} {l : HintList} (hl : (planNew cp wit).1.lists pc = some l)
    (hm : l.mark = some st) :
    ProverAsm.Model.Execute.mayBeLoop (((planFold cp wit).2.1.getD st ⟨none, 0⟩).len) = true := by
  have hl' : (match (cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0)).1[pc]? with
      | some (j + 1) => (cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0)).2.1[j]?.map fun l ↦
          (⟨l.1.zip (((planFold cp wit).2.2.2.1.drop l.2).take l.1.length),
            (((planFold cp wit).2.2.2.1.drop l.2).take l.1.length).find? fun s ↦
              s != noMark && (planFold cp wit).2.2.1.getD s 0 == 1 &&
                ProverAsm.Model.Execute.mayBeLoop (((planFold cp wit).2.1.getD s ⟨none, 0⟩).len)⟩ : HintList)
      | _ => none) = some l := hl
  split at hl'
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hl'
    have h := List.find?_some hm
    simp only [Bool.and_eq_true] at h
    exact h.2
  · cases hl'

omit [Kraken.Labels] in
/-- The two tests of a stream's length are one. -/
theorem mayBeLoop_eq (n : Nat) : ProverAsm.Model.Segments.mayBeLoop n = ProverAsm.Model.Execute.mayBeLoop n := by
  unfold ProverAsm.Model.Segments.mayBeLoop ProverAsm.Model.Execute.mayBeLoop
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  exact Iff.rfl

/-- **`CallRest.marks`**: a marked stream is long enough at the call. -/
theorem marks_call (hn : cp.prog.size = nc) (hh : cp.hints = hs) {mf : Nat} {v0 v1 : E} :
    ∀ pc l st, (planNew cp wit).1.lists pc = some l → l.mark = some st →
      ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen
        (callState (planPCx c nc hs wit g Es F ph pn hp) mf nc v0 v1) st) = true := by
  intro pc l st hl hm
  have h := planNew_mark hl hm
  have hs' : (callState (planPCx c nc hs wit g Es F ph pn hp) mf nc v0 v1).2.1.streams =
      (planFold cp wit).2.1.toArray := (streams_call hn hh mf).trans planNew_streams
  rw [mayBeLoop_eq]
  unfold ProverAsm.Model.Segments.streamLen
  rw [hs', List.getElem?_toArray]
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : (planFold cp wit).2.1[st]? with
  | none =>
    rw [hx] at h
    exact h
  | some s =>
    rw [hx] at h
    obtain ⟨e, p⟩ := s
    cases e with
    | none => exact h
    | some e => exact h

#guard_axioms modelAt_plan
#guard_axioms streams_call
#guard_axioms marks_call

end

end ProverX64V3Clmul.Execute.ExecOnce
