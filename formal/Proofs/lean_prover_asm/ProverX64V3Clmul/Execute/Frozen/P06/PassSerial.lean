module

public import ProverAsm.Model.Segments.Stale.Runs
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.SegPasses
public import ProverAsm.Contract.Prove.SegSerial
public import ProverX64V3Clmul.Execute.ExecOnce.SerialWalk
public import ProverX64V3Clmul.Execute.WalkMem.WalkRecord
import ProverAsm.Heavy

/-!
# The serial walk halts from the state of each pass

**`passHead_halts`**: where the serial walk from the start of a run halts, it halts from the model's state at each pass of `segments::run`, also after merged dispatches. **`walk_ok_pass`**: so the model's walk gives no error from a state that a pass
reaches, to any stop. It follows the induction of `Stale.loops_halts`.

**`steps_at_walk`**: at each call of `walk::<Mem>` from such a state, the steps before the call are of the program's instructions.
-/

namespace Frozen.P06

open LeanVM.Prover LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan ExecError maxIndex)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments ProverAsm.Model.Segments.Stale
open ProverX64V3Clmul.Execute.SegRun.Top (PassHead)

section
variable {plan : Plan} {s t u v : WalkState GPow} (hsz : plan.prog.size + 1 < maxIndex) (prog : LeanIsaProgram)

include hsz prog

omit hsz in
/-- The rows of a merged dispatch, made serial. -/
private theorem segsCountRows_exist {p : Prediction Arg} {bs : List Nat} {segs c : Nat} {si s' : WalkState GPow} {gs : List SegOut} (h : RunSegs (segMachine plan) p bs c si (some (s', gs))) :
    ∀ (m m2 : WalkState GPow) (acc : Nat → Nat), mergeAll (segMachine plan) p bs segs c m gs = some m2 → ∃ rows, SegsCountRows plan prog p bs segs c si m acc rows := by
  generalize hx : (some (s', gs) : Option (WalkState GPow × List SegOut)) = x at h
  induction h generalizing s' gs with
  | done hle => exact fun _ _ _ _ ↦ ⟨_, .done hle⟩
  | failed => cases hx
  | @ran c si s1 g r rest hlt hw ho _ ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    intro m m2 acc hm
    unfold mergeAll at hm
    cases hg : (segMachine plan).merge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with
    | none => rw [hg] at hm; cases hm
    | some m1 =>
      rw [hg] at hm
      obtain ⟨rows, hrows⟩ := ih rfl m1 m2 (fun i ↦ acc i + g.1.bytecodeCount i) hm
      obtain ⟨rs, hrs⟩ := Walk.rows (segPassRow plan prog) hw
      exact ⟨_, .ran hlt hw ho hrs hg hrows⟩

/-- **A merged dispatch leaves a state alike one that the serial walk reaches.** -/
private theorem dispatch_alike {threads n : Nat} {p : Prediction Arg} {v w : WalkState GPow} (C : Exec.Ctx) (hv : Good v.1) (hg : v.1.g.Inv) (hrun : RunOk v.2.1)
    (hq : DispatchReady plan threads p n v) (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) ((execDriver plan).prepare v (reach p n)) (some w)) :
    ∃ t, Reaches (execInterp plan) v t ∧ Alike t w := by
  have hd0 := hd
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hrs =>
    cases hm : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) ((bounds n (segmentCount n threads)).length - 1) 0 s' gs with
    | none => rw [hm] at hx; cases hx
    | some m2 =>
      rw [bounds_length, Nat.add_sub_cancel] at hm
      obtain ⟨rows, hrows⟩ := segsCountRows_exist prog hrs _ _ (fun _ ↦ 0) hm
      obtain ⟨t, h1, h2, h3⟩ := dispatch_stale hsz prog C hv hg hrun hq hd0 hrs hrows
      exact ⟨t, h1.reaches, h2, h3.symm⟩

/-- **What a pass keeps**: the facts of the start, and that the serial walk halts from there. -/
private def Halts (plan : Plan) (s : WalkState GPow) : Prop := Good s.1 ∧ s.1.g.Inv ∧ RunOk s.2.1 ∧ ∃ y, Walk (execInterp plan) .never s (.ok (false, y))

omit prog in
private theorem Halts.reach (h : Halts plan s) (hr : Reaches (execInterp plan) s u) : Halts plan u :=
  let ⟨h1, h2, h3, y, h4⟩ := h
  ⟨reaches_good hr h1, (reaches_table hsz hr h2 h3).1, (reaches_table hsz hr h2 h3).2, y, Reaches.never hr h4⟩

private theorem Halts.pass (C : Exec.Ctx) {threads n : Nat} {x0 : WalkState GPow} (h : Halts plan x0) (hn : PassHead plan threads x0 n s) : Halts plan s := by
  induction hn with
  | first => exact h
  | next _ hw hb ih =>
    obtain ⟨q, hq, ho⟩ := hb
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    rcases q with o | ⟨p, n, v⟩
    · cases ho
      exact ih.reach hsz (Reaches.trans hw.reaches hq')
    · obtain ⟨d, hd, ho⟩ := ho
      cases d with
      | none => cases ho
      | some w =>
        cases ho
        obtain ⟨a, b, c, y, d⟩ := ih.reach hsz (Reaches.trans hw.reaches hq')
        obtain ⟨t, h4, h5⟩ := dispatch_alike hsz prog C a b c (ready_of_prep hq) hd
        obtain ⟨-, -, c', y', d'⟩ := Halts.reach hsz ⟨a, b, c, y, d⟩ h4
        exact ⟨h5.1.goodN, h5.1.tableN, h5.symm.runOk c', h5.symm.halts hsz prog c' d'⟩

/-- **No pass counts an instruction past the plan's**: the state after a merged dispatch has the run of one that the serial walk reaches. -/
private theorem counts_pass (C : Exec.Ctx) {threads n : Nat} {x0 : WalkState GPow} (hpos : 0 < plan.prog.size) (h : Halts plan x0) (h0 : ∀ i, plan.prog.size ≤ i → x0.2.1.bytecodeCount i = 0)
    (hn : PassHead plan threads x0 n s) : ∀ i, plan.prog.size ≤ i → s.2.1.bytecodeCount i = 0 := by
  induction hn with
  | first => exact h0
  | next hb0 hw hb ih =>
    obtain ⟨q, hq, ho⟩ := hb
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    rcases q with o | ⟨p, n, v⟩
    · cases ho
      exact ProverAsm.Model.Execute.counts_reached hpos (Reaches.trans hw.reaches hq') ih
    · obtain ⟨d, hd, ho⟩ := ho
      cases d with
      | none => cases ho
      | some w =>
        cases ho
        have hr := Reaches.trans hw.reaches hq'
        obtain ⟨a, b, c, -⟩ := (Halts.pass hsz prog C h hb0).reach hsz hr
        obtain ⟨t, h4, h5⟩ := dispatch_alike hsz prog C a b c (ready_of_prep hq) hd
        have h6 := ProverAsm.Model.Execute.counts_reached hpos h4 (ProverAsm.Model.Execute.counts_reached hpos hr ih)
        rwa [h5.2] at h6

end

public section

open ProverAsm.Contract.Prove (SerialRun onePlan)
open ProverX64V3Clmul.Execute.ExecOnce (firstState seedState seedState_start)

/-- A stop of the executor as the segments' model writes it. -/
private theorem toExecStop_surj : ∀ stop : ProverAsm.Model.Execute.Stop, ∃ s, toExecStop s = stop
  | .never => ⟨.never, rfl⟩
  | .first => ⟨.first, rfl⟩
  | .at pc q n => ⟨.at pc q n, rfl⟩

variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y s z : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {threads n : Nat}

/-- What the walk's theorems need of the start. -/
private theorem start_facts (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m1 y es) :
    (onePlan program).prog.size + 1 < maxIndex ∧ Good m1 ∧ m1.g.Inv ∧ RunOk (run0 (onePlan program)) ∧ Nonempty Exec.Ctx := by
  have h1 := (ProverAsm.Contract.Prove.prog_size hv hsp).2.2
  obtain ⟨hG, hI, hR⟩ := start_good h1 h.frame h.start
  refine ⟨?_, hG, hI, hR, ?_⟩
  · have h2 : maxIndex = 2 ^ 30 := rfl
    omega
  · obtain ⟨hgood, henc, -⟩ := hsp.context hv
    obtain ⟨C, -⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
    exact ⟨C⟩

/-- **The serial walk halts from the state of each pass**, on a valid input whose serial run halts. -/
theorem passHead_halts (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m1 y es)
    (hn : PassHead (onePlan program) threads (firstState x program) n s) : ∃ y', Walk (execInterp (onePlan program)) .never s (.ok (false, y')) := by
  obtain ⟨hsz, hG, hI, hR, ⟨C⟩⟩ := start_facts hv hsp h
  rw [firstState, seedState_start h.start] at hn
  exact (Halts.pass hsz x.prog C ⟨hG, hI, hR, y, h.walk⟩ hn).2.2.2

/-- **The model's walk gives no error** from a state that a pass reaches, to any stop. -/
theorem walk_ok_pass (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m1 y es)
    (hn : PassHead (onePlan program) threads (firstState x program) n s) (hr : Reaches (execInterp (onePlan program)) s z) (stop : ProverAsm.Model.Execute.Stop) :
    ∃ b m r ks, ProverAsm.Model.Execute.walk (onePlan program) stop z.2.2 z.1 z.2.1 = .ok (b, m, r, ks) := by
  obtain ⟨y', hy⟩ := passHead_halts hv hsp h hn
  rcases hw : ProverAsm.Model.Execute.walk (onePlan program) stop z.2.2 z.1 z.2.1 with e | ⟨b, m, r, ks⟩
  · obtain ⟨st, rfl⟩ := toExecStop_surj stop
    have h1 := walk_walk (onePlan program) st _ z.2.2 z.1 z.2.1 le_rfl
    rw [hw] at h1
    have h1 : Walk (execInterp (onePlan program)) st z (.error e) := h1
    exact nomatch (Reaches.never hr hy).det h1.never_of_error
  · exact ⟨b, m, r, ks, rfl⟩

open NativeRustcX64 in
/-- **The steps before a call of `walk::<Mem>` are of the program's instructions**: at each call in `execute_once` and `segments::run`, from a state `z` that the serial interpreter reaches
from the head `s` of a pass. It is the premise of `RowEmission` on the steps. -/
theorem steps_at_walk [Host] (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m1 y es)
    (hn : PassHead (onePlan program) threads (firstState x program) n s) (hr : Reaches (execInterp (onePlan program)) s z)
    {K : ProverX64V3Clmul.Execute.WalkMem.MemWalkKit} {rt : ProverAsm.Runtime.Runtime} {S : Nat} {σ : ProverAsm.Runtime.RtState} {es' : List ProverAsm.Model.Trace.Emit}
    {stop : ProverAsm.Model.Execute.Stop} {bl : List ProverAsm.Statement.TranscriptTier.Region} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {m : MachineData}
    (hm : ProverX64V3Clmul.Execute.WalkMem.WalkMemPre K rt S σ (onePlan program) x.prog z es' stop bl tb m) : ∀ e ∈ es', e.pc.toNat < (onePlan program).prog.size := by
  have hpos : 0 < (onePlan program).prog.size := by
    obtain ⟨h1, h2, -⟩ := ProverAsm.Contract.Prove.prog_size hv hsp
    rw [h1, h2]
    exact Nat.pow_pos (by decide)
  obtain ⟨hsz, hG, hI, hR, ⟨C⟩⟩ := start_facts hv hsp h
  rw [firstState, seedState_start h.start] at hn
  exact ProverAsm.Model.Execute.steps_counted hm.cnts.2
    (ProverAsm.Model.Execute.counts_reached hpos hr (counts_pass hsz x.prog C hpos ⟨hG, hI, hR, y, h.walk⟩ (fun _ _ ↦ rfl) hn))

end

end Frozen.P06

#guard_axioms Frozen.P06.passHead_halts
#guard_axioms Frozen.P06.walk_ok_pass
#guard_axioms Frozen.P06.steps_at_walk
