module

public import ProverAsm.Contract.Prove.RunRowsOf
public import ProverEnd.Replay
import LeanVM.Protocol.Extraction.Run
import Common.Generator.Generator

/-!
# The executor's loop takes the replay's steps

`replayParts_of_execute`: `ReplayParts` (`ProverAsm/Contract/Prove/RunRowsOf.lean`) of an execution that `Exec.execute` returns. Each part of the loop is a
step of the statement's run on the final memory (`Exec.step_spec`, `Exec.loop_spec`), and the replay's steps are the run's (`runSteps_eq`).
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open ProverAsm.Model.Execute (PartFacts InsOf loopParts stepSplit step_eq_split)

@[expose] public section

/-- The two statements that an instruction decodes to an operation agree. -/
theorem insOf_of_opOf {ins : LeanIsaInstruction} {op : Exec.Op} (h : Exec.OpOf ins op) : InsOf ins op := by
  cases ins <;> cases op <;> exact h

/-- **The parts of the statement's loop** from a good state, against the run's steps on a final memory that extends the loop's last state. -/
theorem loopParts_facts {prog : LeanIsaProgram} {C : Exec.Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size), Exec.OpOf (prog.instructions ⟨i, hi⟩) C.ops[i]) (n : ℕ) :
    ∀ (s sf : Exec.St) (parts : List (Exec.St × Exec.St)), s.Good → s.mem.Sound → s.fp < Exec.maxCells → s.pc ≤ C.ops.size →
      Exec.loop C n s = .ok sf → loopParts C n s = .ok parts → ∃ k, sf.steps = s.steps + k ∧
        ∀ {κ : ℕ} (img : MemoryImage κ) (M : Exec.Mem), κ ≤ 28 → (∀ c, M.used ≤ c → M.get c = none) → M.used ≤ 2 ^ κ →
          (∀ i : Fin (2 ^ κ), img i = M.peek i.val) → sf.mem ≤ M → Exec.Final M img.read →
          List.Forall₂ (fun p st ↦ PartFacts prog C (powIndex κ) img p.1 p.2 st) parts
            ((List.range k).map fun j ↦ stepOf prog ((run prog img j ⟨g ^ s.pc, g ^ s.fp⟩).getD Registers.initial)) := by
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  induction n with
  | zero =>
    intro s sf parts hs hS hfp hpc e hp
    rw [Exec.loop.eq_def] at e
    rw [loopParts.eq_def] at hp
    dsimp only at e hp
    split_ifs at e hp with hh
    · simp only [Exec.pure_ok] at e hp
      subst e hp
      exact ⟨0, rfl, fun _ _ _ _ _ _ _ _ ↦ .nil⟩
  | succ n ih =>
    intro s sf parts hs hS hfp hpc e hp
    rw [Exec.loop.eq_def] at e
    rw [loopParts.eq_def] at hp
    dsimp only at e hp
    split_ifs at e hp with hh hout
    · simp only [Exec.pure_ok] at e hp
      subst e hp
      exact ⟨0, rfl, fun _ _ _ _ _ _ _ _ ↦ .nil⟩
    rw [Exec.bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    have h1' := h1
    rw [step_eq_split] at h1
    rw [Exec.bind_ok] at hp
    obtain ⟨⟨u, v⟩, hsp, hp⟩ := hp
    rw [hsp] at h1
    obtain rfl : { v with steps := v.steps + 1 } = s1 := Except.ok.inj h1
    rw [Exec.bind_ok] at hp
    obtain ⟨rest, hrest, hp⟩ := hp
    simp only [Exec.pure_ok] at hp
    subst hp
    have hpc' : s.pc < C.ops.size := by
      have : 1 ≤ C.ops.size := hsize ▸ Nat.one_le_two_pow
      omega
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc'
    have hop : ∀ op, C.ops[s.pc]? = some op → Exec.OpOf (prog.instructions ⟨s.pc, hpc2⟩) op := by
      intro op hop
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
      exact hdec s.pc hpc2 h
    have sp := Exec.step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) hs hfp hpc' hop h1'
    obtain ⟨-, -, le1, -⟩ := Exec.loop_spec hsize hdec n _ sf sp.good (Exec.step_sound hs hS h1') sp.fp sp.pc e
    obtain ⟨k, hk, hfacts⟩ := ih _ sf rest sp.good (Exec.step_sound hs hS h1') sp.fp sp.pc e hrest
    -- the state that the instruction runs from
    have hsp' := hsp
    unfold stepSplit at hsp'
    rw [Exec.bind_ok] at hsp'
    obtain ⟨u', hu, hsp'⟩ := hsp'
    rw [Exec.mapError_ok] at hu
    have fu := Exec.hints_follows _ s u' hs hu
    have hcop : C.ops[s.pc]? = some C.ops[s.pc] := Array.getElem?_eq_getElem hpc'
    rw [hcop] at hsp'
    dsimp only at hsp'
    rw [Exec.bind_ok] at hsp'
    obtain ⟨v', hv, hsp'⟩ := hsp'
    rw [Exec.mapError_ok] at hv
    simp only [Exec.pure_ok, Prod.mk.injEq] at hsp'
    obtain ⟨eu, ev⟩ := And.intro hsp'.1.symm hsp'.2.symm
    subst eu ev
    have ov := Exec.runOp_spec fu.good (by rw [fu.fp]; exact hfp) (by rw [fu.pc]; exact hpc') (hop _ hcop) hv
    refine ⟨k + 1, by rw [hk]; show v.steps + 1 + k = _; have := sp.steps; change v.steps + 1 = _ at this; omega,
      fun {κ} img M hκ habove huM himg hM hF ↦ ?_⟩
    have hvM : v.mem ≤ M := Exec.Mem.le_trans le1 hM
    have huM' : u.mem ≤ M := Exec.Mem.le_trans ov.le hvM
    have hκ64 : κ < 64 := by omega
    have hne : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := by
      intro hr
      simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq] at hr
      refine hh ⟨?_, ?_⟩
      · rw [hsize]
        exact gpow_injOn (Exec.gpow_lt _ (lt_of_lt_of_le hpc' hsz)) (Exec.gpow_lt _ (by rw [← hsize]; omega)) hr.1
      · exact gpow_injOn (Exec.gpow_lt _ (lt_trans hfp (by unfold Exec.maxCells; norm_num)))
          (Exec.gpow_lt 0 (by norm_num)) (hr.2.trans (pow_zero g).symm)
    have hstep : LeanVM.Semantics.step prog img ⟨g ^ s.pc, g ^ s.fp⟩ = some ⟨g ^ v.pc, g ^ v.fp⟩ := by
      rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute, sp.exec M img.read hvM hF]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have read : ∀ {m : Exec.Mem}, m ≤ M → ∀ c x, m.get c = some x → ∃ h : c < 2 ^ κ, img ⟨c, h⟩ = x := fun {m} hm c x hx ↦ by
      have hx' := hm.get c x hx
      have hc : c < 2 ^ κ := by
        refine lt_of_lt_of_le (Nat.lt_of_not_le fun h ↦ ?_) huM
        rw [habove c h] at hx'
        cases hx'
      refine ⟨hc, ?_⟩
      rw [himg]
      show M.peek c = x
      rw [Exec.Mem.peek, hx']
      rfl
    have hinsAt : ProverAsm.Model.Trace.insAt prog u.pc = prog.instructions ⟨s.pc, hpc2⟩ := by
      unfold ProverAsm.Model.Trace.insAt
      rw [fu.pc, dite_eq_left hpc2]
    refine .cons ?_ ?_
    · refine ⟨?_, by rw [fu.pc]; exact hpc2, fun op ho ↦ ?_, read huM', read hvM, ?_, fun x i hx ↦ ?_, hκ⟩
      · rw [run_zero, Option.getD_some]
        unfold stepOf
        dsimp only
        rw [prog.fetch_gpow ⟨s.pc, hpc2⟩, (gLog?_spec (lt_of_le_of_lt prog.logSize_le (by unfold maxLogBytecode; norm_num)) (i := ⟨s.pc, hpc2⟩)).mpr rfl, hinsAt, fu.pc, fu.fp]
        rfl
      · rw [hinsAt]
        rw [fu.pc] at ho
        exact insOf_of_opOf (hop op ho)
      · rw [hinsAt, readIn_powIndex hκ64, ov.exec M img.read hvM hF]
        rfl
      · rw [LeanVM.Protocol.Halting.gLogIn_powIndex hκ64] at hx
        exact ((gLog?_spec hκ64).mp hx).symm
    · have h2 := hfacts img M hκ habove huM himg hM hF
      have he : ((List.range k).map fun j ↦ stepOf prog ((run prog img j ⟨g ^ v.pc, g ^ v.fp⟩).getD Registers.initial)) =
          (List.range k).map ((fun j ↦ stepOf prog ((run prog img j ⟨g ^ s.pc, g ^ s.fp⟩).getD Registers.initial)) ∘ Nat.succ) := by
        refine List.map_congr_left fun j _ ↦ ?_
        show _ = stepOf prog ((run prog img (j + 1) ⟨g ^ s.pc, g ^ s.fp⟩).getD Registers.initial)
        rw [run_succ_of_ne_final hne, hstep]
        rfl
      rwa [← he]

/-- **`ReplayParts` of an execution `Exec.execute` returns**, at the replay's steps. -/
theorem replayParts_of_execute {prog : LeanIsaProgram} {input : PublicInput} {adv : Exec.Advice} {t : Execution prog}
    (h : Exec.execute prog input adv = .ok t) (R : ProverAsm.Model.End.ReplayFacts prog input t) :
    ProverAsm.Contract.Prove.ReplayParts prog input adv t R.steps := by
  intro C sm parts hC hsm hparts
  have hval := Exec.execute_sound h
  have hstepsE : R.steps = (traceSteps t).toArray := by
    have h1 := R.replay
    rw [runSteps_eq t (κ_lt_of_valid hval), ite_eq_left hval.2] at h1
    exact (Option.some.inj h1).symm
  have hle := Exec.execute_stepCount_le h
  simp only [Exec.execute, Exec.bind_ok] at h
  obtain ⟨C', hC', h⟩ := h
  obtain rfl : C = C' := Except.ok.inj (hC.symm.trans hC')
  obtain ⟨hsize, hdec⟩ := Exec.ctx_of_spec hC
  split_ifs at h with hmf
  · simp at h
  simp only [Exec.bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [Exec.pure_ok] at h
  subst h
  rw [Exec.mapError_ok] at hmem
  obtain rfl : sm = mem := Except.ok.inj (hsm.symm.trans hmem)
  rw [Exec.exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  have hA0 : Exec.Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Exec.Mem.cellOf] at h, fun c h ↦ by simp [Exec.Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Exec.Mem.get] at h, fun c d k h ↦ by simp [Exec.Mem.cellOf] at h,
      fun c k h ↦ by simp [Exec.Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ Exec.maxCells by unfold Exec.maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  have hS1 := hA0.self.put (by unfold Exec.maxCells; norm_num) hm1
  have hS2 := hS1.put (by unfold Exec.maxCells; norm_num) hmem
  obtain ⟨le1, -, -⟩ := Exec.Mem.put_ok hA0.wf hm1
  obtain ⟨le2, -, -⟩ := Exec.Mem.put_ok hS1.wf hmem
  have hg0 : (⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ : Exec.St).Good :=
    ⟨hS2.wf, Exec.Dlog.ok_empty.grow _⟩
  obtain ⟨gs, hSf, les, -⟩ := Exec.loop_spec hsize hdec Exec.maxSteps _ s hg0 hS2 (by unfold Exec.maxCells; norm_num) (Nat.zero_le _) hloop
  have hu2 : 2 ≤ s.mem.used := le_trans (le_max_right _ _) (le_trans le1.used (le_trans le2.used les.used))
  obtain ⟨-, hcov, -, hκ28⟩ := Exec.image_log hu2 hSf.used
  have hF := Exec.final_image gs.wf hu2 hSf.used fun p hp ↦ (hSf.links p hp).1
  obtain ⟨k, hk, hfacts⟩ := loopParts_facts hsize hdec Exec.maxSteps _ s parts hg0 hS2 (by unfold Exec.maxCells; norm_num) (Nat.zero_le _) hloop hparts
  have := hfacts s.mem.image.snd s.mem hκ28 (fun c hc ↦ by
    by_contra hn
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn
    exact absurd (gs.wf.get_lt hv) (Nat.not_lt.2 hc)) hcov (fun _ ↦ rfl) (Exec.Mem.le_refl _) hF
  rw [hstepsE]
  unfold traceSteps
  have hk' : k = s.steps := by simpa using hk.symm
  have hinit : (Registers.initial : Registers K) = ⟨g ^ 0, g ^ 0⟩ := by rw [pow_zero]; rfl
  rw [hk'] at this
  show List.Forall₂ _ parts ((List.range s.steps).map _)
  rw [hinit]
  exact this

end

end ProverEnd

#guard_axioms ProverEnd.replayParts_of_execute
#guard_axioms ProverEnd.insOf_of_opOf
#guard_axioms ProverEnd.loopParts_facts
