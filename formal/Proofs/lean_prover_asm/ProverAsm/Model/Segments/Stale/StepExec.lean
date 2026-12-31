module

public import ProverAsm.Model.Segments.Stale.KeccakExec
public import ProverAsm.Model.Segments.Stale.Table
import all ProverAsm.Model.Segments.Stale.Table
import ProverAsm.Model.Execute.Arms
import LeanVM.Semantics.Lemmas
import Common.Generator.Generator
import ProverAsm.Heavy

/-!
# A piece of the serial walk is a run of the ISA on the last memory

- `OpMatch ins op`: the machine's instruction `op` is the ISA's `ins`;
- `step_exec`: a pass of the walk is a step of the ISA on each last memory after it, hints and unwritten reads or not;
- **`reaches_run`**: so a serial piece is a run of the ISA, with its number of steps.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Plan Run Op RHint WalkState OpRel Preserves GPowTable LawfulGPowTable maxCells maxIndex runOp walkHead walkStep hintStep)

@[expose] public section

/-- The machine's instruction `op` is the ISA's `ins`. -/
def OpMatch (ins : LeanIsaInstruction) (op : Op) : Prop := ∃ op', OpRel op op' ∧ Exec.OpOf ins op'

end

section Op

variable {T : Type} [GPowTable T] [LawfulGPowTable T] {plan : Plan} {ks ks' : Array KeccakState} {m m' : Mem T} {r r' : Run} {ins : LeanIsaInstruction} {op : Op}

/-- **An instruction that succeeds is the ISA's step on each last memory.** -/
theorem runOp_exec (hsz : plan.prog.size ≤ maxIndex) (hm : Good m) (hI : LawfulGPowTable.Inv m.g) (hpc : r.pc + 2 < maxIndex) (hfp : r.fp < maxIndex) (hop : OpMatch ins op)
    (h : runOp plan ks m r op = .ok (m', r', ks')) : OpExec ins m m' r r' := by
  obtain ⟨op', h1, h2⟩ := hop
  cases h1 with
  | xor a b c =>
    cases ins <;> simp only [Exec.OpOf] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨p, h1, h⟩ := Exec.bind_ok.1 (show (Execute.runArith true m r a b c >>= fun p ↦ pure (p.1, p.2, ks) : Except Execute.Fault _) = .ok (m', r', ks') from h)
    cases h
    exact xor_exec hm h1
  | mul a b c =>
    cases ins <;> simp only [Exec.OpOf] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨p, h1, h⟩ := Exec.bind_ok.1 (show (Execute.runArith false m r a b c >>= fun p ↦ pure (p.1, p.2, ks) : Except Execute.Fault _) = .ok (m', r', ks') from h)
    cases h
    exact mul_exec hm h1
  | set o k =>
    cases ins <;> simp only [Exec.OpOf] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact set_exec hm h
  | deref a b c mode =>
    cases ins <;> simp only [Exec.OpOf] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    exact deref_exec' hm hI hpc hfp h
  | jump a b c =>
    cases ins <;> simp only [Exec.OpOf] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    exact jump_exec hsz hm hI h
  | keccak mo tail b8 cap out x flags array hi =>
    cases ins <;> simp only [Exec.OpOf] at h2
    obtain ⟨rfl, rfl, l, rfl, hl⟩ := h2
    exact keccak_exec' hm hl hi h

end Op

/-- The hints keep the table good, the run in the address space, and each fact that the memory's operations keep. -/
private theorem hints_fold {P : Mem GPow → Prop} (hP : Preserves P) : ∀ (l : List (RHint × Nat)) {m m' : Mem GPow} {r r' : Run}, l.foldlM hintStep (m, r) = .ok (m', r') → m.g.Inv → RunOk r → P m →
    m'.g.Inv ∧ RunOk r' ∧ P m' ∧ r'.pc = r.pc ∧ r'.fp = r.fp
  | [], _, _, _, _, h, h1, h2, h3 => by cases h; exact ⟨h1, h2, h3, rfl, rfl⟩
  | x :: l, m, m', r, r', h, h1, h2, h3 => by
    rw [List.foldlM_cons] at h
    obtain ⟨⟨m1, r1⟩, h4, h5⟩ := Exec.bind_ok.1 h
    have h4 : Execute.runHint m r x.1 x.2 = .ok (m1, r1) := h4
    have h6 := congrArg (Except.map Prod.swap) h4
    rw [← Execute.runHint_eq_M] at h6
    obtain ⟨i1, o1⟩ := runHintS_tab h2 x.1 x.2 m r1 m1 h1 h6
    obtain ⟨f1, f2, -⟩ := Execute.runHint_frame h4
    obtain ⟨i2, o2, p2, e1, e2⟩ := hints_fold hP l h5 i1 o1.1 (Execute.runHintS_pres hP r x.1 x.2 m r1 m1 h3 h6)
    exact ⟨i2, o2, p2, e1.trans f1, e2.trans f2⟩

public section

variable {plan : Plan} {s t : WalkState GPow} {ins : LeanIsaInstruction}

/-- **A pass of the walk is a step of the ISA** on each last memory after it. -/
theorem step_exec (hsz : plan.prog.size + 1 < maxIndex) (hs : Good s.1) (hI : s.1.g.Inv) (hr : RunOk s.2.1) (hpc : s.2.1.pc < plan.prog.size) (hop : OpMatch ins plan.prog[s.2.1.pc]!)
    (h : (execInterp plan).step s = .ok t) :
    Grows s.1 t.1 ∧ t.2.1.steps = s.2.1.steps + 1 ∧ ∀ (Y : Mem GPow) (rd : K → Option E), Final Y rd → Grows t.1 Y →
      executeWith rd ⟨g ^ s.2.1.pc, g ^ s.2.1.fp⟩ ins = some ⟨g ^ t.2.1.pc, g ^ t.2.1.fp⟩ := by
  obtain ⟨m, r, ks⟩ := s
  have hlt : maxCells < maxIndex := Nat.pow_lt_pow_right (by decide) (by decide)
  have h : walkStep plan ks m r = .ok t := h
  unfold walkStep at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i m2 r2 ks2 hp
  cases h
  rw [Execute.stepAt_eq] at hp
  obtain ⟨⟨m1, r1⟩, h1, h2⟩ := Exec.bind_ok.1 hp
  obtain ⟨i1, o1, ⟨g1, l1⟩, e1, e2⟩ := hints_fold (grows_preserves m) _ h1 hI hr ⟨hs, .refl m⟩
  have hpc1 : r1.pc < plan.prog.size := by rw [e1]; exact hpc
  have hk : max (r1.pc + 2) r1.fp < maxIndex := max_lt (by omega) (o1.1.trans hlt)
  have hI2 : LawfulGPowTable.Inv (m1.gGrow (max (r1.pc + 2) r1.fp)).g := LawfulGPowTable.inv_growTo (T := GPow) i1 hk
  have hop1 : OpMatch ins plan.prog[r1.pc]! := by rw [e1]; exact hop
  have o := runOp_exec (r := { r1 with bytecodeCount := fun i ↦ if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i }) (by omega) (g1.setG _) hI2 (show r1.pc + 2 < maxIndex by omega)
    (show r1.fp < maxIndex from o1.1.trans hlt) hop1 h2
  refine ⟨l1.trans ((Grows.setG m1 _).trans o.grows), rfl, fun Y rd hF hG ↦ ?_⟩
  have h3 := o.exec Y rd hF hG
  have h3 : executeWith rd ⟨g ^ r1.pc, g ^ r1.fp⟩ ins = some ⟨g ^ r2.pc, g ^ r2.fp⟩ := h3
  rw [e1, e2] at h3
  exact h3

/-- The walk goes on: not the halting state, and in the program. -/
theorem head_go (hpos : 0 < plan.prog.size) (h : (execInterp plan).head s = .ok false) : ¬ (s.2.1.pc = plan.prog.size - 1 ∧ s.2.1.fp = 0) ∧ s.2.1.pc < plan.prog.size := by
  have h : walkHead plan s.2.1 = .ok false := h
  unfold walkHead at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact ⟨by assumption, by omega⟩

/-- Each state on the way to a `pc` of the program is at one. -/
theorem reaches_pc (hpos : 0 < plan.prog.size) (h : Reaches (execInterp plan) s t) (ht : t.2.1.pc < plan.prog.size) : s.2.1.pc < plan.prog.size := by
  cases h with
  | refl => exact ht
  | step hh _ _ => exact (head_go hpos hh).2

/-- The walk halts in the halting state. -/
theorem head_halt (h : (execInterp plan).head s = .ok true) : s.2.1.pc = plan.prog.size - 1 ∧ s.2.1.fp = 0 := by
  have h : walkHead plan s.2.1 = .ok true := h
  unfold walkHead at h
  dsimp only at h
  split at h
  · assumption
  · split at h <;> cases h

/-- **A serial piece is a run of the ISA** on each last memory after it, with its number of steps. -/
theorem reaches_run {prog : LeanIsaProgram} (hsz : plan.prog.size + 1 < maxIndex) (hsize : plan.prog.size = 2 ^ prog.logSize)
    (hop : ∀ (i : Nat) (hi : i < 2 ^ prog.logSize), OpMatch (prog.instructions ⟨i, hi⟩) plan.prog[i]!) (h : Reaches (execInterp plan) s t) : Good s.1 → s.1.g.Inv → RunOk s.2.1 →
      Grows s.1 t.1 ∧ ∃ k, t.2.1.steps = s.2.1.steps + k ∧ ∀ (Y : Mem GPow) {κ : Nat} (img : MemoryImage κ), Final Y img.read → Grows t.1 Y →
        run prog img k ⟨g ^ s.2.1.pc, g ^ s.2.1.fp⟩ = some ⟨g ^ t.2.1.pc, g ^ t.2.1.fp⟩ := by
  induction h with
  | refl s => exact fun _ _ _ ↦ ⟨.refl _, 0, rfl, fun _ _ _ _ _ ↦ rfl⟩
  | @step s u t hh hst _ ih =>
    intro h1 h2 h3
    have hone : Reaches (execInterp plan) s u := .step hh hst (.refl u)
    obtain ⟨h4, h5⟩ := reaches_table hsz hone h2 h3
    obtain ⟨l2, k, hk, hrun⟩ := ih (reaches_good hone h1) h4 h5
    obtain ⟨hne, hpc⟩ := head_go (by rw [hsize]; exact Nat.two_pow_pos _) hh
    have hpc' : s.2.1.pc < 2 ^ prog.logSize := hsize ▸ hpc
    obtain ⟨l1, e1, hex⟩ := step_exec hsz h1 h2 h3 hpc (hop _ hpc') hst
    refine ⟨l1.trans l2, k + 1, by omega, fun Y κ img hF hG ↦ ?_⟩
    have hb : maxIndex < 2 ^ 64 - 1 := by unfold maxIndex; omega
    have hc : maxCells < 2 ^ 64 - 1 := by unfold maxCells; omega
    have inj : ∀ {a b : Nat}, a < 2 ^ 64 - 1 → b < 2 ^ 64 - 1 → g ^ a = g ^ b → a = b := fun ha hb h ↦ gpow_injOn ha hb h
    have hfin : (⟨g ^ s.2.1.pc, g ^ s.2.1.fp⟩ : Registers K) ≠ Registers.final prog := by
      intro hr
      simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq] at hr
      refine hne ⟨?_, ?_⟩
      · rw [hsize]
        exact inj (by omega) (by omega) hr.1
      · exact inj (h3.1.trans hc) (by omega) (hr.2.trans (pow_zero g).symm)
    rw [run_succ_of_ne_final hfin, step_of_fetch_eq_some (prog.fetch_gpow ⟨s.2.1.pc, hpc'⟩), LeanVM.Semantics.execute, hex Y img.read hF (l2.trans hG)]
    exact hrun Y img hF hG

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.reaches_run
