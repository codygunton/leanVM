module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverAsm.Model.Execute.MemFacts

/-!
# When an op's model fails, and the unwritten reads' count (x86-64)

- `OpFails`, `ModeFails`: `runOp`, or a `DEREF`'s mode, fails: the statement `F` of a handler's `FailStop F`.
- `ReadsFit x s`: the reads of unwritten cells that `x` has recorded are at most the entry's, 17 for each step. A read adds one
  (`ReadsFit.read`), so a `Vec<u32>` of them does not reach the end of the address space (`ReadsFit.lt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute (Op Mem Run GPowTable maxSteps runOp derefMode derefA2)
open ProverAsm.Model.Hints (GPow)
open NativeRustcX64
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- The op's model fails. -/
abbrev OpFails [Host] (c : Ctx) (s : LS) (op : Op) : Prop := ∃ f, runOp c.plan s.ks s.mem s.r op = .error f

/-- The mode's model fails. -/
abbrev ModeFails (x : Mem GPow) (r : Run) (a2 a3 : Nat) (mode : DerefMode) : Prop := ∃ f, derefMode x r a2 a3 mode = .error f

/-- **At most `17 * s + n` reads of unwritten cells**, in a run of fewer than `maxSteps` steps. -/
def ReadsFit (x : Mem GPow) (s n : Nat) : Prop := x.unwrittenReads.size ≤ 17 * s + n ∧ s < maxSteps

end

public section

variable {x y : Mem GPow} {s n : Nat}

theorem ReadsFit.lt (h : ReadsFit x s n) (hn : n ≤ 20) : x.unwrittenReads.size < 2 ^ 59 := by
  have h1 : maxSteps = 134217728 := by decide
  have := h.1; have := h.2; omega

theorem ReadsFit.of_eq (h : ReadsFit x s n) (he : y.unwrittenReads = x.unwrittenReads) : ReadsFit y s n := ⟨he ▸ h.1, h.2⟩

theorem ReadsFit.read (h : ReadsFit x s n) (a : Nat) : ReadsFit (x.read a).2.2 s (n + 1) := by
  refine ⟨?_, h.2⟩
  have := h.1
  rw [ProverAsm.Model.Execute.read_reads]
  split <;> simp <;> omega

/-- A logarithm keeps the links. -/
theorem links_gLogBelow {T : Type} [GPowTable T] (m : Mem T) (v : LeanVM.Parameters.K) (b : Nat) : (m.gLogBelow v b).2.links = m.links := rfl

/-- `DEREF`'s logarithms keep the links. -/
theorem links_derefA2 {T : Type} [GPowTable T] {x y : Mem T} {p : LeanVM.Parameters.E} {pA : LeanVM.Parameters.K} {o2 a2 : Nat}
    (h : derefA2 x p pA o2 = .ok (a2, y)) : y.links = x.links := by
  have hb : ∀ {z z' : Mem T} {v b} {r}, z.gLogBelow v b = (r, z') → z'.links = z.links := fun {z z' v b r} h ↦ by
    have := links_gLogBelow z v b
    rwa [h] at this
  have ho : ∀ {z z' : Mem T} {v b f} {r}, z.gLogOr v b f = .ok (r, z') → z'.links = z.links := fun {z z' v b f r} h ↦ by
    unfold Mem.gLogOr at h
    split at h
    · rename_i e
      cases h
      exact hb e
    · cases h
  unfold derefA2 at h
  split at h
  · rename_i e
    split at h
    · cases h
      exact hb e
    · exact (ho h).trans (hb e)
  · rename_i e
    exact (ho h).trans (hb e)

variable [Host]

/-- **The entry's unwritten reads fit.** -/
theorem OpPre.readsFit {c : Ctx} {s : LS} {L : Nat} {op : Op} {m : MachineData} (h : OpPre c s L op m) : ReadsFit s.mem s.r.steps 0 :=
  ⟨h.sizes.reads, h.cnt.2.2.2⟩

theorem OpPre.ksFit {c : Ctx} {s : LS} {L : Nat} {op : Op} {m : MachineData} (h : OpPre c s L op m) : s.ks.size ≤ 2 ^ 51 := by
  have h1 : maxSteps = 134217728 := by decide
  have h2 : s.ks.size ≤ s.r.steps := h.sizes.ks
  have h3 : s.r.steps ≤ maxSteps := h.sizes.steps
  omega

theorem OpPre.linksFit {c : Ctx} {s : LS} {L : Nat} {op : Op} {m : MachineData} (h : OpPre c s L op m) (k : Nat) : (s.mem.links k).length < 2 ^ 59 := by
  have h1 : maxSteps = 134217728 := by decide
  have h2 : (s.mem.links k).length ≤ 4 * s.r.steps := h.sizes.links k
  have h3 : s.r.steps ≤ maxSteps := h.sizes.steps
  omega

end

end ProverX64V3Clmul.Execute.WalkMem
