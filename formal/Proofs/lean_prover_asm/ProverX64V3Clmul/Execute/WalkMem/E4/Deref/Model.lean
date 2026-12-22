module

public import ProverAsm.Model.Execute.Ops
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# The model's `Deref` step

`runOp`'s `Op::Deref { o1, o2, o3, mode }` (`ProverAsm.Model.Execute.runOp_deref`) in the order the
handler takes its checks:

- `a1 = fp + o1` against `MAX_CELLS` (`runOp_deref_oom`), then `read(a1)` and `p`'s upper limbs
  (`runOp_deref_wild`), else `runOp_deref_ok`;
- `a2` (`derefA2`): the pointer's log below `MAX_CELLS` plus `o2` in range (`derefA2_hit`), else the
  product `p · g^o2`'s log (`derefA2_far`, `derefA2_miss`), `WildPointer` without one
  (`gLogOr_some`, `gLogOr_none`);
- `a3 = fp + o3` (`cellAt_of_lt`, `cellAt_of_ge`), the mode's write (`derefMode`), the bumps of `a2`
  and `a3` (`derefBumps`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

variable {T : Type} [GPowTable T]

/-- The bumps of `a2`, then `a3`: the machine after them. -/
def derefBumps (m : Mem T) (a2 a3 : Nat) : Mem T := ((m.bump a2).2.bump a3).2

/-- **`a1` out of range**: `OutOfMemory`. -/
theorem runOp_deref_oom (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (h : maxCells ≤ r.fp + o1) :
    runOp plan ks x r (.deref o1 o2 o3 mode) = .error .outOfMemory := by
  rw [runOp_deref, cellAt_of_ge h]
  rfl

/-- **`p` not a base field element** (its upper limbs nonzero): `WildPointer`. -/
theorem runOp_deref_wild (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (h : r.fp + o1 < maxCells)
    (hp : asBase (x.read (r.fp + o1)).1 = none) :
    runOp plan ks x r (.deref o1 o2 o3 mode) = .error (.wildPointer (x.read (r.fp + o1)).1) := by
  rw [runOp_deref, cellAt_of_lt h]
  simp only [bind, Except.bind, hp]
  rfl

/-- **`Deref`'s step**, `a1` in range and `p` a base field element `pAddr`: `a2`, `a3`, the mode's
write, the bumps, the pc one more. -/
theorem runOp_deref_ok (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (h : r.fp + o1 < maxCells) {pAddr : K}
    (hp : asBase (x.read (r.fp + o1)).1 = some pAddr) :
    runOp plan ks x r (.deref o1 o2 o3 mode) =
      (derefA2 (x.read (r.fp + o1)).2.2 (x.read (r.fp + o1)).1 pAddr o2).bind fun q ↦
        (cellAt r.fp o3).bind fun a3 ↦
          (derefMode q.2 r q.1 a3 mode).map fun m ↦
            (derefBumps m q.1 a3, { r with pc := r.pc + 1 }, ks) := by
  rw [runOp_deref, cellAt_of_lt h]
  simp only [bind, Except.bind, hp, pure, Except.pure, derefBumps]
  rcases derefA2 (x.read (r.fp + o1)).2.2 (x.read (r.fp + o1)).1 pAddr o2 with _ | ⟨a2, m⟩
  · rfl
  · dsimp only
    rcases cellAt r.fp o3 with _ | a3
    · rfl
    · dsimp only
      rcases derefMode m r a2 a3 mode with _ | m' <;> rfl

/-! ## `a2` -/

/-- **The pointer's log in range**: `b + o2`. -/
theorem derefA2_hit {m m' : Mem T} {p : E} {pAddr : K} {o2 b : Nat}
    (h : m.gLogBelow pAddr maxCells = (some b, m')) (hb : b + o2 < maxCells) :
    derefA2 m p pAddr o2 = .ok (b + o2, m') := by
  simp only [derefA2, h, hb, ↓reduceIte]
  rfl

/-- **The pointer's log, `b + o2` out of range**: the product's log. -/
theorem derefA2_far {m m' : Mem T} {p : E} {pAddr : K} {o2 b : Nat}
    (h : m.gLogBelow pAddr maxCells = (some b, m')) (hb : maxCells ≤ b + o2) :
    derefA2 m p pAddr o2 = m'.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p) := by
  simp only [derefA2, h, show ¬ b + o2 < maxCells by omega, ↓reduceIte]

/-- **No log of the pointer**: the product's log. -/
theorem derefA2_miss {m m' : Mem T} {p : E} {pAddr : K} {o2 : Nat}
    (h : m.gLogBelow pAddr maxCells = (none, m')) :
    derefA2 m p pAddr o2 = m'.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p) := by
  simp only [derefA2, h]

/-- `g_log_below` found `k`. -/
theorem gLogOr_some {m m' : Mem T} {x : K} {bound k : Nat} {f : Fault}
    (h : m.gLogBelow x bound = (some k, m')) : m.gLogOr x bound f = .ok (k, m') := by
  simp only [Mem.gLogOr, h]
  rfl

/-- `g_log_below` found none: the fault. -/
theorem gLogOr_none {m m' : Mem T} {x : K} {bound : Nat} {f : Fault}
    (h : m.gLogBelow x bound = (none, m')) : m.gLogOr x bound f = .error f := by
  simp only [Mem.gLogOr, h]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
