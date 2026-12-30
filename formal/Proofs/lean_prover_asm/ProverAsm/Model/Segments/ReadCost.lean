module

public import ProverAsm.Model.Segments.UsedBound
import ProverAsm.Heavy

/-!
# How often a step looks at the state of a cell

A hint or an instruction that decides on a cell's state (`Machine::written`, `Machine::get`) may make a segment record an event, each time that it looks.
So a bound on a segment's events needs a bound on these looks. `CostS μ n x`: the computation `x` raises the measure `μ` of the machine by at most `n`.
`Costs μ`: a look, and a `deref_cell`, raise `μ` by at most one, and no other operation raises it.

- `RHint.reads`: the looks of a hint, from its fields alone (`runHintS_cost`).
- An instruction makes at most five (`runOpS_cost`): a `MUL` that solves for an operand.
- `walkStepM_cost`: a pass of the loop raises `μ` by at most the looks of the hints at its pc, and five.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Machine

@[expose] public section

/-- The looks that find where a run of cells starts: a heap pointer is read. -/
def destReads : Exec.BitsDest → Nat
  | .stack _ => 0
  | .heap _ => 1

/-- The look at a start cell, if there is one. -/
def startReads : Option Nat → Nat
  | none => 0
  | some _ => 1

/-- **The cells whose state a hint looks at**, each time that it does. -/
def RHint.reads : RHint → Nat
  | .frameAddress .. | .cellAddress .. | .alloc .. | .witnessStack .. => 0
  | .allocFrames .. | .allocDyn .. | .allocArm .. | .witnessHeap .. | .fieldLimbs .. | .inverse .. => 1
  | .print _ => 2
  | .log2Ceil bits _ nbits _ => nbits + destReads bits
  | .bitDecompose _ bits _ | .bitDecomposeExp _ bits _ => destReads bits + 1
  | .digitDecomposeExp _ dst _ _ _ _ startCell => destReads dst + startReads startCell + 1
  | .windowsExp _ dest _ _ _ _ => destReads dest + 1

/-- The looks of the hints at `pc`. -/
def Plan.readsAt (plan : Plan) (pc : Nat) : Nat := ((plan.hintsAt pc).map fun x ↦ x.1.reads).sum

variable {M : Type} {α β γ : Type} {μ : M → Nat}

/-- Where `x` succeeds, it raises `μ` by at most `n`. -/
def CostS (μ : M → Nat) (n : Nat) (x : MachineM M α) : Prop := ∀ m a m', x m = .ok (a, m') → μ m' ≤ μ m + n

/-- **A look and a `deref_cell` raise `μ` by at most one**, no other operation raises it. -/
structure Costs [Machine M] (μ : M → Nat) : Prop where
  ensure : ∀ m c, μ (Machine.ensure m c) ≤ μ m
  written : ∀ m c, μ (Machine.written m c).2 ≤ μ m + 1
  get : ∀ m c, μ (Machine.get m c).2 ≤ μ m + 1
  read : ∀ m c, μ (Machine.read m c).2.2 ≤ μ m
  put : ∀ m c v m', Machine.put m c v = .ok m' → μ m' ≤ μ m
  bump : ∀ m c, μ (Machine.bump m c).2 ≤ μ m
  derefCell : ∀ m a b m', Machine.derefCell m a b = .ok m' → μ m' ≤ μ m + 1
  row : ∀ m t, μ (Machine.row m t) ≤ μ m
  gNote : ∀ m k, μ (Machine.gNote m k) ≤ μ m
  gGrow : ∀ m k, μ (Machine.gGrow m k) ≤ μ m
  gPow : ∀ m k, μ (Machine.gPow m k).2 ≤ μ m
  gLogBelow : ∀ m x b, μ (Machine.gLogBelow m x b).2 ≤ μ m

namespace CostS

theorem mono {n n' : Nat} {x : MachineM M α} (h : CostS μ n x) (hn : n ≤ n') : CostS μ n' x :=
  fun m a m' hx ↦ (h m a m' hx).trans (Nat.add_le_add_left hn _)

theorem pure (n : Nat) (a : α) : CostS μ n (Pure.pure a : MachineM M α) := by
  intro m _ m' h; cases h; exact Nat.le_add_right _ _

theorem throw (n : Nat) (e : Fault) : CostS μ n (MonadExcept.throw e : MachineM M α) := by
  intro _ _ _ h; cases h

theorem lift (n : Nat) (x : Except Fault α) : CostS μ n (MonadLiftT.monadLift x : MachineM M α) := by
  intro m a m' h
  cases x with
  | error => cases h
  | ok => cases h; exact Nat.le_add_right _ _

/-- What `x` costs comes off what is left for the rest. -/
theorem bind {n a : Nat} {x : MachineM M α} {f : α → MachineM M β} (hx : CostS μ a x) (ha : a ≤ n)
    (hf : ∀ v, CostS μ (n - a) (f v)) : CostS μ n (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    have h1 := hx m p.1 p.2 hxm
    have h2 := hf p.1 p.2 b m' h
    omega

/-- After a computation that leaves the machine alone, with its result. -/
theorem liftBind {n : Nat} {x : Except Fault α} {f : α → MachineM M β} (hf : ∀ v, x = .ok v → CostS μ n (f v)) :
    CostS μ n ((MonadLiftT.monadLift x : MachineM M α) >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases x with
  | error => cases h
  | ok v => exact hf v rfl m b m' h

theorem discard {n : Nat} {x : MachineM M α} (hx : CostS μ n x) : CostS μ n (Functor.discard x) := by
  intro m b m' h
  rw [MachineM.discard_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; cases h; exact hx m p.1 p.2 hxm

theorem forM {f : γ → MachineM M PUnit} (hf : ∀ a, CostS μ 0 (f a)) : ∀ l : List γ, CostS μ 0 (l.forM f)
  | [] => pure 0 _
  | a :: l => bind (hf a) (Nat.le_refl 0) fun _ ↦ forM hf l

theorem foldlM {f : β → γ → MachineM M β} (w : γ → Nat) (hf : ∀ b a, CostS μ (w a) (f b a)) :
    ∀ (l : List γ) (b : β), CostS μ (l.map w).sum (l.foldlM f b)
  | [], b => pure _ b
  | a :: l, b => by
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    refine bind (hf b a) (Nat.le_add_right _ _) fun b' ↦ ?_
    rw [Nat.add_sub_cancel_left]
    exact foldlM w hf l b'

theorem mapM {f : γ → MachineM M β} (hf : ∀ a, CostS μ 1 (f a)) : ∀ l : List γ, CostS μ l.length (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact pure _ _
  | a :: l => by
    rw [List.mapM_cons, List.length_cons]
    refine bind (hf a) (Nat.le_add_left _ _) fun b ↦ ?_
    rw [Nat.add_sub_cancel]
    exact bind (mapM hf l) (Nat.le_refl _) fun _ ↦ pure _ _

end CostS

namespace Costs

variable [Machine M] (hC : Costs μ)
include hC

omit [Machine M] hC in
private theorem snd_eq {m' : M} {a : α} {p : α × M} (h : (Except.ok p : Except Fault _) = .ok (a, m')) : m' = p.2 :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

theorem ensureS (c : Nat) : CostS μ 0 (ensureS c : MachineM M Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.ensure m c
theorem writtenS (c : Nat) : CostS μ 1 (writtenS c : MachineM M Bool) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.written m c
theorem getS (c : Nat) : CostS μ 1 (getS c : MachineM M E) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.get m c
theorem readS (c : Nat) : CostS μ 0 (readS c : MachineM M E) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.read m c
theorem putS (c : Nat) (v : E) : CostS μ 0 (putS c v : MachineM M Unit) := by
  intro m _ m' h
  simp only [Machine.putS] at h
  rcases hp : Machine.put m c v with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [snd_eq h]; exact hC.put m c v m1 hp
theorem bumpS (c : Nat) : CostS μ 0 (bumpS c : MachineM M Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.bump m c
theorem derefCellS (a b : Nat) : CostS μ 1 (derefCellS a b : MachineM M Unit) := by
  intro m _ m' h
  simp only [Machine.derefCellS] at h
  rcases hp : Machine.derefCell m a b with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [snd_eq h]; exact hC.derefCell m a b m1 hp
theorem rowS (t : Nat) : CostS μ 0 (rowS t : MachineM M Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.row m t
theorem gNoteS (k : Nat) : CostS μ 0 (gNoteS k : MachineM M Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.gNote m k
theorem gGrowS (k : Nat) : CostS μ 0 (gGrowS k : MachineM M Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.gGrow m k
theorem gNotePowS (k : Nat) : CostS μ 0 (gNotePowS k : MachineM M K) := by
  intro m _ m' h; rw [snd_eq h]; exact (hC.gPow _ k).trans (hC.gNote m k)
theorem gGrowPowS (k : Nat) : CostS μ 0 (gGrowPowS k : MachineM M K) := by
  intro m _ m' h; rw [snd_eq h]; exact (hC.gPow _ k).trans (hC.gGrow m k)
theorem gLogBelowS (x : K) (b : Nat) : CostS μ 0 (gLogBelowS x b : MachineM M (Option Nat)) := by
  intro m _ m' h; rw [snd_eq h]; exact hC.gLogBelow m x b

/-- One step of `cost`: a split, an end, or a bind whose first part has a known cost. -/
local syntax "cost_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| cost_step) => `(tactic| first
  | split
  | dsimp only
  | with_reducible exact CostS.pure _ _ | with_reducible exact CostS.throw _ _
  | with_reducible exact CostS.lift _ _
  | with_reducible exact hC.gLogBelowS _ _
  | with_reducible refine CostS.bind (CostS.lift 0 _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (CostS.pure 0 _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (CostS.throw 0 _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.getS _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.writtenS _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (CostS.discard (hC.getS _)) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.derefCellS _ _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.readS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.putS _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.bumpS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.ensureS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.rowS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gNoteS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gGrowS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gNotePowS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gGrowPowS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gLogBelowS _ _) (Nat.zero_le _) fun _ ↦ ?_)

/-- Close a goal `CostS μ n x` by `x`'s structure. -/
local macro "cost" : tactic => `(tactic| repeat' cost_step)

theorem gLogOrS (x : K) (b : Nat) (f : Fault) : CostS μ 0 (gLogOrS x b f : MachineM M Nat) := by
  unfold Machine.gLogOrS; cost

theorem putCountedS (c : Nat) (v : E) : CostS μ 0 (putCountedS c v : MachineM M Unit) := by
  unfold Machine.putCountedS
  exact .bind (hC.putS _ _) (Nat.le_refl 0) fun _ ↦ hC.bumpS _

theorem heapBaseS (c : Nat) : CostS μ 1 (heapBaseS c : MachineM M Nat) := by
  unfold Execute.heapBaseS
  exact .bind (hC.getS _) (Nat.le_refl 1) fun _ ↦ .bind (.lift 0 _) (Nat.zero_le _) fun _ ↦ hC.gLogOrS _ _ _

theorem bitsBaseS (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    CostS μ (destReads d) (bitsBaseS fp d len : MachineM M Nat) := by
  cases d with
  | stack base => exact .lift _ _
  | heap ptr => exact .bind (.lift 0 _) (Nat.zero_le _) fun _ ↦ .bind (hC.heapBaseS _) (Nat.le_refl 1) fun _ ↦ .lift _ _

theorem putRunS (b : Nat) (vs : List E) : CostS μ 0 (putRunS b vs : MachineM M Unit) := by
  unfold Execute.putRunS
  exact .forM (fun _ ↦ hC.putS _ _) _

theorem putEachS (b n : Nat) (f : Nat → E) : CostS μ 0 (putEachS b n f : MachineM M Unit) := by
  unfold Execute.putEachS
  exact .forM (fun _ ↦ hC.putS _ _) _

theorem allocateS (r : Run) (ptr size : Nat) : CostS μ 0 (allocateS r ptr size : MachineM M Run) := by
  unfold Execute.allocateS; cost

theorem log2CeilWordS (b nbits : Nat) : CostS μ nbits (log2CeilWordS b nbits : MachineM M Nat) := by
  have h : CostS μ ((List.range nbits).map fun _ ↦ 1).sum (Execute.log2CeilWordS b nbits : MachineM M Nat) := by
    unfold Execute.log2CeilWordS
    exact .foldlM _ (fun _ _ ↦ .bind (hC.getS _) (Nat.le_refl 1) fun _ ↦ .pure _ _) _ _
  rwa [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_one] at h

set_option hygiene false in
local macro_rules | `(tactic| cost_step) => `(tactic| first
  | with_reducible exact (hC.allocateS _ _ _).mono (Nat.zero_le _)
  | with_reducible refine CostS.bind (hC.gLogOrS _ _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.heapBaseS _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.bitsBaseS _ _ _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.putRunS _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.putEachS _ _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.log2CeilWordS _ _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.putCountedS _ _) (Nat.zero_le _) fun _ ↦ ?_)

/-- **A hint looks at no more cells than `RHint.reads` says.** -/
theorem runHintS (r : Run) (h : RHint) (sid : Nat) : CostS μ h.reads (runHintS r h sid : MachineM M Run) := by
  cases h with
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    cases startCell <;> (dsimp only [Execute.runHintS, RHint.reads, startReads]; cost)
  | _ => dsimp only [Execute.runHintS, RHint.reads]; cost

theorem runArithS (isXor : Bool) (r : Run) (a b c : Nat) : CostS μ 5 (runArithS isXor r a b c : MachineM M Run) := by
  unfold Execute.runArithS; cost

theorem keccakReadsS : ∀ cs : List Nat, CostS μ 0 (keccakReadsS cs : MachineM M (List (K × K)))
  | [] => .pure _ _
  | c :: cs => by
    unfold Execute.keccakReadsS
    refine .bind (hC.readS _) (Nat.le_refl 0) fun _ ↦ ?_
    dsimp only
    split
    · exact .throw _ _
    · exact .bind (keccakReadsS cs) (Nat.zero_le _) fun _ ↦ .pure _ _

omit [Machine M] hC in
/-- A `mapM` that succeeds gives one result for each element. -/
theorem mapM_len {f : γ → Except Fault β} : ∀ {l : List γ} {bs : List β}, l.mapM f = .ok bs → bs.length = l.length
  | [], bs, h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i xs hxs
        cases h
        exact congrArg (· + 1) (mapM_len hxs)

/-- A placed write looks at the two or three cells that it writes. -/
theorem keccakWriteS (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    CostS μ 3 (keccakWriteS base flags output : MachineM M Unit) := by
  unfold Execute.keccakWriteS
  split
  · rename_i c hc
    refine .liftBind fun outs ho ↦ ?_
    have h3 : outs.length ≤ 3 := by
      have hp : ∀ c : Fin 8, placedCells c ≤ 3 := by decide
      rw [mapM_len ho, List.length_range]
      unfold KeccakFlagBits.written
      rw [hc]
      exact hp c
    refine .bind (.mapM (fun _ ↦ hC.getS _) _) h3 fun _ ↦ (CostS.forM (fun _ ↦ ?_) _).mono (Nat.zero_le _)
    exact hC.putCountedS _ _
  · exact (CostS.forM (fun _ ↦ .bind (.lift 0 _) (Nat.le_refl 0) fun _ ↦ hC.putCountedS _ _) _).mono (Nat.zero_le _)

/-- **An instruction looks at five cells at most.** -/
theorem runOpS (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    CostS μ 5 (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  cases op with
  | xor a b c => exact .bind (hC.runArithS _ _ _ _ _) (Nat.le_refl 5) fun _ ↦ .pure _ _
  | mul a b c => exact .bind (hC.runArithS _ _ _ _ _) (Nat.le_refl 5) fun _ ↦ .pure _ _
  | keccak mo tail b8 cap out x flags =>
    dsimp only [Execute.runOpS]
    refine .bind (.lift 0 _) (Nat.zero_le _) fun _ ↦ .bind (hC.keccakReadsS _) (Nat.zero_le _) fun _ ↦ ?_
    split
    · refine .bind (.lift 0 _) (Nat.zero_le _) fun _ ↦ .bind (hC.keccakWriteS _ _ _) (by omega) fun _ ↦ ?_
      exact .bind (hC.rowS _) (Nat.zero_le _) fun _ ↦ .pure _ _
    · exact .throw _ _
  | deref o1 o2 o3 mode => cases mode <;> (dsimp only [Execute.runOpS]; cost)
  | _ => dsimp only [Execute.runOpS]; cost

/-- **A pass of the loop** looks at no more cells than its hints, and five. -/
theorem walkStepM {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    (hy : walkStepM plan ks m r = .ok y) : μ y.1 ≤ μ m + (plan.readsAt r.pc + 5) := by
  unfold Execute.walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      refine (?_ : CostS μ (plan.readsAt r.pc + 5) (stepAtS plan ks r : MachineM M (Run × Array KeccakState))) m _ m' heq
      unfold stepAtS
      refine .bind (.foldlM (fun x : RHint × Nat ↦ x.1.reads) (fun r x ↦ hC.runHintS r x.1 x.2) _ _) (Nat.le_add_right _ _) fun _ ↦ ?_
      exact .bind (hC.gGrowS _) (Nat.zero_le _) fun _ ↦ (hC.runOpS _ _ _ _).mono (by unfold Plan.readsAt; omega)

end Costs

end

end ProverAsm.Model.Execute

#guard_axioms ProverAsm.Model.Execute.Costs.walkStepM
