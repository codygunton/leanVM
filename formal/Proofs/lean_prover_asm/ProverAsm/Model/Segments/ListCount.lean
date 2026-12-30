module

public import ProverAsm.Model.Segments.ReadCost
public import ProverAsm.Model.Segments.LinkBound
import ProverAsm.Heavy

/-!
# How long a segment's other lists get

`segLists`: in each state that a segment's walk reaches, a cell's links have at most two entries for each step (`SegMem.Le`), and the fixups and pending counts together at most
thirty: only an instruction advances access counts (`BumpCosts`), a `KECCAK` for its seventeen reads and thirteen writes at most. `segLanes`: the `KECCAK` steps' lanes are at most
the steps, as a step pushes one at most (`walkStepM_lanes`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Machine

@[expose] public section

variable {M : Type} {μ : M → Nat}

/-- **A read or a `bump` raises `μ` by at most one**, no other operation raises it. -/
structure BumpCosts [Machine M] (μ : M → Nat) : Prop where
  ensure : ∀ m c, μ (Machine.ensure m c) ≤ μ m
  written : ∀ m c, μ (Machine.written m c).2 ≤ μ m
  get : ∀ m c, μ (Machine.get m c).2 ≤ μ m
  read : ∀ m c, μ (Machine.read m c).2.2 ≤ μ m + 1
  put : ∀ m c v m', Machine.put m c v = .ok m' → μ m' ≤ μ m
  bump : ∀ m c, μ (Machine.bump m c).2 ≤ μ m + 1
  derefCell : ∀ m a b m', Machine.derefCell m a b = .ok m' → μ m' ≤ μ m
  row : ∀ m t, μ (Machine.row m t) ≤ μ m
  gNote : ∀ m k, μ (Machine.gNote m k) ≤ μ m
  gGrow : ∀ m k, μ (Machine.gGrow m k) ≤ μ m
  gPow : ∀ m k, μ (Machine.gPow m k).2 ≤ μ m
  gLogBelow : ∀ m x b, μ (Machine.gLogBelow m x b).2 ≤ μ m

/-- The machine `I` whose `read` and `bump` do nothing. -/
@[reducible] def Machine.noBump (I : Machine M) : Machine M := { I with read := fun m _ ↦ (0, 0, m), bump := fun m _ ↦ (0, m) }

namespace BumpCosts

variable [I : Machine M] (hC : BumpCosts μ)
include hC

/-- A bound on `μ` is kept by every operation but `read` and `bump`. -/
theorem keeps (B : Nat) : @Preserves M I.noBump fun m ↦ μ m ≤ B := by
  refine @Preserves.mk M I.noBump _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun m c h ↦ (hC.ensure m c).trans h
  · exact fun m c h ↦ (hC.written m c).trans h
  · exact fun m c h ↦ (hC.get m c).trans h
  · exact fun _ _ h ↦ h
  · exact fun m c v m' h e ↦ (hC.put m c v m' e).trans h
  · exact fun _ _ h ↦ h
  · exact fun m a b m' h e ↦ (hC.derefCell m a b m' e).trans h
  · exact fun m t h ↦ (hC.row m t).trans h
  · exact fun m k h ↦ (hC.gNote m k).trans h
  · exact fun m k h ↦ (hC.gGrow m k).trans h
  · exact fun m k h ↦ (hC.gPow m k).trans h
  · exact fun m x b h ↦ (hC.gLogBelow m x b).trans h

omit I hC in
theorem _root_.ProverAsm.Model.Execute.CostS.of_pres {α : Type} {x : MachineM M α} (h : ∀ B, PresS (fun m ↦ μ m ≤ B) x) : CostS μ 0 x :=
  fun m a m' hx ↦ h (μ m) m a m' (Nat.le_refl _) hx

/-- **A hint advances no access count.** -/
theorem runHintS (r : Run) (h : RHint) (sid : Nat) : CostS μ 0 (runHintS r h sid : MachineM M Run) := .of_pres fun B ↦ by
  have e : @Execute.runHintS M I r h sid = @Execute.runHintS M I.noBump r h sid := by cases h <;> rfl
  rw [e]
  exact @runHintS_pres M I.noBump _ (hC.keeps B) r h sid

theorem writtenS (c : Nat) : CostS μ 0 (writtenS c : MachineM M Bool) := .of_pres fun B ↦ @PresS.writtenS M I.noBump _ (hC.keeps B) c
theorem getS (c : Nat) : CostS μ 0 (getS c : MachineM M E) := .of_pres fun B ↦ @PresS.getS M I.noBump _ (hC.keeps B) c
theorem putS (c : Nat) (v : E) : CostS μ 0 (putS c v : MachineM M Unit) := .of_pres fun B ↦ @PresS.putS M I.noBump _ (hC.keeps B) c v
theorem derefCellS (a b : Nat) : CostS μ 0 (derefCellS a b : MachineM M Unit) := .of_pres fun B ↦ @PresS.derefCellS M I.noBump _ (hC.keeps B) a b
theorem rowS (t : Nat) : CostS μ 0 (rowS t : MachineM M Unit) := .of_pres fun B ↦ @PresS.rowS M I.noBump _ (hC.keeps B) t
theorem gGrowS (k : Nat) : CostS μ 0 (gGrowS k : MachineM M Unit) := .of_pres fun B ↦ @PresS.gGrowS M I.noBump _ (hC.keeps B) k
theorem gNotePowS (k : Nat) : CostS μ 0 (gNotePowS k : MachineM M K) := .of_pres fun B ↦ @PresS.gNotePowS M I.noBump _ (hC.keeps B) k
theorem gLogBelowS (x : K) (b : Nat) : CostS μ 0 (gLogBelowS x b : MachineM M (Option Nat)) :=
  .of_pres fun B ↦ @PresS.gLogBelowS M I.noBump _ (hC.keeps B) x b
theorem gLogOrS (x : K) (b : Nat) (f : Fault) : CostS μ 0 (gLogOrS x b f : MachineM M Nat) := .of_pres fun B ↦ @gLogOrS_pres M I.noBump _ (hC.keeps B) x b f

theorem readS (c : Nat) : CostS μ 1 (readS c : MachineM M E) := by
  intro m _ m' h
  rw [show m' = _ from (congrArg Prod.snd (Except.ok.inj h)).symm]
  exact hC.read m c

theorem bumpS (c : Nat) : CostS μ 1 (bumpS c : MachineM M Unit) := by
  intro m _ m' h
  rw [show m' = _ from (congrArg Prod.snd (Except.ok.inj h)).symm]
  exact hC.bump m c

theorem putCountedS (c : Nat) (v : E) : CostS μ 1 (putCountedS c v : MachineM M Unit) := by
  unfold Machine.putCountedS
  exact .bind (hC.putS _ _) (Nat.zero_le _) fun _ ↦ hC.bumpS _

/-- One step of `cost`: a split, an end, or a bind whose first part has a known cost. -/
local syntax "cost_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| cost_step) => `(tactic| first
  | split
  | dsimp only
  | with_reducible exact CostS.pure _ _ | with_reducible exact CostS.throw _ _
  | with_reducible refine CostS.bind (CostS.lift 0 _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (CostS.pure 0 _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.getS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.writtenS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.putS _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.derefCellS _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.rowS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gNotePowS _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gLogBelowS _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.gLogOrS _ _ _) (Nat.zero_le _) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.readS _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.bumpS _) (by omega) fun _ ↦ ?_
  | with_reducible refine CostS.bind (hC.putCountedS _ _) (by omega) fun _ ↦ ?_)

/-- Close a goal `CostS μ n x` by `x`'s structure. -/
local macro "cost" : tactic => `(tactic| repeat' cost_step)

theorem runArithS (isXor : Bool) (r : Run) (a b c : Nat) : CostS μ 3 (runArithS isXor r a b c : MachineM M Run) := by
  unfold Execute.runArithS; cost

theorem keccakReadsS : ∀ cs : List Nat, CostS μ cs.length (keccakReadsS cs : MachineM M (List (K × K)))
  | [] => .pure _ _
  | c :: cs => by
    unfold Execute.keccakReadsS
    rw [List.length_cons]
    refine .bind (hC.readS _) (Nat.le_add_left _ _) fun _ ↦ ?_
    dsimp only
    split
    · exact .throw _ _
    · rw [Nat.add_sub_cancel]
      exact .bind (keccakReadsS cs) (Nat.le_refl _) fun _ ↦ .pure _ _

omit I hC in
/-- A loop whose passes cost one each. -/
theorem forM_one {γ : Type} {f : γ → MachineM M PUnit} (hf : ∀ a, CostS μ 1 (f a)) : ∀ l : List γ, CostS μ l.length (l.forM f)
  | [] => .pure _ _
  | a :: l => by
    rw [List.length_cons]
    refine .bind (hf a) (Nat.le_add_left _ _) fun _ ↦ ?_
    rw [Nat.add_sub_cancel]
    exact forM_one hf l

theorem keccakWriteS (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    CostS μ 13 (keccakWriteS base flags output : MachineM M Unit) := by
  have hw : flags.written ≤ 13 := by
    have hp : ∀ c : Fin 8, placedCells c ≤ 13 := by decide
    unfold KeccakFlagBits.written
    split
    · exact hp _
    · split <;> decide
  unfold Execute.keccakWriteS
  split
  · refine .liftBind fun outs ho ↦ ?_
    have h3 : outs.length ≤ 13 := by rw [Costs.mapM_len ho, List.length_range]; exact hw
    refine .bind (a := 0) (.of_pres fun B ↦ PresS.mapM (fun _ ↦ @PresS.getS M I.noBump _ (hC.keeps B) _) _) (Nat.zero_le _) fun words ↦ ?_
    refine (forM_one (fun _ ↦ ?_) _).mono ((?_ : _ ≤ outs.length).trans h3)
    · exact hC.putCountedS _ _
    · rw [List.length_zip]
      exact Nat.min_le_left _ _
  · refine (forM_one (fun _ ↦ .bind (.lift 0 _) (Nat.zero_le _) fun _ ↦ hC.putCountedS _ _) _).mono ?_
    rw [List.length_range]
    exact hw

/-- **An instruction advances thirty access counts at most.** -/
theorem runOpS (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    CostS μ 30 (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  cases op with
  | xor a b c => exact .bind (hC.runArithS _ _ _ _ _) (by omega) fun _ ↦ .pure _ _
  | mul a b c => exact .bind (hC.runArithS _ _ _ _ _) (by omega) fun _ ↦ .pure _ _
  | keccak mo tail b8 cap out x flags =>
    dsimp only [Execute.runOpS]
    refine .liftBind fun cells hc ↦ ?_
    have hl : cells.length = 17 := by rw [Costs.mapM_len hc, List.length_range]
    refine .bind (hC.keccakReadsS _) (by omega) fun _ ↦ ?_
    split
    · refine .bind (.lift 0 _) (Nat.zero_le _) fun _ ↦ .bind (hC.keccakWriteS _ _ _) (by omega) fun _ ↦ ?_
      exact .bind (hC.rowS _) (Nat.zero_le _) fun _ ↦ .pure _ _
    · exact .throw _ _
  | deref o1 o2 o3 mode => cases mode <;> (dsimp only [Execute.runOpS]; cost)
  | _ => dsimp only [Execute.runOpS]; cost

/-- **A pass of the loop** advances thirty access counts at most. -/
theorem walkStepM {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    (hy : walkStepM plan ks m r = .ok y) : μ y.1 ≤ μ m + 30 := by
  unfold Execute.walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      refine (?_ : CostS μ 30 (stepAtS plan ks r : MachineM M (Run × Array KeccakState))) m _ m' heq
      unfold stepAtS
      refine .bind (a := 0) (.of_pres fun B ↦ PresS.foldlM (fun r x m a m' hm hx ↦ (hC.runHintS r x.1 x.2 m a m' hx).trans hm) _ _) (Nat.zero_le _) fun _ ↦ ?_
      exact .bind (hC.gGrowS _) (Nat.zero_le _) fun _ ↦ hC.runOpS _ _ _ _

end BumpCosts

/-! ## The lanes -/

/-- The result of `x`, where it succeeds, is in `Q`. -/
private def Out {α : Type} (Q : α → Prop) (x : MachineM M α) : Prop := ∀ m a m', x m = .ok (a, m') → Q a

private theorem Out.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Out Q (Pure.pure a : MachineM M α) := by
  intro m _ m' e; cases e; exact h

private theorem Out.throw {α : Type} {Q : α → Prop} (e : Fault) : Out Q (MonadExcept.throw e : MachineM M α) := by
  intro _ _ _ h; cases h

private theorem Out.bind {α β : Type} {Q : β → Prop} {x : MachineM M α} {f : α → MachineM M β} (hf : ∀ a, Out Q (f a)) : Out Q (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 p.2 b m' h

/-- **An instruction pushes one step's lanes at most.** -/
private theorem runOpS_lanes [Machine M] (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    Out (fun a ↦ a.2.size ≤ ks.size + 1) (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  cases op <;> dsimp only [runOpS] <;>
    repeat' first
      | split
      | with_reducible exact Out.throw _
      | with_reducible exact Out.pure (Nat.le_succ _)
      | with_reducible exact Out.pure (Nat.le_of_eq (Array.size_push _))
      | with_reducible refine Out.bind fun _ ↦ ?_

/-- **A pass of the loop pushes one step's lanes at most.** -/
theorem walkStepM_lanes [Machine M] {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    (hy : walkStepM plan ks m r = .ok y) : y.2.2.size ≤ ks.size + 1 := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      refine (?_ : Out (fun a : Run × Array KeccakState ↦ a.2.size ≤ ks.size + 1) (stepAtS plan ks r : MachineM M (Run × Array KeccakState))) m (r', ks') m' heq
      unfold stepAtS
      exact .bind fun _ ↦ .bind fun _ ↦ runOpS_lanes _ _ _ _

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable Machine BumpCosts walkStepM walkStepM_steps walkStepM_once)

public section

namespace SegMem

variable {T : Type}

/-- The fixups and the pending counts. -/
@[expose] def counted (s : SegMem T) : Nat := s.seg.fixups.size + s.seg.pending.size

private theorem counted_eq {s t : SegMem T} (h : t.seg.fixups = s.seg.fixups) (h' : t.seg.pending = s.seg.pending) : t.counted = s.counted := by
  unfold counted; rw [h, h']

theorem counted_slot (s : SegMem T) (c : Nat) : (s.slot c).2.counted = s.counted := by
  unfold slot
  split
  · rfl
  · unfold over
    dsimp only
    split <;> split <;> rfl

theorem counted_setSlot (s : SegMem T) (c : Nat) (x : Cell) : (s.setSlot c x).counted = s.counted := by
  unfold setSlot
  split <;> rfl

theorem counted_observe (s : SegMem T) (c : Nat) : (s.observe c).2.counted = s.counted := by
  have h := counted_slot s c
  unfold observe
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  split
  · exact h
  · exact h
  · exact h
  · split <;> exact h
  · exact h

theorem counted_store (s : SegMem T) (c : Nat) (v : E) : (s.store c v).2.counted = s.counted := by
  have h := counted_slot s c
  rw [store_eq]
  split
  · exact h
  · dsimp only
    split <;> exact (counted_setSlot _ _ _).trans h

theorem counted_spreadTo (v : E) : ∀ (ps todo : List Nat) (s : SegMem T), (spreadTo v ps (todo, s)).2.counted = s.counted
  | [], _, _ => rfl
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    exact (counted_spreadTo v ps _ _).trans (counted_store s p v)

theorem counted_spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T), (spreadLoop v n todo s).counted = s.counted
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    exact (counted_spreadLoop v n _ _).trans (counted_spreadTo v _ _ _)

theorem counted_put (s : SegMem T) (c : Nat) (v : E) : (s.put c v).counted = s.counted := by
  have h : ((s.ensure c).store c v).2.counted = s.counted := counted_store (s.ensure c) c v
  unfold put
  revert h
  dsimp only
  rcases (s.ensure c).store c v with ⟨b, s1⟩
  intro h
  dsimp only at h ⊢
  split
  · exact (counted_spreadLoop v _ _ _).trans h
  · exact h

theorem counted_linkTo (s : SegMem T) (x y : Nat) : (s.linkTo x y).counted = s.counted := by
  have h : ((s.ensure x).slot x).2.counted = s.counted := counted_slot _ x
  unfold linkTo
  dsimp only
  split
  · exact (counted_setSlot _ _ _).trans h
  · exact h

theorem counted_derefCell (s : SegMem T) (a b : Nat) : (s.derefCell a b).counted = s.counted := by
  rw [derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0 : s0.counted = s.counted := by rw [← hs0]; split <;> rfl
  have h1 : ((s0.slot a).2.slot b).2.counted = s.counted := (counted_slot _ b).trans ((counted_slot s0 a).trans h0)
  beta_reduce
  split
  · exact (counted_put _ _ _).trans h1
  · split
    · exact (counted_put _ _ _).trans h1
    · exact (counted_linkTo _ b a).trans ((counted_linkTo _ a b).trans h1)

/-- **A `bump` adds one pending count at most.** -/
theorem counted_bump (s : SegMem T) (c : Nat) : (s.bump c).2.counted ≤ s.counted + 1 := by
  have h : ((s.ensure c).slot c).2.counted = s.counted := counted_slot _ c
  unfold bump
  dsimp only
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  have h1 := (counted_setSlot s1 c { x with count := x.count + 1 }).trans h
  split
  · exact Nat.le_succ_of_le (Nat.le_of_eq h1)
  · refine Nat.le_of_eq (Eq.trans ?_ (congrArg (· + 1) h1))
    unfold counted
    dsimp only
    rw [Array.size_push, Nat.add_assoc]

theorem counted_read (s : SegMem T) (c : Nat) : (s.read c).2.2.counted ≤ s.counted + 1 := by
  have h : ((s.ensure c).slot c).2.counted = s.counted := counted_slot _ c
  unfold read
  dsimp only
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  have h2 : (if x.state ≠ .written then s1.abandon else s1).counted = s.counted := by split <;> exact h
  rw [← h2]
  exact counted_bump _ c

variable [GPowTable T] [SharedGPowTable T]

theorem counted_costs : BumpCosts (M := SegMem T) counted where
  ensure _ _ := Nat.le_refl _
  written s c := by
    show (match s.observe c with | (x, u) => (x.state == CellState.written, u)).2.counted ≤ s.counted
    have h := Nat.le_of_eq (counted_observe s c)
    revert h
    rcases s.observe c with ⟨x, u⟩
    exact id
  get s c := by
    show (match s.observe c with | (x, u) => (x.word, u)).2.counted ≤ s.counted
    have h := Nat.le_of_eq (counted_observe s c)
    revert h
    rcases s.observe c with ⟨x, u⟩
    exact id
  read s c := counted_read s c
  put s c v _ h := by cases h; exact Nat.le_of_eq (counted_put s c v)
  bump s c := counted_bump s c
  derefCell s a b _ h := by cases h; exact Nat.le_of_eq (counted_derefCell s a b)
  row s t := by
    show (s.seg.fixups ++ s.seg.pending.map _).size + (#[] : Array (Nat × Nat)).size ≤ _
    rw [Array.size_append, Array.size_map]
    exact Nat.le_refl _
  gNote s k := by show (s.gNote k).counted ≤ _; unfold gNote; split <;> exact Nat.le_refl _
  gGrow s k := by show (s.gGrow k).counted ≤ _; unfold gGrow; split <;> exact Nat.le_refl _
  gPow s k := by show (s.gPow k).2.counted ≤ _; unfold gPow; split <;> exact Nat.le_refl _
  gLogBelow s x b := by
    show (s.gLogBelow x b).2.counted ≤ _
    unfold gLogBelow
    split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **The lists in each state of a segment's walk**: two links of a cell for each step, thirty fixups and pending counts. -/
theorem segLists {plan : Plan} {si : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {t : WalkState T × SegOut}
    (h : Reaches (segInterp (T := T) plan) (segInit si p bs c) t) :
    (∀ k, (t.2.2.1.links k).length ≤ 2 * t.2.1.steps) ∧ t.2.2.1.fixups.size + t.2.2.1.pending.size ≤ 30 * t.2.1.steps := by
  suffices ∀ x : WalkState T × SegOut, Reaches (segInterp (T := T) plan) x t →
      (∀ k, (x.2.2.1.links k).length ≤ 2 * x.2.1.steps) ∧ x.2.2.1.fixups.size + x.2.2.1.pending.size ≤ 30 * x.2.1.steps →
      (∀ k, (t.2.2.1.links k).length ≤ 2 * t.2.1.steps) ∧ t.2.2.1.fixups.size + t.2.2.1.pending.size ≤ 30 * t.2.1.steps from
    this _ h ⟨fun _ ↦ Nat.zero_le _, Nat.zero_le _⟩
  clear h
  intro x h
  induction h with
  | refl => exact id
  | @step x z t _ hst _ ih =>
    intro ⟨h1, h2⟩
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    have h5 := (walkStepM_steps hw).1
    have h6 : SegMem.Le 2 1 (toSegMem x) y' :=
      walkStepM_once (SegMem.le_keepsOff _ 0 0) (SegMem.le_keepsOff _ 2 1) (fun _ h ↦ h.mono (Nat.zero_le _) (Nat.zero_le _))
        (fun m a b m' h e ↦ by cases e; exact (h.trans (.derefCell m a b)).mono (Nat.le_refl _) (Nat.le_refl _)) (.of_eq rfl rfl) hw
    have h7 : y'.seg.fixups.size + y'.seg.pending.size ≤ x.2.2.1.fixups.size + x.2.2.1.pending.size + 30 := SegMem.counted_costs.walkStepM hw
    refine ih ⟨fun k ↦ ?_, ?_⟩
    · have h8 := h6.links k
      have h9 := h1 k
      rw [← hz] at h8
      rw [h5]
      exact h8.trans (by rw [Nat.mul_add]; exact Nat.add_le_add_right h9 2)
    · rw [← hz] at h7
      rw [h5]
      exact h7.trans (by rw [Nat.mul_add]; exact Nat.add_le_add_right h2 30)

/-- **The lanes in each state of a segment's walk**: at most one for each step. -/
theorem segLanes {plan : Plan} {si : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {t : WalkState T × SegOut}
    (h : Reaches (segInterp (T := T) plan) (segInit si p bs c) t) : t.2.2.2.size ≤ t.2.1.steps := by
  suffices ∀ x : WalkState T × SegOut, Reaches (segInterp (T := T) plan) x t → x.2.2.2.size ≤ x.2.1.steps → t.2.2.2.size ≤ t.2.1.steps from
    this _ h (Nat.zero_le _)
  clear h
  intro x h
  induction h with
  | refl => exact id
  | step _ hst _ ih =>
    intro h1
    obtain ⟨y', hw, -, -⟩ := segStep_eq hst
    have h2 := (walkStepM_steps hw).1
    have h3 := Execute.walkStepM_lanes hw
    exact ih (by rw [h2]; exact h3.trans (Nat.add_le_add_right h1 1))

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.segLists
#guard_axioms ProverAsm.Model.Segments.segLanes
