module

public import ProverAsm.Model.Segments.Stale.Runs
public import ProverAsm.Model.Execute.SimE
import ProverAsm.Heavy

/-!
# A run with segments fails as the serial walk does, with unwritten reads or without them

From two states alike (`Alike`) one pass of the walk succeeds at both, with states alike, or fails at both, with one `pc` and one code (`step_alike`). `Eq2 x Q` says it of each piece of the interpreter,
with the result in `Q`; its rules are those of `Table.lean`. So, where the serial walk fails with `e`:

- **`loops_code`**: an error that a run with segments returns has the `pc` and the code of `e`;
- **`loops_none`**: a run with segments does not halt.

No hypothesis on the statement's executor, as in `Runs.lean`.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Plan Run WalkState walkHead MachineM Machine Fault Op RHint Stream maxCells maxIndex maxSteps runAt cellAt popStream walkStep walkStep_eq_M walkStepM stepAtS runOpS runHintS
  runArithS keccakReadsS keccakWriteS heapBaseS bitsBaseS putRunS putEachS allocateS log2CeilWordS GPowTable LawfulGPowTable ExecError)
open ProverAsm.Model.Execute.Machine (ensureS writtenS getS readS putS bumpS derefCellS rowS gNoteS gGrowS gPowS gNotePowS gGrowPowS gLogBelowS putCountedS gLogOrS)

/-! ## Computations that end alike from memories alike -/

variable {α β γ : Type} {P : α → Prop} {Q : β → Prop}

/-- Memories alike. -/
private abbrev A (m n : Mem GPow) : Prop := Sim (fun _ _ ↦ False) #[] m n

/-- Two results alike: the same value, in `Q`, and memories alike; or two faults with one code. -/
private def Res (Q : α → Prop) : Except Fault (α × Mem GPow) → Except Fault (α × Mem GPow) → Prop
  | .ok a, .ok b => a.1 = b.1 ∧ Q a.1 ∧ A a.2 b.2
  | .error e, .error e' => e.code = e'.code
  | _, _ => False

/-- `x` ends alike from memories alike, its value in `Q`. -/
private structure Eq2 (x : MachineM (Mem GPow) α) (Q : α → Prop) : Prop where
  out : ∀ m n, A m n → Res Q (x m) (x n)

private abbrev Keep2 (x : MachineM (Mem GPow) α) : Prop := Eq2 x fun _ ↦ True

private theorem Eq2.mono {x : MachineM (Mem GPow) α} {P' : α → Prop} (h : Eq2 x P) (hP : ∀ a, P a → P' a) : Eq2 x P' := .mk fun m n hA ↦ by
  have := h.out m n hA
  revert this
  rcases x m with e | a <;> rcases x n with e' | b
  · exact id
  · exact id
  · exact id
  · exact fun ⟨h1, h2, h3⟩ ↦ ⟨h1, hP _ h2, h3⟩

private theorem Eq2.pure {a : α} (h : P a) : Eq2 (Pure.pure a) P := .mk fun _ _ hA ↦ ⟨rfl, h, hA⟩

private theorem Eq2.throw (e : Fault) : Eq2 (MonadExcept.throw e : MachineM (Mem GPow) α) P := .mk fun _ _ _ ↦ (rfl : e.code = e.code)

private theorem Eq2.lift {x : Except Fault α} (h : ∀ a, x = .ok a → P a) : Eq2 (MonadLiftT.monadLift x) P := .mk fun _ _ hA ↦ by
  cases x with
  | error e => exact (rfl : e.code = e.code)
  | ok a => exact ⟨rfl, h _ rfl, hA⟩

private theorem Eq2.bind {x : MachineM (Mem GPow) α} {f : α → MachineM (Mem GPow) β} (hx : Eq2 x P) (hf : ∀ a, P a → Eq2 (f a) Q) : Eq2 (x >>= f) Q := .mk fun m n hA ↦ by
  rw [Execute.MachineM.bind_apply, Execute.MachineM.bind_apply]
  have := hx.out m n hA
  revert this
  rcases x m with e | ⟨a, m1⟩ <;> rcases x n with e' | ⟨b, n1⟩
  · exact id
  · exact False.elim
  · exact False.elim
  · rintro ⟨h1, h2, h3⟩
    obtain rfl : a = b := h1
    exact (hf a h2).out m1 n1 h3

private theorem Eq2.pure_bind {a : α} {f : α → MachineM (Mem GPow) β} (h : Eq2 (f a) Q) : Eq2 ((Pure.pure a : MachineM (Mem GPow) α) >>= f) Q := by
  rw [LawfulMonad.pure_bind]
  exact h

private theorem Eq2.map {x : MachineM (Mem GPow) α} {f : α → β} (hx : Eq2 x P) (hf : ∀ a, P a → Q (f a)) : Eq2 (f <$> x) Q := .mk fun m n hA ↦ by
  rw [Execute.MachineM.map_apply, Execute.MachineM.map_apply]
  have := hx.out m n hA
  revert this
  rcases x m with e | ⟨a, m1⟩ <;> rcases x n with e' | ⟨b, n1⟩
  · exact id
  · exact False.elim
  · exact False.elim
  · rintro ⟨h1, h2, h3⟩
    obtain rfl : a = b := h1
    exact ⟨rfl, hf a h2, h3⟩

private theorem Keep2.forM {f : γ → MachineM (Mem GPow) PUnit} (hf : ∀ a, Keep2 (f a)) : ∀ l : List γ, Keep2 (l.forM f)
  | [] => Eq2.pure trivial
  | a :: l => Eq2.bind (hf a) fun _ _ ↦ Keep2.forM hf l

private theorem Eq2.foldlM {f : β → γ → MachineM (Mem GPow) β} (hf : ∀ b a, Q b → Eq2 (f b a) Q) : ∀ (l : List γ) (b : β), Q b → Eq2 (l.foldlM f b) Q
  | [], _, h => Eq2.pure h
  | a :: l, b, h => by
    rw [List.foldlM_cons]
    exact Eq2.bind (hf b a h) fun _ h' ↦ Eq2.foldlM hf l _ h'

private theorem Keep2.mapM {f : γ → MachineM (Mem GPow) β} (hf : ∀ a, Keep2 (f a)) : ∀ l : List γ, Keep2 (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Eq2.pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact Eq2.bind (hf a) fun _ _ ↦ Eq2.bind (Keep2.mapM hf l) fun _ _ ↦ Eq2.pure trivial

/-! ## The operations -/

/-- An operation that cannot fail. -/
private theorem of_ok {op : Mem GPow → α × Mem GPow} (h : ∀ m n, A m n → (op m).1 = (op n).1 ∧ A (op m).2 (op n).2) : Keep2 (fun m ↦ (.ok (op m) : Except Fault (α × Mem GPow))) :=
  .mk fun m n hA ↦ ⟨(h m n hA).1, trivial, (h m n hA).2⟩

/-- An operation that fails with a conflict alone, from memories alike in either order. -/
private theorem of_put {op : Mem GPow → Except Fault (Mem GPow)} (he : ∀ m e, op m = .error e → e.IsConflict)
    (h : ∀ {m n n'}, A m n → op n = .ok n' → ∃ m', op m = .ok m' ∧ A m' n') : Keep2 (fun m ↦ (op m).map (((), ·) : Mem GPow → Unit × Mem GPow)) := .mk fun m n hA ↦ by
  show Res _ ((op m).map _) ((op n).map _)
  rcases hn : op n with e | n'
  · rcases hm : op m with e' | m'
    · have h1 := he n e hn
      have h2 := he m e' hm
      show e'.code = e.code
      revert h1 h2
      cases e <;> cases e' <;> simp [Fault.IsConflict, Fault.code]
    · have hs : A n m := (Alike.symm (s := (m, (⟨0, 0, 0, 0, #[], fun _ ↦ 0⟩ : Run), #[])) (t := (n, (⟨0, 0, 0, 0, #[], fun _ ↦ 0⟩ : Run), #[])) ⟨hA, rfl⟩).1
      obtain ⟨n', h1, -⟩ := h hs hm
      cases hn.symm.trans h1
  · obtain ⟨m', h1, h2⟩ := h hA hn
    rw [h1]
    exact ⟨rfl, trivial, h2⟩

private theorem not_esc {n : Mem GPow} (h : n.g.Inv) : ¬ Esc (fun _ _ ↦ False) n := by
  rintro (⟨_, _, h, -⟩ | h')
  · exact h
  · exact not_over h h'

private theorem ensureS_eq2 (c : Nat) : Keep2 (ensureS c) := of_ok (op := fun m : Mem GPow ↦ ((), m.ensure c)) fun _ _ h ↦ ⟨rfl, h.ensure c⟩
private theorem writtenS_eq2 (c : Nat) : Keep2 (writtenS c) := of_ok (op := fun m : Mem GPow ↦ (m.isWritten c, m)) fun _ _ h ↦ ⟨h.isWritten c, h⟩
private theorem getS_eq2 (c : Nat) : Keep2 (getS c) := of_ok (op := fun m : Mem GPow ↦ (m.word c, m)) fun _ _ h ↦ ⟨h.word c, h⟩
private theorem readS_eq2 (c : Nat) : Keep2 (readS c) := of_ok (op := fun m : Mem GPow ↦ ((m.read c).1, (m.read c).2.2)) fun _ _ h ↦ h.read c
private theorem bumpS_eq2 (c : Nat) : Keep2 (bumpS c) := of_ok (op := fun m : Mem GPow ↦ ((), (m.bump c).2)) fun _ _ h ↦ ⟨rfl, h.bump c⟩
private theorem rowS_eq2 (t : Nat) : Keep2 (rowS t) := of_ok (op := fun m : Mem GPow ↦ ((), m)) fun _ _ h ↦ ⟨rfl, h⟩
private theorem gNoteS_eq2 {k : Nat} (hk : k < maxIndex) : Keep2 (gNoteS k) := of_ok (op := fun m : Mem GPow ↦ ((), m.gNote k)) fun _ _ h ↦
  ⟨rfl, h.setG (h.tableM.note hk).1 (h.tableN.note hk).1⟩
private theorem gGrowS_eq2 {k : Nat} (hk : k < maxIndex) : Keep2 (gGrowS k) := of_ok (op := fun m : Mem GPow ↦ ((), m.gGrow k)) fun _ _ h ↦
  ⟨rfl, h.setG (h.tableM.growTo hk).1 (h.tableN.growTo hk).1⟩
private theorem gNotePowS_eq2 {k : Nat} (hk : k < maxIndex) : Keep2 (gNotePowS k) := of_ok (op := fun m : Mem GPow ↦ ((m.gNote k).gPow k, m.gNote k)) fun _ _ h ↦
  ⟨(LawfulGPowTable.pow_note (T := GPow) h.tableM hk).trans (LawfulGPowTable.pow_note (T := GPow) h.tableN hk).symm, h.setG (h.tableM.note hk).1 (h.tableN.note hk).1⟩
private theorem gGrowPowS_eq2 {k : Nat} (hk : k < maxIndex) : Keep2 (gGrowPowS k) := of_ok (op := fun m : Mem GPow ↦ ((m.gGrow k).gPow k, m.gGrow k)) fun _ _ h ↦
  ⟨(LawfulGPowTable.pow_growTo (T := GPow) h.tableM hk).trans (LawfulGPowTable.pow_growTo (T := GPow) h.tableN hk).symm, h.setG (h.tableM.growTo hk).1 (h.tableN.growTo hk).1⟩

private theorem putS_eq2 (c : Nat) (v : E) : Keep2 (putS c v) := of_put (op := fun m ↦ m.put c v) (fun _ _ ↦ Execute.Mem.put_error) fun h hp ↦
  (h.put hp).resolve_left (not_esc (by rw [put_g hp]; exact h.tableN))

private theorem derefCellS_eq2 (a b : Nat) : Keep2 (derefCellS a b) := of_put (op := fun m ↦ m.derefCell a b) (fun _ _ ↦ Execute.Mem.derefCell_error) fun {_ n _} h hp ↦
  (h.derefCell hp).resolve_left (not_esc (by
    rcases derefCell_cases hp with ⟨-, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, rfl⟩
    · rw [put_g h1]; exact h.tableN
    · rw [put_g h1]; exact h.tableN
    · show ((n.linkTo a b).linkTo b a).g.Inv
      rw [linkTo_g, linkTo_g]; exact h.tableN))

section Log

/-! Over any table, as in `Table.lean`: on `GPow` itself the kernel would compare unfolded `logBelow`s. -/

variable {T : Type} [GPowTable T] {m : Mem T}

private theorem gLogBelowS_eq (x : K) (b : Nat) (m : Mem T) : gLogBelowS x b m = .ok (Machine.gLogBelow m x b) := rfl

private theorem gLogBelow_out [LawfulGPowTable T] {x : K} {b : Nat} (hm : LawfulGPowTable.Inv m.g) (hb : b ≤ maxIndex) :
    LawfulGPowTable.Inv (Machine.gLogBelow m x b).2.g ∧ (Machine.gLogBelow m x b).1 = Execute.dlogBelow x b := gLogBelowS_ok hm hb rfl

end Log

private theorem gLogBelowS_eq2 (x : K) {b : Nat} (hb : b ≤ maxIndex) : Eq2 (gLogBelowS x b) fun o ↦ ∀ k, o = some k → k < b := .mk fun m n h ↦ by
  rw [gLogBelowS_eq, gLogBelowS_eq]
  obtain ⟨h1, h2⟩ := gLogBelow_out (T := GPow) (x := x) h.tableM hb
  obtain ⟨h3, -⟩ := gLogBelow_out (T := GPow) (x := x) h.tableN hb
  obtain ⟨h4, h5⟩ := ((twin_simulates (Z := fun _ _ ↦ False) (pre := #[])).gLogBelow m n x b hb h).resolve_left (not_esc h3)
  refine ⟨h4, fun k hk ↦ ?_, h5⟩
  have h6 := h2.symm.trans hk
  unfold Execute.dlogBelow at h6
  exact List.mem_range.1 (List.mem_of_find?_eq_some h6)

private theorem maxCells_lt : maxCells < maxIndex := Nat.pow_lt_pow_right (by decide) (by decide)

private theorem gLogOrS_eq2 (x : K) {b : Nat} (hb : b ≤ maxIndex) (f : Fault) : Eq2 (gLogOrS x b f) (· < b) := by
  unfold gLogOrS
  refine Eq2.bind (gLogBelowS_eq2 x hb) fun o ho ↦ ?_
  cases o with
  | none => exact Eq2.throw _
  | some k => exact Eq2.pure (ho k rfl)

private theorem putCountedS_eq2 (c : Nat) (v : E) : Keep2 (putCountedS c v) := Eq2.bind (putS_eq2 c v) fun _ _ ↦ bumpS_eq2 c

private theorem runAt_eq2 (b o len : Nat) : Eq2 (MonadLiftT.monadLift (runAt b o len) : MachineM (Mem GPow) Nat) (· + len ≤ maxCells) := Eq2.lift fun _ h ↦ CellsSmall.runAt_ok h
private theorem cellAt_eq2 (b o : Nat) : Eq2 (MonadLiftT.monadLift (cellAt b o) : MachineM (Mem GPow) Nat) (· < maxCells) := Eq2.lift fun _ h ↦ CellsSmall.cellAt_ok h
private theorem lift_eq2 (x : Except Fault α) : Keep2 (MonadLiftT.monadLift x) := Eq2.lift fun _ _ ↦ trivial

private theorem heapBaseS_eq2 (c : Nat) : Keep2 (heapBaseS c) := by
  unfold heapBaseS
  exact Eq2.bind (getS_eq2 c) fun _ _ ↦ Eq2.bind (lift_eq2 _) fun _ _ ↦ (gLogOrS_eq2 _ maxCells_lt.le _).mono fun _ _ ↦ trivial

private theorem bitsBaseS_eq2 (fp : Nat) (d : Exec.BitsDest) (len : Nat) : Keep2 (bitsBaseS fp d len) := by
  unfold bitsBaseS
  split
  · exact lift_eq2 _
  · exact Eq2.bind (lift_eq2 _) fun _ _ ↦ Eq2.bind (heapBaseS_eq2 _) fun _ _ ↦ lift_eq2 _

private theorem putRunS_eq2 (b : Nat) (vs : List E) : Keep2 (putRunS b vs) := by
  unfold putRunS
  exact Keep2.forM (fun _ ↦ putS_eq2 _ _) _

private theorem putEachS_eq2 (b n : Nat) (f : Nat → E) : Keep2 (putEachS b n f) := by
  unfold putEachS
  exact Keep2.forM (fun _ ↦ putS_eq2 _ _) _

private theorem log2CeilWordS_eq2 (b nbits : Nat) : Keep2 (log2CeilWordS b nbits) := by
  unfold log2CeilWordS
  exact Eq2.foldlM (Q := fun _ ↦ True) (fun _ _ _ ↦ Eq2.bind (getS_eq2 _) fun _ _ ↦ Eq2.pure trivial) _ _ trivial

/-! ## The hints -/

/-- The run after a hint: in the address space, at the same `pc`. -/
private abbrev HintOk (r r' : Run) : Prop := RunOk r' ∧ r'.pc = r.pc

private theorem allocateS_eq2 {r : Run} (hr : RunOk r) (ptr size : Nat) : Eq2 (allocateS r ptr size) (HintOk r) := by
  unfold allocateS
  refine Eq2.bind (cellAt_eq2 _ _) fun cell _ ↦ Eq2.bind (runAt_eq2 _ _ _) fun nf hnf ↦ ?_
  have hnf' : nf ≤ maxCells := hnf
  refine Eq2.bind (gGrowS_eq2 (hnf'.trans_lt maxCells_lt)) fun _ _ ↦ Eq2.bind (gNotePowS_eq2 (hr.2.trans_lt maxCells_lt)) fun _ _ ↦ ?_
  dsimp only
  split
  · exact Eq2.bind (ensureS_eq2 _) fun _ _ ↦ Eq2.bind (putS_eq2 _ _) fun _ _ ↦ Eq2.pure ⟨⟨hr.1, hnf'⟩, rfl⟩
  · exact Eq2.bind (putS_eq2 _ _) fun _ _ ↦ Eq2.pure ⟨⟨hr.1, hnf'⟩, rfl⟩

/-- One step of `tab`: a combinator, an operation, or a split. -/
local syntax "tstep" : tactic

set_option hygiene false in
local macro_rules | `(tactic| tstep) => `(tactic| first
  | with_reducible exact Eq2.pure trivial | with_reducible exact Eq2.throw _
  | with_reducible refine Eq2.pure ?_
  | with_reducible exact getS_eq2 _
  | with_reducible exact allocateS_eq2 hr _ _
  | with_reducible exact rowS_eq2 _
  | with_reducible exact putS_eq2 _ _
  | with_reducible exact putEachS_eq2 _ _ _
  | with_reducible exact derefCellS_eq2 _ _
  | with_reducible refine Eq2.bind (cellAt_eq2 _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (runAt_eq2 _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (bitsBaseS_eq2 _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (gLogOrS_eq2 _ maxCells_lt.le _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (heapBaseS_eq2 _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (log2CeilWordS_eq2 _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (getS_eq2 _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (writtenS_eq2 _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (gNoteS_eq2 (lt_trans (by assumption) maxCells_lt)) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (gGrowPowS_eq2 (lt_trans (by assumption) maxCells_lt)) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (gNotePowS_eq2 (by omega)) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (rowS_eq2 _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (readS_eq2 _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (putS_eq2 _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (bumpS_eq2 _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (putCountedS_eq2 _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (putEachS_eq2 _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (putRunS_eq2 _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (derefCellS_eq2 _ _) fun _ _ ↦ ?_
  | with_reducible refine Eq2.bind (gLogBelowS_eq2 _ maxCells_lt.le) fun _ _ ↦ ?_
  | with_reducible refine Eq2.pure_bind ?_
  | with_reducible refine Eq2.bind (lift_eq2 _) fun _ _ ↦ ?_
  | split
  | dsimp only
  | exact ⟨hr, rfl⟩
  | exact hr)

local macro "tab" : tactic => `(tactic| repeat' tstep)

private theorem runHintS_eq2 {r : Run} (hr : RunOk r) (h : RHint) (sid : Nat) : Eq2 (runHintS r h sid) (HintOk r) := by
  cases h with
  | print cell =>
    dsimp only [runHintS]
    refine Eq2.bind (cellAt_eq2 _ _) fun c _ ↦ Eq2.bind (writtenS_eq2 c) fun b _ ↦ ?_
    split
    · exact Eq2.bind (P := fun _ ↦ True) (Eq2.map (getS_eq2 c) fun _ _ ↦ trivial) fun _ _ ↦ Eq2.pure ⟨hr, rfl⟩
    · exact Eq2.pure ⟨hr, rfl⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    -- by the equation: `dsimp only [runHintS]` costs the kernel too deep a recursion here
    rw [runHintS]
    tab
  | _ => dsimp only [runHintS]; tab

/-! ## The instructions -/

private theorem runArithS_eq2 (isXor : Bool) {r : Run} (hr : RunOk r) (a b c : Nat) : Eq2 (runArithS isXor r a b c) RunOk := by
  unfold runArithS
  tab

private theorem keccakReadsS_eq2 : ∀ cs : List Nat, Keep2 (keccakReadsS cs)
  | [] => Eq2.pure trivial
  | c :: cs => by
    unfold keccakReadsS
    refine Eq2.bind (readS_eq2 c) fun _ _ ↦ ?_
    dsimp only
    split
    · exact Eq2.throw _
    · exact Eq2.bind (keccakReadsS_eq2 cs) fun _ _ ↦ Eq2.pure trivial

private theorem keccakWriteS_eq2 (base : Nat) (flags : KeccakFlags) (output : KeccakState) : Keep2 (keccakWriteS base flags output) := by
  unfold keccakWriteS
  split
  · refine Eq2.bind (lift_eq2 _) fun outs _ ↦ Eq2.bind (Keep2.mapM (fun _ ↦ getS_eq2 _) _) fun words _ ↦ Keep2.forM (fun x ↦ ?_) _
    obtain ⟨a, w0, w1⟩ := x
    exact putCountedS_eq2 _ _
  · exact Keep2.forM (fun j ↦ Eq2.bind (lift_eq2 _) fun _ _ ↦ putCountedS_eq2 _ _) _

private theorem runOpS_eq2 {plan : Plan} (hsz : plan.prog.size ≤ maxIndex) (ks : Array KeccakState) {r : Run} (hr : RunOk r) (hpc : r.pc + 2 < maxIndex) (op : Op) :
    Eq2 (runOpS plan ks r op) fun x ↦ RunOk x.1 := by
  have hfp : r.fp < maxIndex := hr.1.trans maxCells_lt
  cases op with
  | xor a b c => dsimp only [runOpS]; exact Eq2.bind (runArithS_eq2 true hr a b c) fun _ h ↦ Eq2.pure h
  | mul a b c => dsimp only [runOpS]; exact Eq2.bind (runArithS_eq2 false hr a b c) fun _ h ↦ Eq2.pure h
  | set o k => dsimp only [runOpS]; tab
  | deref o1 o2 o3 mode => cases mode <;> (dsimp only [runOpS]; tab)
  | jump oc od of =>
    dsimp only [runOpS]
    tab
    exact Eq2.bind (gLogOrS_eq2 _ hsz _) fun _ _ ↦ Eq2.bind (gLogOrS_eq2 _ maxCells_lt.le _) fun _ hf ↦ Eq2.pure (P := fun x : Run × Array KeccakState ↦ RunOk x.1) ⟨hf, hr.2⟩
  | keccak mo tail b8 cap out x flags =>
    dsimp only [runOpS]
    refine Eq2.bind (lift_eq2 _) fun cells _ ↦ Eq2.bind (keccakReadsS_eq2 cells) fun reads _ ↦ ?_
    split
    · exact Eq2.bind (lift_eq2 _) fun _ _ ↦ Eq2.bind (keccakWriteS_eq2 _ _ _) fun _ _ ↦ Eq2.bind (rowS_eq2 5) fun _ _ ↦ Eq2.pure hr
    · exact Eq2.throw _

/-! ## A pass, and the walk -/

public section

variable {plan : Plan} {s t u : WalkState GPow}

/-- **A pass that fails, fails from each state alike**, with the same `pc` and code. -/
theorem step_alike (hsz : plan.prog.size + 1 < maxIndex) (h : Alike t s) (hr : RunOk s.2.1) (hh : (execInterp plan).head s = .ok false) {e : ExecError} (hs : (execInterp plan).step s = .error e) :
    ∃ e', (execInterp plan).step t = .error e' ∧ e'.pc = e.pc ∧ e'.fault.code = e.fault.code := by
  obtain ⟨m, r, ks⟩ := t
  obtain ⟨n, r', ks'⟩ := s
  obtain ⟨hA, he⟩ := h
  cases he
  have hpc : r.pc + 2 < maxIndex := by
    change walkHead plan r = .ok false at hh
    unfold walkHead at hh
    dsimp only at hh
    split at hh
    · cases hh
    · split at hh
      · cases hh
      · have : maxIndex = 2 ^ 30 := rfl
        omega
  have hE : Eq2 (stepAtS plan ks r) fun x ↦ RunOk x.1 := by
    unfold stepAtS
    refine Eq2.bind (Eq2.foldlM (Q := HintOk r) (fun b a hb ↦ ?_) _ r ⟨hr, rfl⟩) fun r1 h1 ↦ ?_
    · exact (runHintS_eq2 hb.1 a.1 a.2).mono fun _ h ↦ ⟨h.1, h.2.trans hb.2⟩
    · refine Eq2.bind (gGrowS_eq2 (max_lt (by rw [h1.2]; exact hpc) (h1.1.1.trans maxCells_lt))) fun _ _ ↦ ?_
      dsimp only
      with_reducible refine runOpS_eq2 (by omega) ks ?_ ?_ _
      · exact h1.1
      · show r1.pc + 2 < maxIndex
        rw [h1.2]
        exact hpc
  replace hs : walkStepM plan ks n r = .error e := (walkStep_eq_M _ _ _ _).trans hs
  suffices hx : ∃ e', walkStepM plan ks m r = .error e' ∧ e'.pc = e.pc ∧ e'.fault.code = e.fault.code from
    let ⟨e', h1, h2⟩ := hx; ⟨e', (walkStep_eq_M _ _ _ _).symm.trans h1, h2⟩
  have := hE.out m n hA
  unfold walkStepM at hs ⊢
  by_cases hc : maxSteps ≤ r.steps
  · have h1 : ∀ k : Mem GPow, (maxSteps ≤ r.steps ∨ Machine.abandoned k = true) := fun _ ↦ .inl hc
    simp only [h1, ↓reduceIte] at hs ⊢
    cases hs
    exact ⟨_, rfl, rfl, rfl⟩
  · have h1 : ∀ k : Mem GPow, ¬ (maxSteps ≤ r.steps ∨ Machine.abandoned k = true) := fun _ hx ↦ hx.elim hc (fun h ↦ nomatch h)
    simp only [h1, ↓reduceIte] at hs ⊢
    revert this
    rcases hn : stepAtS plan ks r n with f | ⟨⟨r1, ks1⟩, n1⟩
    · rw [hn] at hs
      cases hs
      rcases stepAtS plan ks r m with f' | a
      · exact fun h ↦ ⟨_, rfl, rfl, h⟩
      · exact False.elim
    · rw [hn] at hs
      cases hs

/-- A walk that fails passes the rows of a piece to a state where the head or the step fails. -/
private theorem walk_fails {e : ExecError} (prog : LeanIsaProgram) (hw : Walk (execInterp plan) .never s (.error e)) :
    ∃ u rs, ReachRows (execInterp plan) (serialRow plan prog) s u rs ∧ ((execInterp plan).head u = .error e ∨ (execInterp plan).head u = .ok false ∧ (execInterp plan).step u = .error e) := by
  generalize hx : (Except.error e : Except ExecError (Bool × WalkState GPow)) = x at hw
  induction hw with
  | halt => cases hx
  | stopped => cases hx
  | fault h => cases hx; exact ⟨_, _, .refl _, .inl h⟩
  | fail h1 _ h2 => cases hx; exact ⟨_, _, .refl _, .inr ⟨h1, h2⟩⟩
  | next h1 _ h2 _ ih =>
    obtain ⟨u, rs, h3, h4⟩ := ih hx
    exact ⟨u, _, .step h1 h2 h3, h4⟩

/-- **The serial walk fails from each of two states alike, or from none**, with the same `pc` and code. -/
theorem Alike.fails (h : Alike t s) (hsz : plan.prog.size + 1 < maxIndex) (prog : LeanIsaProgram) (hr : RunOk s.2.1) {e : ExecError} (hw : Walk (execInterp plan) .never s (.error e)) :
    ∃ e', Walk (execInterp plan) .never t (.error e') ∧ e'.pc = e.pc ∧ e'.fault.code = e.fault.code := by
  obtain ⟨u, rs, h1, h2⟩ := walk_fails prog hw
  obtain ⟨t', h3, h4, h5⟩ := h.reach hsz prog hr h1
  have key : ∀ {e'}, Walk (execInterp plan) .never t' (.error e') → Walk (execInterp plan) .never t (.error e') := fun {e'} hx ↦ by
    have hR := h3.reaches
    clear h h3 h4 h5
    induction hR with
    | refl => exact hx
    | step a b _ ih => exact .next a rfl b (ih hx)
  rcases h2 with h2 | ⟨h2, h6⟩
  · exact ⟨e, key (.fault (h4.head.trans h2)), rfl, rfl⟩
  · obtain ⟨e', h7, h8⟩ := step_alike hsz h4 h5 h2 h6
    exact ⟨e', key (.fail (h4.head.trans h2) rfl h7), h8⟩

variable (hsz : plan.prog.size + 1 < maxIndex) (prog : LeanIsaProgram)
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

/-- **A run with segments does not halt where the serial walk fails.** -/
theorem loops_none (C : Exec.Ctx) {threads : Nat} {y : WalkState GPow} {rows : List Trace.CountRow} (h1 : Good s.1) (h2 : s.1.g.Inv) (h3 : RunOk s.2.1) {e : ExecError}
    (hw : Walk (execInterp plan) .never s (.error e)) : ¬ LoopsRows plan prog threads s y rows := fun h ↦ by
  obtain ⟨z, h4, -, h5⟩ := loops_alike hsz prog C h (Alike.refl h1 h2) h3
  cases Walk.det (ReachRows.walkRows h4 h5).1 hw

/-- **An error of a run with segments is the serial walk's**: the same `pc`, the same code. -/
theorem loops_code (C : Exec.Ctx) {threads : Nat} {err : ExecError} (h : Loops (execDriver plan) (segMachine plan) threads s (.error err)) :
    Good s.1 → s.1.g.Inv → RunOk s.2.1 → ∀ {e : ExecError}, Walk (execInterp plan) .never s (.error e) → err.pc = e.pc ∧ err.fault.code = e.fault.code := by
  have hpiece : ∀ {s u : WalkState GPow} {e : ExecError}, Reaches (execInterp plan) s u → Good s.1 → s.1.g.Inv → RunOk s.2.1 → Walk (execInterp plan) .never s (.error e) →
      Good u.1 ∧ u.1.g.Inv ∧ RunOk u.2.1 ∧ Walk (execInterp plan) .never u (.error e) := fun h h1 h2 h3 hw ↦
    ⟨reaches_good h h1, (reaches_table hsz h h2 h3).1, (reaches_table hsz h h2 h3).2, Reaches.never h hw⟩
  generalize hr : (Except.error err : Except ExecError (Option (WalkState GPow))) = r at h
  induction h with
  | fault hw =>
    intro _ _ _ e hy
    cases hr
    cases Walk.det (hw.never_of_error) hy
    exact ⟨rfl, rfl⟩
  | done => cases hr
  | err hw hb =>
    intro h1 h2 h3 e hy
    cases hr
    obtain ⟨q, hq, ho⟩ := hb
    rcases q with o | ⟨p, n, v⟩
    · cases ho
      have hq' := prep_serial hq
      rw [execDriver_toInterp] at hq'
      cases Walk.det hq' (Reaches.never hw.reaches hy)
      exact ⟨rfl, rfl⟩
    · obtain ⟨d, -, ho⟩ := ho
      cases d <;> cases ho
  | brk => cases hr
  | abort => cases hr
  | cont hw hb _ ih =>
    intro h1 h2 h3 e hy
    obtain ⟨q, hq, ho⟩ := hb
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    rcases q with o | ⟨p, n, v⟩
    · cases ho
      obtain ⟨a, b, c, d⟩ := hpiece (Reaches.trans hw.reaches hq') h1 h2 h3 hy
      exact ih hr a b c d
    · obtain ⟨d, hd, ho⟩ := ho
      cases d with
      | none => cases ho
      | some w =>
        cases ho
        obtain ⟨a, b, c, d⟩ := hpiece (Reaches.trans hw.reaches hq') h1 h2 h3 hy
        obtain ⟨t, h4, h5⟩ := dispatch_alike hsz prog C a b c (ready_of_prep hq) hd
        obtain ⟨-, -, c', d'⟩ := hpiece h4 a b c d
        obtain ⟨e', hy', h6, h7⟩ := h5.symm.fails hsz prog c' d'
        obtain ⟨h8, h9⟩ := ih hr h5.1.goodN h5.1.tableN (h5.symm.runOk c') hy'
        exact ⟨h8.trans h6, h9.trans h7⟩

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.step_alike
#guard_axioms ProverAsm.Model.Segments.Stale.loops_none
#guard_axioms ProverAsm.Model.Segments.Stale.loops_code
