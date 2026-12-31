module

public import ProverAsm.Model.Segments.Stale.Good
public import ProverAsm.Model.Segments.UsedBound
public import ProverAsm.Model.Segments.GPowTable
import ProverAsm.Heavy

/-!
# The serial walk keeps its g-power table good

The walk asks the table for exponents below `MAX_CELLS` and one past the program's length only, so the table stays good (`walkStep_table`), and `fp` stays below `MAX_CELLS` and
`next_free` at most `MAX_CELLS` (`RunOk`). The proof reads the interpreter alone, not the statement's run, so it holds past an unwritten read.

`Over`: a table that covers an exponent from `MAX_INDEX` on. A good table is not one (`not_over`), and no operation makes it smaller (`Over.note`, `.growTo`, `.logBelow`).
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Plan Run WalkState walkHead MachineM Machine Fault Op RHint Stream maxCells maxIndex maxSteps runAt cellAt popStream walkStep walkStep_eq_M walkStepM stepAtS runOpS runHintS
  runArithS keccakReadsS keccakWriteS heapBaseS bitsBaseS putRunS putEachS allocateS log2CeilWordS GPowTable LawfulGPowTable)
open ProverAsm.Model.Execute.Machine (ensureS writtenS getS readS putS bumpS derefCellS rowS gNoteS gGrowS gPowS gNotePowS gGrowPowS gLogBelowS putCountedS gLogOrS)

/-! ## A table past `MAX_INDEX` -/

@[expose] public section

/-- The table covers an exponent from `MAX_INDEX` on. -/
def Over (t : GPow) : Prop := 2 ^ 24 < t.strides.size

/-- `fp` and `next_free` are in the address space. -/
def RunOk (r : Run) : Prop := r.fp < maxCells ∧ r.nextFree ≤ maxCells

end

public section

theorem not_over {t : GPow} (h : t.Inv) : ¬ Over t := Nat.not_lt.2 h.strides_le

private theorem extendLoop_size (step : K) : ∀ (n : Nat) (t : GPow), (GPow.extendLoop step n t).strides.size = t.strides.size + n
  | 0, _ => rfl
  | n + 1, t => by
    unfold GPow.extendLoop
    dsimp only
    rw [extendLoop_size step n]
    simp only [Array.size_push]
    omega

theorem growTo_size (t : GPow) (k : Nat) : (t.growTo k).strides.size = max t.strides.size (k / 64 + 1) := by
  unfold GPow.growTo GPow.extend
  rw [Hints.stride_eq]
  split
  · rw [extendLoop_size]; omega
  · omega

theorem note_size (t : GPow) (k : Nat) : (t.note k).strides.size = max t.strides.size (k / 64 + 1) := by
  rw [← growTo_size]
  -- By `GPow.note.eq_1`: `unfold` here costs the kernel gigabytes, and so does `logMiss` below.
  rw [GPow.note.eq_1]
  split <;> rfl

theorem Over.growTo {t : GPow} (h : Over t) (k : Nat) : Over (t.growTo k) := by
  unfold Over at h ⊢; rw [growTo_size]; exact h.trans_le (le_max_left _ _)

theorem Over.note {t : GPow} (h : Over t) (k : Nat) : Over (t.note k) := by
  unfold Over at h ⊢; rw [note_size]; exact h.trans_le (le_max_left _ _)

theorem over_growTo (t : GPow) {k : Nat} (h : maxIndex ≤ k) : Over (t.growTo k) := by
  unfold Over; rw [growTo_size]; unfold maxIndex at h; omega

theorem over_note (t : GPow) {k : Nat} (h : maxIndex ≤ k) : Over (t.note k) := by
  unfold Over; rw [note_size]; unfold maxIndex at h; omega

theorem Over.logBelow {t : GPow} (h : Over t) (x : K) (b : Nat) : Over (t.logBelow x b).2 := by
  rcases hl : t.lookup x with _ | k
  · rw [GPow.logBelow_of_lookup_none hl, GPow.logMiss.eq_1]
    generalize t.findBelow x b = o
    cases o with
    | none => rw [Option.elim_none]; exact h
    | some k =>
      have h1 := h.note k
      rw [Option.elim_some]
      generalize t.note k = t' at h1 ⊢
      exact h1
  · rw [GPow.logBelow_of_lookup_some hl]; exact h

section Log

/-! The table's operations through memory, over any table: on `GPow` itself the kernel would compare unfolded `logBelow`s. -/

variable {T : Type} [GPowTable T] {m n : Mem T} {x : K} {b : Nat}

/-- `log_below` changes the memory's table alone. -/
theorem gLogBelow_ind {P : Mem T → Prop} {Q : T → Prop} (hQ : Q (GPowTable.logBelow m.g x b).2) (h : ∀ g, Q g → P { m with g := g }) : P (Machine.gLogBelow m x b).2 := h _ hQ

theorem gNote_ind {P : Mem T → Prop} {Q : T → Prop} {k : Nat} (hQ : Q (GPowTable.note m.g k)) (h : ∀ g, Q g → P { m with g := g }) : P (Machine.gNote m k) := h _ hQ

theorem gGrow_ind {P : Mem T → Prop} {Q : T → Prop} {k : Nat} (hQ : Q (GPowTable.growTo m.g k)) (h : ∀ g, Q g → P { m with g := g }) : P (Machine.gGrow m k) := h _ hQ

/-- `log_below` gives the same logarithm from two good tables. -/
theorem gLogBelow_fst [LawfulGPowTable T] (hm : LawfulGPowTable.Inv m.g) (hn : LawfulGPowTable.Inv n.g) (hb : b ≤ maxIndex) :
    (Machine.gLogBelow m x b).1 = (Machine.gLogBelow n x b).1 :=
  (LawfulGPowTable.logBelow_fst hm hb).trans (LawfulGPowTable.logBelow_fst hn hb).symm

theorem gLogBelowS_ok [LawfulGPowTable T] {a : Option Nat} {m' : Mem T} (hm : LawfulGPowTable.Inv m.g) (hb : b ≤ maxIndex) (h : gLogBelowS x b m = .ok (a, m')) :
    LawfulGPowTable.Inv m'.g ∧ a = Execute.dlogBelow x b := by
  have h1 : (Except.ok (Machine.gLogBelow m x b) : Except Fault (Option Nat × Mem T)) = .ok (a, m') := h
  cases h1
  exact ⟨LawfulGPowTable.inv_logBelow hm hb, LawfulGPowTable.logBelow_fst hm hb⟩

end Log

theorem Over.table_note {t : GPow} (h : Over t) (k : Nat) : Over (GPowTable.note t k) := h.note k

theorem Over.table_growTo {t : GPow} (h : Over t) (k : Nat) : Over (GPowTable.growTo t k) := h.growTo k

theorem Over.table_logBelow {t : GPow} (h : Over t) (x : K) (b : Nat) : Over (GPowTable.logBelow t x b).2 := h.logBelow x b

/-! ## Computations that keep the table good -/

variable {α β γ : Type} {P : α → Prop} {Q : β → Prop}

/-- From a good table, where `x` succeeds, a good table, and the result in `Q`. -/
private def Tab (x : MachineM (Mem GPow) α) (Q : α → Prop) : Prop := ∀ m a m', m.g.Inv → x m = .ok (a, m') → m'.g.Inv ∧ Q a

private abbrev Keep (x : MachineM (Mem GPow) α) : Prop := Tab x fun _ ↦ True

private theorem Tab.pure {a : α} (h : P a) : Tab (Pure.pure a) P := by
  intro m _ m' hm hx; cases hx; exact ⟨hm, h⟩

private theorem Tab.throw (e : Fault) : Tab (MonadExcept.throw e : MachineM (Mem GPow) α) P := by
  intro _ _ _ _ h; cases h

private theorem Tab.lift {x : Except Fault α} (h : ∀ a, x = .ok a → P a) : Tab (MonadLiftT.monadLift x) P := by
  intro m a m' hm hx
  cases x with
  | error => cases hx
  | ok => cases hx; exact ⟨hm, h _ rfl⟩

private theorem Tab.bind {x : MachineM (Mem GPow) α} {f : α → MachineM (Mem GPow) β} (hx : Tab x P) (hf : ∀ a, P a → Tab (f a) Q) : Tab (x >>= f) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    obtain ⟨h1, h2⟩ := hx m p.1 p.2 hm hxm
    exact hf p.1 h2 p.2 b m' h1 h

private theorem Tab.pure_bind {a : α} {f : α → MachineM (Mem GPow) β} (h : Tab (f a) Q) : Tab ((Pure.pure a : MachineM (Mem GPow) α) >>= f) Q := by
  rw [LawfulMonad.pure_bind]
  exact h

private theorem Tab.map {x : MachineM (Mem GPow) α} {f : α → β} (hx : Tab x P) (hf : ∀ a, P a → Q (f a)) : Tab (f <$> x) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.map_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    cases h
    exact (hx m p.1 p.2 hm hxm).imp_right (hf p.1)

private theorem Keep.forM {f : γ → MachineM (Mem GPow) PUnit} (hf : ∀ a, Keep (f a)) : ∀ l : List γ, Keep (l.forM f)
  | [] => Tab.pure trivial
  | a :: l => Tab.bind (hf a) fun _ _ ↦ Keep.forM hf l

private theorem Tab.foldlM {f : β → γ → MachineM (Mem GPow) β} (hf : ∀ b a, Q b → Tab (f b a) Q) : ∀ (l : List γ) (b : β), Q b → Tab (l.foldlM f b) Q
  | [], _, h => Tab.pure h
  | a :: l, b, h => by
    rw [List.foldlM_cons]
    exact Tab.bind (hf b a h) fun _ h' ↦ Tab.foldlM hf l _ h'

private theorem Keep.mapM {f : γ → MachineM (Mem GPow) β} (hf : ∀ a, Keep (f a)) : ∀ l : List γ, Keep (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Tab.pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact Tab.bind (hf a) fun _ _ ↦ Tab.bind (Keep.mapM hf l) fun _ _ ↦ Tab.pure trivial

/-! ## The operations -/

/-- A step that cannot fail and leaves a good table. -/
private theorem of_ok {op : Mem GPow → α × Mem GPow} (h : ∀ m, m.g.Inv → (op m).2.g.Inv) : Keep (fun m ↦ (.ok (op m) : Except Fault (α × Mem GPow))) := fun m a m' hm he ↦ by
  have e : m' = (op m).2 := (congrArg Prod.snd (Except.ok.inj he)).symm
  rw [e]
  exact ⟨h m hm, trivial⟩

private theorem ensureS_tab (c : Nat) : Keep (ensureS c) := of_ok (op := fun m : Mem GPow ↦ ((), m.ensure c)) fun m h ↦ by rw [Execute.Mem.g_ensure]; exact h
private theorem writtenS_tab (c : Nat) : Keep (writtenS c) := of_ok (op := fun m : Mem GPow ↦ (m.isWritten c, m)) fun _ h ↦ h
private theorem getS_tab (c : Nat) : Keep (getS c) := of_ok (op := fun m : Mem GPow ↦ (m.word c, m)) fun _ h ↦ h
private theorem readS_tab (c : Nat) : Keep (readS c) := of_ok (op := fun m : Mem GPow ↦ ((m.read c).1, (m.read c).2.2)) fun m h ↦ by rw [Execute.read_g]; exact h
private theorem bumpS_tab (c : Nat) : Keep (bumpS c) := of_ok (op := fun m : Mem GPow ↦ ((), (m.bump c).2)) fun m h ↦ by rw [Execute.bump_g]; exact h
private theorem rowS_tab (t : Nat) : Keep (rowS t) := of_ok (op := fun m : Mem GPow ↦ ((), m)) fun _ h ↦ h
private theorem gNoteS_tab {k : Nat} (hk : k < maxIndex) : Keep (gNoteS k) := of_ok (op := fun m : Mem GPow ↦ ((), m.gNote k)) fun _ h ↦ (h.note hk).1
private theorem gGrowS_tab {k : Nat} (hk : k < maxIndex) : Keep (gGrowS k) := of_ok (op := fun m : Mem GPow ↦ ((), m.gGrow k)) fun _ h ↦ (h.growTo hk).1
private theorem gNotePowS_tab {k : Nat} (hk : k < maxIndex) : Keep (gNotePowS k) := of_ok (op := fun m : Mem GPow ↦ ((m.gNote k).gPow k, m.gNote k)) fun _ h ↦ (h.note hk).1
private theorem gGrowPowS_tab {k : Nat} (hk : k < maxIndex) : Keep (gGrowPowS k) := of_ok (op := fun m : Mem GPow ↦ ((m.gGrow k).gPow k, m.gGrow k)) fun _ h ↦ (h.growTo hk).1

private theorem putS_tab (c : Nat) (v : E) : Keep (putS c v) := fun m _ m' hm h ↦ by
  change (m.put c v).map ((), ·) = _ at h
  rcases h1 : m.put c v with e | m1 <;> rw [h1] at h
  · cases h
  · cases h; exact ⟨by rw [put_g h1]; exact hm, trivial⟩

private theorem derefCellS_tab (a b : Nat) : Keep (derefCellS a b) := fun m _ m' hm h ↦ by
  change (m.derefCell a b).map ((), ·) = _ at h
  rcases h1 : m.derefCell a b with e | m1 <;> rw [h1] at h
  · cases h
  · cases h
    refine ⟨?_, trivial⟩
    rcases derefCell_cases h1 with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, rfl⟩
    · rw [put_g h]; exact hm
    · rw [put_g h]; exact hm
    · show ((m.linkTo a b).linkTo b a).g.Inv
      rw [linkTo_g, linkTo_g]; exact hm

private theorem gLogBelowS_tab (x : K) {b : Nat} (hb : b ≤ maxIndex) : Tab (gLogBelowS x b) fun o ↦ ∀ k, o = some k → k < b := fun m a m' hm h ↦ by
  obtain ⟨h1, h2⟩ := gLogBelowS_ok (T := GPow) hm hb h
  refine ⟨h1, fun k hk ↦ ?_⟩
  have h3 := h2.symm.trans hk
  unfold Execute.dlogBelow at h3
  exact List.mem_range.1 (List.mem_of_find?_eq_some h3)

private theorem maxCells_lt : maxCells < maxIndex := Nat.pow_lt_pow_right (by decide) (by decide)

private theorem gLogOrS_tab (x : K) {b : Nat} (hb : b ≤ maxIndex) (f : Fault) : Tab (gLogOrS x b f) (· < b) := by
  unfold gLogOrS
  refine Tab.bind (gLogBelowS_tab x hb) fun o ho ↦ ?_
  cases o with
  | none => exact Tab.throw _
  | some k => exact Tab.pure (ho k rfl)

private theorem putCountedS_tab (c : Nat) (v : E) : Keep (putCountedS c v) := Tab.bind (putS_tab c v) fun _ _ ↦ bumpS_tab c

private theorem runAt_tab (b o len : Nat) : Tab (MonadLiftT.monadLift (runAt b o len) : MachineM (Mem GPow) Nat) (· + len ≤ maxCells) := Tab.lift fun _ h ↦ CellsSmall.runAt_ok h
private theorem cellAt_tab (b o : Nat) : Tab (MonadLiftT.monadLift (cellAt b o) : MachineM (Mem GPow) Nat) (· < maxCells) := Tab.lift fun _ h ↦ CellsSmall.cellAt_ok h
private theorem lift_tab (x : Except Fault α) : Keep (MonadLiftT.monadLift x) := Tab.lift fun _ _ ↦ trivial

private theorem heapBaseS_tab (c : Nat) : Keep (heapBaseS c) := by
  unfold heapBaseS
  exact Tab.bind (getS_tab c) fun _ _ ↦ Tab.bind (lift_tab _) fun _ _ ↦ fun m a m' hm h ↦ ⟨(gLogOrS_tab _ maxCells_lt.le _ m a m' hm h).1, trivial⟩

private theorem bitsBaseS_tab (fp : Nat) (d : Exec.BitsDest) (len : Nat) : Keep (bitsBaseS fp d len) := by
  unfold bitsBaseS
  split
  · exact lift_tab _
  · exact Tab.bind (lift_tab _) fun _ _ ↦ Tab.bind (heapBaseS_tab _) fun _ _ ↦ lift_tab _

private theorem putRunS_tab (b : Nat) (vs : List E) : Keep (putRunS b vs) := by
  unfold putRunS
  exact Keep.forM (fun _ ↦ putS_tab _ _) _

private theorem putEachS_tab (b n : Nat) (f : Nat → E) : Keep (putEachS b n f) := by
  unfold putEachS
  exact Keep.forM (fun _ ↦ putS_tab _ _) _

private theorem log2CeilWordS_tab (b nbits : Nat) : Keep (log2CeilWordS b nbits) := by
  unfold log2CeilWordS
  exact Tab.foldlM (Q := fun _ ↦ True) (fun _ _ _ ↦ Tab.bind (getS_tab _) fun _ _ ↦ Tab.pure trivial) _ _ trivial

/-! ## The hints -/

/-- The run after a hint: in the address space, at the same `pc`. -/
private abbrev HintOk (r r' : Run) : Prop := RunOk r' ∧ r'.pc = r.pc

private theorem allocateS_tab {r : Run} (hr : RunOk r) (ptr size : Nat) : Tab (allocateS r ptr size) (HintOk r) := by
  unfold allocateS
  refine Tab.bind (cellAt_tab _ _) fun cell _ ↦ Tab.bind (runAt_tab _ _ _) fun nf hnf ↦ ?_
  have hnf' : nf ≤ maxCells := hnf
  refine Tab.bind (gGrowS_tab (hnf'.trans_lt maxCells_lt)) fun _ _ ↦ Tab.bind (gNotePowS_tab (hr.2.trans_lt maxCells_lt)) fun _ _ ↦ ?_
  dsimp only
  split
  · exact Tab.bind (ensureS_tab _) fun _ _ ↦ Tab.bind (putS_tab _ _) fun _ _ ↦ Tab.pure ⟨⟨hr.1, hnf'⟩, rfl⟩
  · exact Tab.bind (putS_tab _ _) fun _ _ ↦ Tab.pure ⟨⟨hr.1, hnf'⟩, rfl⟩

/-- One step of `tab`: a combinator, an operation, or a split. -/
local syntax "tstep" : tactic

set_option hygiene false in
local macro_rules | `(tactic| tstep) => `(tactic| first
  | with_reducible exact Tab.pure trivial | with_reducible exact Tab.throw _
  | with_reducible refine Tab.pure ?_
  | with_reducible exact getS_tab _
  | with_reducible exact allocateS_tab hr _ _
  | with_reducible exact rowS_tab _
  | with_reducible exact putS_tab _ _
  | with_reducible exact putEachS_tab _ _ _
  | with_reducible exact derefCellS_tab _ _
  | with_reducible refine Tab.bind (cellAt_tab _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (runAt_tab _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (bitsBaseS_tab _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (gLogOrS_tab _ maxCells_lt.le _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (heapBaseS_tab _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (log2CeilWordS_tab _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (getS_tab _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (writtenS_tab _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (gNoteS_tab (lt_trans (by assumption) maxCells_lt)) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (gGrowPowS_tab (lt_trans (by assumption) maxCells_lt)) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (gNotePowS_tab (by omega)) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (rowS_tab _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (readS_tab _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (putS_tab _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (bumpS_tab _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (putCountedS_tab _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (putEachS_tab _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (putRunS_tab _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (derefCellS_tab _ _) fun _ _ ↦ ?_
  | with_reducible refine Tab.bind (gLogBelowS_tab _ maxCells_lt.le) fun _ _ ↦ ?_
  | with_reducible refine Tab.pure_bind ?_
  | with_reducible refine Tab.bind (lift_tab _) fun _ _ ↦ ?_
  | split
  | dsimp only
  | exact ⟨hr, rfl⟩
  | exact hr)

local macro "tab" : tactic => `(tactic| repeat' tstep)

private theorem runHintS_tab {r : Run} (hr : RunOk r) (h : RHint) (sid : Nat) : Tab (runHintS r h sid) (HintOk r) := by
  cases h with
  | print cell =>
    dsimp only [runHintS]
    refine Tab.bind (cellAt_tab _ _) fun c _ ↦ Tab.bind (writtenS_tab c) fun b _ ↦ ?_
    split
    · exact Tab.bind (P := fun _ ↦ True) (Tab.map (getS_tab c) fun _ _ ↦ trivial) fun _ _ ↦ Tab.pure ⟨hr, rfl⟩
    · exact Tab.pure ⟨hr, rfl⟩
  | _ => dsimp only [runHintS]; tab

/-- **A hint keeps the table good, the run in the address space and its `pc`.** -/
theorem runHintS_table {r r' : Run} {m m' : Mem GPow} {h : RHint} {sid : Nat} (hm : m.g.Inv) (hr : RunOk r) (hy : runHintS r h sid m = .ok (r', m')) :
    m'.g.Inv ∧ RunOk r' ∧ r'.pc = r.pc :=
  runHintS_tab hr h sid m r' m' hm hy

/-! ## The instructions -/

private theorem runArithS_tab (isXor : Bool) {r : Run} (hr : RunOk r) (a b c : Nat) : Tab (runArithS isXor r a b c) RunOk := by
  unfold runArithS
  tab

private theorem keccakReadsS_tab : ∀ cs : List Nat, Keep (keccakReadsS cs)
  | [] => Tab.pure trivial
  | c :: cs => by
    unfold keccakReadsS
    refine Tab.bind (readS_tab c) fun _ _ ↦ ?_
    dsimp only
    split
    · exact Tab.throw _
    · exact Tab.bind (keccakReadsS_tab cs) fun _ _ ↦ Tab.pure trivial

private theorem keccakWriteS_tab (base : Nat) (flags : KeccakFlags) (output : KeccakState) : Keep (keccakWriteS base flags output) := by
  unfold keccakWriteS
  split
  · refine Tab.bind (lift_tab _) fun outs _ ↦ Tab.bind (Keep.mapM (fun _ ↦ getS_tab _) _) fun words _ ↦ Keep.forM (fun x ↦ ?_) _
    obtain ⟨a, w0, w1⟩ := x
    exact putCountedS_tab _ _
  · exact Keep.forM (fun j ↦ Tab.bind (lift_tab _) fun _ _ ↦ putCountedS_tab _ _) _

private theorem runOpS_tab {plan : Plan} (hsz : plan.prog.size ≤ maxIndex) (ks : Array KeccakState) {r : Run} (hr : RunOk r) (hpc : r.pc + 2 < maxIndex) (op : Op) :
    Tab (runOpS plan ks r op) fun x ↦ RunOk x.1 := by
  have hfp : r.fp < maxIndex := hr.1.trans maxCells_lt
  cases op with
  | xor a b c => dsimp only [runOpS]; exact Tab.bind (runArithS_tab true hr a b c) fun _ h ↦ Tab.pure h
  | mul a b c => dsimp only [runOpS]; exact Tab.bind (runArithS_tab false hr a b c) fun _ h ↦ Tab.pure h
  | set o k => dsimp only [runOpS]; tab
  | deref o1 o2 o3 mode => cases mode <;> (dsimp only [runOpS]; tab)
  | jump oc od of =>
    dsimp only [runOpS]
    tab
    exact Tab.bind (gLogOrS_tab _ hsz _) fun _ _ ↦ Tab.bind (gLogOrS_tab _ maxCells_lt.le _) fun _ hf ↦ Tab.pure (P := fun x : Run × Array KeccakState ↦ RunOk x.1) ⟨hf, hr.2⟩
  | keccak mo tail b8 cap out x flags =>
    dsimp only [runOpS]
    refine Tab.bind (lift_tab _) fun cells _ ↦ Tab.bind (keccakReadsS_tab cells) fun reads _ ↦ ?_
    split
    · exact Tab.bind (lift_tab _) fun _ _ ↦ Tab.bind (keccakWriteS_tab _ _ _) fun _ _ ↦ Tab.bind (rowS_tab 5) fun _ _ ↦ Tab.pure hr
    · exact Tab.throw _

/-- **A pass of the serial walk keeps the table good and the run in the address space.** -/
theorem walkStep_table {plan : Plan} (hsz : plan.prog.size ≤ maxIndex) {ks : Array KeccakState} {m : Mem GPow} {r : Run} {y : Mem GPow × Run × Array KeccakState} (hm : m.g.Inv)
    (hr : RunOk r) (hpc : r.pc + 2 < maxIndex) (hy : walkStep plan ks m r = .ok y) : y.1.g.Inv ∧ RunOk y.2.1 := by
  replace hy := (walkStep_eq_M plan ks m r).trans hy
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      have hs : Tab (stepAtS plan ks r) fun x ↦ RunOk x.1 := by
        unfold stepAtS
        refine Tab.bind (Tab.foldlM (Q := HintOk r) (fun b a hb ↦ ?_) _ r ⟨hr, rfl⟩) fun r1 h1 ↦ ?_
        · exact fun m1 a1 m2 h h' ↦ (runHintS_tab hb.1 a.1 a.2 m1 a1 m2 h h').imp_right fun h ↦ ⟨h.1, h.2.trans hb.2⟩
        · refine Tab.bind (gGrowS_tab (max_lt (by rw [h1.2]; exact hpc) (h1.1.1.trans maxCells_lt))) fun _ _ ↦ ?_
          dsimp only
          with_reducible refine runOpS_tab hsz ks ?_ ?_ _
          · exact h1.1
          · show r1.pc + 2 < maxIndex
            rw [h1.2]
            exact hpc
      have g := hs m (r', ks') m' hm heq
      exact ⟨g.1, g.2⟩

/-- **A serial piece keeps the table good and the run in the address space.** -/
theorem reaches_table {plan : Plan} (hsz : plan.prog.size + 1 < maxIndex) {s t : WalkState GPow} (h : Reaches (execInterp plan) s t) :
    s.1.g.Inv → RunOk s.2.1 → t.1.g.Inv ∧ RunOk t.2.1 := by
  induction h with
  | refl => exact fun h1 h2 ↦ ⟨h1, h2⟩
  | @step s s1 t hh hst _ ih =>
    intro h1 h2
    have hpc : s.2.1.pc + 2 < maxIndex := by
      change walkHead plan s.2.1 = .ok false at hh
      unfold walkHead at hh
      dsimp only at hh
      split at hh
      · cases hh
      · split at hh
        · cases hh
        · have : maxIndex = 2 ^ 30 := rfl
          omega
    obtain ⟨h3, h4⟩ := walkStep_table (by omega) h1 h2 hpc (y := s1) hst
    exact ih h3 h4

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.walkStep_table
