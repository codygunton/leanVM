module

public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.RowsPc
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.EmitKeccak
import ProverAsm.Heavy

/-!
# A segment's fixups are its rows' reads of other segments' cells

`finish` adds each fixup's delta to a count of a row. Which counts: `segWalk_fixups` says that a segment's
fixups are, in the order of its rows, one for each cell of the row's emit that is not the segment's own, at
the cell's place among the emit's cells, in the row that the table's count then names.

- `Lays I s x L`: over any machine, `I` a family of facts by the trail `s` (the cells counted since the last
  row, the rows pushed with theirs): `x` takes the trail `s` to `L a`;
- `walkStepE_lays`: a pass leaves one row pushed, of its instruction's table, with its emit's cells in order;
- `segRows_cells`: a row's emit names at most as many cells as its instruction counts;
- `Trail`: the fixups, the pending counts, their number and the rows of a segment, by the trail.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Cell ExecError GPowTable MachineM Machine Fault Op RHint ResS
  walkStepM walkStepE stepAtE runOpE passEmit walkStepE_of_M runHintS runArithS keccakReadsS keccakWriteE
  heapBaseS bitsBaseS putRunS putEachS allocateS log2CeilWordS keccakInputOf placeValue except_mapM_map
  cellAt cellAt_ok' PassRow walkHead hints_pc)
open ProverAsm.Model.Execute.Machine (ensureS writtenS getS readS putS bumpS derefCellS rowS gNoteS
  gGrowS gPowS gNotePowS gGrowPowS gLogBelowS putCountedS gLogOrS)

@[expose] public section

/-- The table an instruction pushes its row on. -/
def opTable : Op → Nat
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The cells counted since the last row; the rows pushed, each its table and its cells. -/
abbrev TrailSt : Type := List Nat × List (Nat × List Nat)

/-- **The machine's operations on the family `I`**: a read and a `bump` count their cell, a row takes the
counted cells, every other operation leaves the trail. -/
structure Trails {M : Type} [Machine M] (I : TrailSt → M → Prop) : Prop where
  ensure : ∀ {s} m c, I s m → I s (Machine.ensure m c)
  written : ∀ {s} m c, I s m → I s (Machine.written m c).2
  get : ∀ {s} m c, I s m → I s (Machine.get m c).2
  read : ∀ {l r} m c, I (l, r) m → I (l ++ [c], r) (Machine.read m c).2.2
  put : ∀ {s} m c v m', I s m → Machine.put m c v = .ok m' → I s m'
  bump : ∀ {l r} m c, I (l, r) m → I (l ++ [c], r) (Machine.bump m c).2
  derefCell : ∀ {s} m a b m', I s m → Machine.derefCell m a b = .ok m' → I s m'
  row : ∀ {l r} m t, I (l, r) m → I ([], r ++ [(t, l)]) (Machine.row m t)
  gNote : ∀ {s} m k, I s m → I s (Machine.gNote m k)
  gGrow : ∀ {s} m k, I s m → I s (Machine.gGrow m k)
  gPow : ∀ {s} m k, I s m → I s (Machine.gPow m k).2
  gLogBelow : ∀ {s} m x b, I s m → I s (Machine.gLogBelow m x b).2

/-- **`x` takes the trail `s` to `L a`.** -/
def Lays {M : Type} (I : TrailSt → M → Prop) {α : Type} (s : TrailSt) (x : MachineM M α) (L : α → TrailSt) :
    Prop :=
  ∀ m a m', I s m → x m = .ok (a, m') → I (L a) m'

end

section Generic

variable {M : Type} {I : TrailSt → M → Prop} {α β : Type}

namespace Lays

variable {s s' : TrailSt} {L : β → TrailSt}

theorem pure {b : β} (h : L b = s) : Lays I s (Pure.pure b : MachineM M β) L := by
  intro m a m' hm e
  cases e
  rw [h]
  exact hm

theorem throw (e : Fault) : Lays I s (MonadExcept.throw e : MachineM M β) L := by
  intro _ _ _ _ h; cases h

theorem bind {P : α → Prop} {x : MachineM M α} {f : α → MachineM M β} (hx : Lays I s x fun _ ↦ s')
    (hP : ResS P x) (hf : ∀ a, P a → Lays I s' (f a) L) : Lays I s (x >>= f) L := by
  intro m b m' hm h
  rw [Execute.MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    exact hf p.1 (hP m p.1 p.2 hxm) p.2 b m' (hx m p.1 p.2 hm hxm) h

theorem seq {x : MachineM M α} {f : α → MachineM M β} (hx : Lays I s x fun _ ↦ s')
    (hf : ∀ a, Lays I s' (f a) L) : Lays I s (x >>= f) L :=
  bind hx (ResS.triv x) fun a _ ↦ hf a

/-- A computation that leaves the trail, then the rest. -/
theorem quiet {x : MachineM M α} {f : α → MachineM M β} (hx : Lays I s x fun _ ↦ s)
    (hf : ∀ a, Lays I s (f a) L) : Lays I s (x >>= f) L := seq hx hf

theorem of_lift (x : Except Fault α) : Lays I s (MonadLiftT.monadLift x : MachineM M α) fun _ ↦ s := by
  intro m a m' hm h
  cases x with
  | error => cases h
  | ok => cases h; exact hm

theorem cell {b o : Nat} {f : Nat → MachineM M β} (hf : Lays I s (f (b + o)) L) :
    Lays I s ((MonadLiftT.monadLift (cellAt b o) : MachineM M Nat) >>= f) L :=
  bind (of_lift _) (ResS.lift _) fun a h ↦ by rw [cellAt_ok' h]; exact hf

theorem foldlM {γ : Type} {f : β → γ → MachineM M β} (hf : ∀ b a, Lays I s (f b a) fun _ ↦ s) :
    ∀ (xs : List γ) (b : β), Lays I s (xs.foldlM f b) fun _ ↦ s
  | [], _ => pure rfl
  | a :: xs, b => seq (hf b a) fun b' ↦ foldlM hf xs b'

theorem forM_quiet {γ : Type} {f : γ → MachineM M PUnit} (hf : ∀ a, Lays I s (f a) fun _ ↦ s) :
    ∀ xs : List γ, Lays I s (xs.forM f) fun _ ↦ s
  | [] => pure rfl
  | a :: xs => seq (hf a) fun _ ↦ forM_quiet hf xs

/-- A loop whose passes count one cell each. -/
theorem forM {γ : Type} {f : γ → MachineM M PUnit} {cell : γ → Nat} {r : List (Nat × List Nat)}
    (hf : ∀ a l, Lays I (l, r) (f a) fun _ ↦ (l ++ [cell a], r)) :
    ∀ (xs : List γ) (l : List Nat), Lays I (l, r) (xs.forM f) fun _ ↦ (l ++ xs.map cell, r)
  | [], l => pure (by rw [List.map_nil, List.append_nil])
  | a :: xs, l => seq (hf a l) fun _ ↦ by
    have h := forM hf xs (l ++ [cell a])
    rwa [List.append_assoc, List.singleton_append] at h

end Lays

private theorem ok_snd {m' : M} {a : α} {p : α × M}
    (h : (Except.ok p : Except Fault _) = .ok (a, m')) : m' = p.2 :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

theorem lays_discard {s : TrailSt} {x : MachineM M α} (h : Lays I s x fun _ ↦ s) :
    Lays I s (Functor.discard x) fun _ ↦ s := by
  intro m b m' hm e
  rw [Execute.MachineM.discard_apply] at e
  cases hxm : x m with
  | error => rw [hxm] at e; cases e
  | ok p => rw [hxm] at e; cases e; exact h m p.1 p.2 hm hxm

section Ops

variable [Machine M] (hT : Trails I) {s : TrailSt} {l : List Nat} {r : List (Nat × List Nat)}
include hT

theorem lays_ensureS (c : Nat) : Lays I s (ensureS c : MachineM M Unit) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.ensure m c hm
theorem lays_writtenS (c : Nat) : Lays I s (writtenS c : MachineM M Bool) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.written m c hm
theorem lays_getS (c : Nat) : Lays I s (getS c : MachineM M E) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.get m c hm
theorem lays_readS (c : Nat) : Lays I (l, r) (readS c : MachineM M E) fun _ ↦ (l ++ [c], r) := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.read m c hm
theorem lays_putS (c : Nat) (v : E) : Lays I s (putS c v : MachineM M Unit) fun _ ↦ s := by
  intro m _ m' hm h
  simp only [Machine.putS] at h
  rcases hp : Machine.put m c v with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [ok_snd h]; exact hT.put m c v m1 hm hp
theorem lays_bumpS (c : Nat) : Lays I (l, r) (bumpS c : MachineM M Unit) fun _ ↦ (l ++ [c], r) := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.bump m c hm
theorem lays_derefCellS (a b : Nat) : Lays I s (derefCellS a b : MachineM M Unit) fun _ ↦ s := by
  intro m _ m' hm h
  simp only [Machine.derefCellS] at h
  rcases hp : Machine.derefCell m a b with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [ok_snd h]; exact hT.derefCell m a b m1 hm hp
theorem lays_rowS (t : Nat) : Lays I (l, r) (rowS t : MachineM M Unit) fun _ ↦ ([], r ++ [(t, l)]) := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.row m t hm
theorem lays_gNoteS (k : Nat) : Lays I s (gNoteS k : MachineM M Unit) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.gNote m k hm
theorem lays_gGrowS (k : Nat) : Lays I s (gGrowS k : MachineM M Unit) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.gGrow m k hm
theorem lays_gNotePowS (k : Nat) : Lays I s (gNotePowS k : MachineM M K) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.gPow _ k (hT.gNote m k hm)
theorem lays_gGrowPowS (k : Nat) : Lays I s (gGrowPowS k : MachineM M K) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.gPow _ k (hT.gGrow m k hm)
theorem lays_gLogBelowS (x : K) (b : Nat) :
    Lays I s (gLogBelowS x b : MachineM M (Option Nat)) fun _ ↦ s := by
  intro m _ m' hm h; rw [ok_snd h]; exact hT.gLogBelow m x b hm

/-- One step of `lays`: a primitive, a split, a cell's address, or a bind. -/
local syntax "lays_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| lays_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact Lays.pure rfl
  | with_reducible exact Lays.throw _
  | with_reducible exact Lays.of_lift _
  | with_reducible exact lays_ensureS hT _ | with_reducible exact lays_writtenS hT _
  | with_reducible exact lays_getS hT _
  | with_reducible exact lays_putS hT _ _
  | with_reducible exact lays_derefCellS hT _ _
  | with_reducible exact lays_gNoteS hT _ | with_reducible exact lays_gGrowS hT _
  | with_reducible exact lays_gNotePowS hT _ | with_reducible exact lays_gGrowPowS hT _
  | with_reducible exact lays_gLogBelowS hT _ _
  | with_reducible refine Lays.cell ?_
  | with_reducible refine Lays.seq (lays_readS hT _) fun _ ↦ ?_
  | with_reducible refine Lays.seq (lays_bumpS hT _) fun _ ↦ ?_
  | with_reducible refine Lays.seq (lays_rowS hT _) fun _ ↦ ?_
  | with_reducible refine Lays.forM_quiet (fun _ ↦ ?_) _
  | with_reducible refine Lays.foldlM (fun _ _ ↦ ?_) _ _
  | with_reducible refine Lays.quiet ?_ fun _ ↦ ?_)

/-- Close a goal `Lays I s x L` by `x`'s structure. -/
local macro "lays" : tactic => `(tactic| repeat' lays_step)

theorem lays_putCountedS (c : Nat) (v : E) :
    Lays I (l, r) (putCountedS c v : MachineM M Unit) fun _ ↦ (l ++ [c], r) := by
  unfold putCountedS
  exact Lays.seq (lays_putS hT _ _) fun _ ↦ lays_bumpS hT _

theorem lays_gLogOrS (x : K) (b : Nat) (f : Fault) :
    Lays I s (gLogOrS x b f : MachineM M Nat) fun _ ↦ s := by
  unfold gLogOrS
  refine Lays.seq (lays_gLogBelowS hT _ _) fun _ ↦ ?_
  lays

set_option hygiene false in
local macro_rules | `(tactic| lays_step) => `(tactic| first
  | with_reducible exact lays_gLogOrS hT _ _ _
  | with_reducible refine lays_discard ?_
  | with_reducible refine Lays.seq (lays_putCountedS hT _ _) fun _ ↦ ?_)

theorem lays_heapBaseS (c : Nat) : Lays I s (heapBaseS c : MachineM M Nat) fun _ ↦ s := by
  unfold heapBaseS; lays

set_option hygiene false in
local macro_rules | `(tactic| lays_step) => `(tactic| with_reducible exact lays_heapBaseS hT _)

theorem lays_bitsBaseS (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    Lays I s (bitsBaseS fp d len : MachineM M Nat) fun _ ↦ s := by
  unfold bitsBaseS; lays

theorem lays_putRunS (b : Nat) (vs : List E) :
    Lays I s (putRunS b vs : MachineM M Unit) fun _ ↦ s := by
  unfold putRunS; lays

theorem lays_putEachS (b n : Nat) (f : Nat → E) :
    Lays I s (putEachS b n f : MachineM M Unit) fun _ ↦ s := by
  unfold putEachS; lays

theorem lays_allocateS (r : Run) (ptr size : Nat) :
    Lays I s (allocateS r ptr size : MachineM M Run) fun _ ↦ s := by
  unfold allocateS; lays

theorem lays_log2CeilWordS (b nbits : Nat) :
    Lays I s (log2CeilWordS b nbits : MachineM M Nat) fun _ ↦ s := by
  unfold log2CeilWordS; lays

set_option hygiene false in
local macro_rules | `(tactic| lays_step) => `(tactic| first
  | with_reducible exact lays_bitsBaseS hT _ _ _ | with_reducible exact lays_putRunS hT _ _
  | with_reducible exact lays_putEachS hT _ _ _ | with_reducible exact lays_allocateS hT _ _ _
  | with_reducible exact lays_log2CeilWordS hT _ _)

/-- A hint leaves the trail. -/
theorem lays_runHintS (r : Run) (h : RHint) (sid : Nat) :
    Lays I s (runHintS r h sid : MachineM M Run) fun _ ↦ s := by
  unfold runHintS; cases h <;> lays

theorem lays_runArith_true (R : Run) (a b c : Nat) :
    Lays I ([], []) (runArithS true R a b c : MachineM M Run)
      fun _ ↦ ([], [(0, [R.fp + a, R.fp + b, R.fp + c])]) := by
  unfold runArithS
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  lays

theorem lays_runArith_false (R : Run) (a b c : Nat) :
    Lays I ([], []) (runArithS false R a b c : MachineM M Run)
      fun _ ↦ ([], [(1, [R.fp + a, R.fp + b, R.fp + c])]) := by
  unfold runArithS
  simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  lays

theorem lays_keccakReadsS : ∀ (cs : List Nat) (l : List Nat),
    Lays I (l, r) (keccakReadsS cs : MachineM M (List (K × K))) fun _ ↦ (l ++ cs, r)
  | [], l => Lays.pure (by rw [List.append_nil])
  | c :: cs, l => by
    unfold keccakReadsS
    refine Lays.seq (lays_readS hT _) fun w ↦ ?_
    have ih := lays_keccakReadsS cs (l ++ [c])
    rw [List.append_assoc, List.singleton_append] at ih
    split
    · exact Lays.seq (s' := (l ++ [c], r)) (Lays.throw _) fun _ ↦ Lays.seq ih fun _ ↦ Lays.pure rfl
    · exact Lays.seq ih fun _ ↦ Lays.pure rfl

theorem lays_mapM_getS : ∀ cs : List Nat,
    Lays I s (cs.mapM getS : MachineM M (List E)) (fun _ ↦ s) ∧
      ResS (fun ws ↦ ws.length = cs.length) (cs.mapM getS : MachineM M (List E))
  | [] => ⟨Lays.pure rfl, ResS.pure rfl⟩
  | c :: cs => by
    obtain ⟨h1, h2⟩ := lays_mapM_getS cs
    rw [List.mapM_cons]
    exact ⟨Lays.seq (lays_getS hT c) fun _ ↦ Lays.seq h1 fun _ ↦ Lays.pure rfl,
      ResS.bind (ResS.triv _) fun _ _ ↦ ResS.bind h2 fun _ h ↦ ResS.pure (by simp [h])⟩

theorem lays_keccakWriteE (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    Lays I (l, r) (keccakWriteE base flags output : MachineM M (Vector UInt64 4))
      fun _ ↦ (l ++ (List.range flags.written).map (base + ·), r) := by
  unfold keccakWriteE
  split
  · rename_i c hc
    refine Lays.bind (Lays.of_lift _) (ResS.lift _) fun outs ho ↦ ?_
    have ho := except_mapM_map (fun _ _ hb ↦ cellAt_ok' hb) ho
    subst ho
    obtain ⟨h1, h2⟩ := lays_mapM_getS hT (s := (l, r)) ((List.range flags.written).map (base + ·))
    refine Lays.bind h1 h2 fun ws hw ↦ ?_
    dsimp only
    refine Lays.seq ?_ fun _ ↦ Lays.pure rfl
    have h3 := Lays.forM (I := I) (cell := Prod.fst) (r := r)
      (f := fun x : Nat × (K × K) ↦ (putCountedS x.1 (E.ofLimbs x.2.1 x.2.2 0) : MachineM M Unit))
      (fun x _ ↦ lays_putCountedS hT x.1 _)
      (((List.range flags.written).map (base + ·)).zip
        (placeValue (ws.map fun w ↦ (w.c0, w.c1)) output c)) l
    rwa [List.map_fst_zip (by simpa [placeValue] using hw.ge)] at h3
  · refine Lays.seq ?_ fun _ ↦ Lays.pure rfl
    exact Lays.forM (cell := (base + ·)) (fun j _ ↦ Lays.cell (lays_putCountedS hT _ _)) _ _

/-- **An instruction pushes one row, with its emit's cells.** -/
theorem lays_runOpE (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (R : Run) (op : Op) :
    Lays I ([], []) (runOpE plan prog ks R op : MachineM M ((Run × Array KeccakState) × Trace.Emit))
      fun y ↦ ([], [(opTable op, y.2.cells)]) := by
  unfold runOpE
  cases op <;> dsimp only
  case xor a b c => exact Lays.seq (lays_runArith_true hT _ _ _ _) fun _ ↦ Lays.pure rfl
  case mul a b c => exact Lays.seq (lays_runArith_false hT _ _ _ _) fun _ ↦ Lays.pure rfl
  case set => lays
  case deref => lays
  case jump => lays
  case keccak mo tail b8 cap out x flags =>
    refine Lays.seq (Lays.of_lift _) fun cells ↦ ?_
    refine Lays.seq (lays_keccakReadsS hT cells []) fun reads ↦ ?_
    rcases keccakInputOf flags reads with _ | lanes
    · exact Lays.throw _
    · refine Lays.cell (Lays.seq (lays_keccakWriteE hT _ _ _) fun placed ↦ ?_)
      exact Lays.seq (lays_rowS hT _) fun _ ↦ Lays.pure rfl

end Ops

end Generic

public section

section Regs
variable {M : Type} [Machine M]

local syntax "pcins_step" : tactic

local macro_rules | `(tactic| pcins_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure rfl
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

/-- An instruction's emit names the program's instruction at the pc. -/
theorem runOpE_ins (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : (Run × Array KeccakState) × Trace.Emit ↦ x.2.ins = Trace.insAt prog r.pc)
      (runOpE plan prog ks r op : MachineM M _) := by
  unfold runOpE
  cases op <;> repeat' pcins_step

/-- The most cells an instruction's row counts. -/
@[expose] def opCounts : Op → Nat
  | .set .. => 1
  | .keccak .. => 30
  | _ => 3

/-- An instruction's emit names at most `opCounts` cells. -/
theorem runOpE_cells (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : (Run × Array KeccakState) × Trace.Emit ↦ x.2.cells.length ≤ opCounts op)
      (runOpE plan prog ks r op : MachineM M _) := by
  unfold runOpE
  cases op
  case keccak mo tail b8 cap out x flags =>
    have hw := Execute.written_le flags
    dsimp only
    refine ResS.bind (ResS.lift _) fun cells hc ↦ ResS.bind (ResS.triv _) fun reads _ ↦ ?_
    have hl := Execute.mapM_length hc
    rw [List.length_range] at hl
    rcases keccakInputOf flags reads with _ | lanes
    · exact ResS.throw _
    · refine ResS.bind (ResS.triv _) fun _ _ ↦ ResS.bind (ResS.triv _) fun _ _ ↦
        ResS.bind (ResS.triv _) fun _ _ ↦ ResS.pure ?_
      show (cells ++ (List.range flags.written).map _).length ≤ 30
      rw [List.length_append, List.length_map, List.length_range]
      omega
  all_goals repeat' (first | exact ResS.pure (Nat.le_refl _) | pcins_step)

end Regs

/-- A pass's emit names the program's instruction at the pc. -/
theorem walkStepE_ins {M : Type} [Machine M] {plan : Plan} {prog : LeanIsaProgram} {ks : Array KeccakState}
    {m : M} {r : Run} {y : M × Run × Array KeccakState} {e : Trace.Emit}
    (h : walkStepE plan prog ks m r = .ok (y, e)) : e.ins = Trace.insAt prog r.pc := by
  unfold walkStepE at h
  split at h
  · cases h
  rcases hst : stepAtE plan prog ks r m with err | ⟨⟨⟨r1, ks1⟩, e1⟩, m1⟩
  · rw [hst] at h; cases h
  rw [hst] at h
  cases h
  have hR : ResS (fun x : (Run × Array KeccakState) × Trace.Emit ↦ x.2.ins = Trace.insAt prog r.pc)
      (stepAtE plan prog ks r : MachineM M _) := by
    unfold stepAtE
    refine ResS.bind (hints_pc _ r) fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ ↦ ?_
    have := runOpE_ins (M := M) plan prog ks
      { r1 with bytecodeCount := fun i ↦ if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i }
      plan.prog[r1.pc]!
    dsimp only at this ⊢
    rw [h1] at this ⊢
    exact this
  exact hR m _ m1 hst

/-- **A pass pushes one row**: on its instruction's table, with its emit's cells, in order. -/
theorem walkStepE_lays {M : Type} [Machine M] {I : TrailSt → M → Prop} (hT : Trails I) {plan : Plan}
    {prog : LeanIsaProgram} {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    {e : Trace.Emit} (h : walkStepE plan prog ks m r = .ok (y, e)) (hm : I ([], []) m) :
    I ([], [(opTable plan.prog[r.pc]!, e.cells)]) y.1 := by
  unfold walkStepE at h
  split at h
  · cases h
  rcases hst : stepAtE plan prog ks r m with err | ⟨⟨⟨r1, ks1⟩, e1⟩, m1⟩
  · rw [hst] at h; cases h
  rw [hst] at h
  cases h
  have hL : Lays I ([], []) (stepAtE plan prog ks r : MachineM M ((Run × Array KeccakState) × Trace.Emit))
      fun y ↦ ([], [(opTable plan.prog[r.pc]!, y.2.cells)]) := by
    unfold stepAtE
    refine Lays.bind (Lays.foldlM (fun _ _ ↦ lays_runHintS hT _ _ _) _ _) (hints_pc _ r) fun r1 h1 ↦ ?_
    refine Lays.seq (lays_gGrowS hT _) fun _ ↦ ?_
    dsimp only
    rw [h1]
    exact lays_runOpE hT _ _ _ _ _
  exact hL m _ m1 hm hst

end

public section

/-- A pass's emit names at most as many cells as its instruction counts. -/
theorem walkStepE_cells {M : Type} [Machine M] {plan : Plan} {prog : LeanIsaProgram} {ks : Array KeccakState}
    {m : M} {r : Run} {y : M × Run × Array KeccakState} {e : Trace.Emit}
    (h : walkStepE plan prog ks m r = .ok (y, e)) : e.cells.length ≤ opCounts plan.prog[r.pc]! := by
  unfold walkStepE at h
  split at h
  · cases h
  rcases hst : stepAtE plan prog ks r m with err | ⟨⟨⟨r1, ks1⟩, e1⟩, m1⟩
  · rw [hst] at h; cases h
  rw [hst] at h
  cases h
  have hR : ResS (fun x : (Run × Array KeccakState) × Trace.Emit ↦ x.2.cells.length ≤ opCounts plan.prog[r.pc]!)
      (stepAtE plan prog ks r : MachineM M _) := by
    unfold stepAtE
    refine ResS.bind (hints_pc _ r) fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ ↦ ?_
    dsimp only
    rw [h1]
    exact runOpE_cells _ _ _ _ _
  exact hR m _ m1 hst

end

/-! ## A segment's trail -/

@[expose] public section

/-- The counted cells that are not the segment's own, each with its place. -/
def pendOf (own : Nat → Bool) (l : List Nat) : List (Nat × Nat) :=
  l.zipIdx.filterMap fun x ↦ if own x.1 then none else some (x.2, x.1)

/-- **The fixups and the rows after one more row**, of table `x.1` with the cells `x.2`. -/
def layRow (own : Nat → Bool) (F : List Fixup × (Nat → Nat)) (x : Nat × List Nat) : List Fixup × (Nat → Nat) :=
  (F.1 ++ (pendOf own x.2).map fun q ↦ ⟨x.1, F.2 x.1, q.1, q.2⟩, setAt F.2 x.1 (F.2 x.1 + 1))

/-- **A segment's fixups, pending counts, their number and rows by the trail**, from the fixups and rows `F`. -/
structure Trail {T : Type} (own : Nat → Bool) (F : List Fixup × (Nat → Nat)) (s : TrailSt) (m : SegMem T) :
    Prop where
  owns : m.own = own
  nbump : m.seg.nbump = s.1.length
  pending : m.seg.pending.toList = pendOf own s.1
  rows : (m.seg.fixups.toList, m.seg.rows) = s.2.foldl (layRow own) F

end

public section

theorem pendOf_snoc (own : Nat → Bool) (l : List Nat) (c : Nat) :
    pendOf own (l ++ [c]) = pendOf own l ++ if own c then [] else [(l.length, c)] := by
  unfold pendOf
  rw [List.zipIdx_append, List.filterMap_append]
  congr 1
  cases h : own c <;> simp [h]

variable {T : Type} {own : Nat → Bool} {F : List Fixup × (Nat → Nat)}

theorem Trail.same {s : TrailSt} {m m' : SegMem T} (h : Trail own F s m) (hs : SegFix.Same m m')
    (ho : m'.seg.own = m.seg.own) : Trail own F s m' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hs
  refine ⟨?_, h3.trans h.nbump, by rw [h2]; exact h.pending, by rw [h1, h4]; exact h.rows⟩
  rw [← h.owns]
  funext k
  show ownIn m'.seg.own k = ownIn m.seg.own k
  rw [ho]

theorem Trail.bump {l : List Nat} {r : List (Nat × List Nat)} {m : SegMem T} (h : Trail own F (l, r) m) (c : Nat) :
    Trail own F (l ++ [c], r) (m.bump c).2 := by
  have hown : (m.bump c).2.seg.own = m.seg.own := (SegMem.bump_grows m c).1
  have h0 := (SegFix.ensure_same m c).trans (SegFix.slot_same (m.ensure c) c)
  have hoc : (m.ensure c).own c = own c := congrFun h.owns c
  revert hown
  unfold SegMem.bump
  dsimp only
  rw [hoc]
  generalize hx : (m.ensure c).slot c = x at h0 ⊢
  obtain ⟨x, s1⟩ := x
  dsimp only at h0 ⊢
  obtain ⟨h1, h2, h3, h4, -⟩ := h0.trans (SegFix.setSlot_same s1 c { x with count := x.count + 1 })
  intro hown
  have e1 := h.pending
  have e2 := h.nbump
  have e3 := h.rows
  dsimp only at e1 e2 e3
  cases hc : own c with
  | true =>
    rw [hc] at hown
    simp only [↓reduceIte] at hown ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h.owns]
      exact congrArg ownIn hown
    · show (s1.setSlot c _).seg.nbump + 1 = _
      rw [h3, e2, List.length_append]
      rfl
    · show (s1.setSlot c _).seg.pending.toList = _
      rw [h2, e1, pendOf_snoc, hc]
      simp
    · show ((s1.setSlot c _).seg.fixups.toList, (s1.setSlot c _).seg.rows) = _
      rw [h1, h4]
      exact e3
  | false =>
    rw [hc] at hown
    simp only [Bool.false_eq_true, ↓reduceIte] at hown ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h.owns]
      exact congrArg ownIn hown
    · show (s1.setSlot c _).seg.nbump + 1 = _
      rw [h3, e2, List.length_append]
      rfl
    · show ((s1.setSlot c _).seg.pending.push ((s1.setSlot c _).seg.nbump, c)).toList = _
      rw [Array.toList_push, h2, h3, e1, e2, pendOf_snoc, hc]
      simp
    · show ((s1.setSlot c _).seg.fixups.toList, (s1.setSlot c _).seg.rows) = _
      rw [h1, h4]
      exact e3

theorem Trail.read {l : List Nat} {r : List (Nat × List Nat)} {m : SegMem T} (h : Trail own F (l, r) m) (c : Nat) :
    Trail own F (l ++ [c], r) (m.read c).2.2 := by
  have h0 := (SegFix.ensure_same m c).trans (SegFix.slot_same (m.ensure c) c)
  have hg : ((m.ensure c).slot c).2.seg.own = m.seg.own :=
    ((SegMem.ensure_grows m c).trans (SegMem.slot_grows (m.ensure c) c)).1
  unfold SegMem.read
  dsimp only
  generalize (m.ensure c).slot c = x at h0 hg ⊢
  obtain ⟨x, s1⟩ := x
  dsimp only at h0 hg ⊢
  split
  · exact (h.same (h0.trans (SegFix.abandon_same s1)) hg).bump c
  · exact (h.same h0 hg).bump c

theorem Trail.row {l : List Nat} {r : List (Nat × List Nat)} {m : SegMem T} (h : Trail own F (l, r) m) (t : Nat) :
    Trail own F ([], r ++ [(t, l)]) (m.row t) := by
  refine ⟨h.owns, rfl, rfl, ?_⟩
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← h.rows]
  show ((m.seg.fixups ++ m.seg.pending.map _).toList, _) = _
  rw [Array.toList_append, Array.toList_map, h.pending]
  rfl

/-- **`SegMem`'s operations keep the trail.** -/
theorem trails [GPowTable T] [SharedGPowTable T] : Trails (M := SegMem T) (Trail own F) := by
  have G := fun m : SegMem T ↦ SegMem.grows_preserves m
  exact
    { ensure := fun m c h ↦ h.same (SegFix.ensure_same m c) ((G m).ensure m c (.refl m)).1
      written := fun m c h ↦ h.same (SegFix.written_same m c) ((G m).written m c (.refl m)).1
      get := fun m c h ↦ h.same (SegFix.get_same m c) ((G m).get m c (.refl m)).1
      read := fun m c h ↦ h.read c
      put := fun m c v m' h e ↦ by
        have := ((G m).put m c v m' (.refl m) e).1
        cases e
        exact h.same (SegFix.put_same m c v) this
      bump := fun m c h ↦ h.bump c
      derefCell := fun m a b m' h e ↦ by
        have := ((G m).derefCell m a b m' (.refl m) e).1
        cases e
        exact h.same (SegFix.derefCell_same m a b) this
      row := fun m t h ↦ h.row t
      gNote := fun m k h ↦ h.same (SegFix.gNote_same m k) ((G m).gNote m k (.refl m)).1
      gGrow := fun m k h ↦ h.same (SegFix.gGrow_same m k) ((G m).gGrow m k (.refl m)).1
      gPow := fun m k h ↦ h.same (SegFix.gPow_same m k) ((G m).gPow m k (.refl m)).1
      gLogBelow := fun m x b h ↦ h.same (SegFix.gLogBelow_same m x b) ((G m).gLogBelow m x b (.refl m)).1 }

/-- **A segment's fixups and rows from its rows' emits**: for each row in order, on its instruction's table
(`tab`), a fixup for each of its cells that is not the segment's own. -/
theorem segWalk_fixups [GPowTable T] [SharedGPowTable T] {plan : Plan} {prog : LeanIsaProgram}
    {tab : LeanIsaInstruction → Nat} (hpos : 0 < plan.prog.size)
    (htab : ∀ i (h : i < plan.prog.size), opTable plan.prog[i] = tab (Trace.insAt prog i)) {stop : Stop}
    {x y : WalkState T × SegOut} {b : Bool} (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y)))
    {rs : List PassRow} (hrs : SegRows plan prog stop x rs) (hx : Trail own F ([], []) (toSegMem x)) :
    (y.2.2.1.fixups.toList, y.2.2.1.rows) =
      (rs.map fun r ↦ (tab r.emit.ins, r.emit.cells)).foldl (layRow own) F := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h generalizing rs F with
  | fault => cases hr
  | fail => cases hr
  | halt hh =>
    cases hr
    cases hrs with
    | done => exact hx.rows
    | next hh' _ _ _ => rw [hh] at hh'; cases hh'
  | stopped hh hrc =>
    cases hr
    cases hrs with
    | done => exact hx.rows
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | @next x z res hh hrc hst _ ih =>
    cases hrs with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hst] at he; cases he
    | @next _ z' rs' _ _ hst' hrs' =>
      rw [hst] at hst'; cases hst'
      obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
      have h1 := walkStepE_lays trails (walkStepE_of_M (prog := prog) hw) hx
      have h2 := walkStepE_ins (walkStepE_of_M (prog := prog) hw)
      have hpc : x.2.1.pc < plan.prog.size := by
        have hh : walkHead plan x.2.1 = .ok false := hh
        unfold walkHead at hh
        dsimp only at hh
        split at hh
        · cases hh
        · split at hh
          · cases hh
          · omega
      have h3 : opTable plan.prog[x.2.1.pc]! = tab (segPassRow plan prog x).emit.ins := by
        show _ = tab (passEmit plan prog x.2.2.2 (toSegMem x) x.2.1).ins
        rw [h2, getElem!_pos plan.prog x.2.1.pc hpc]
        exact htab _ hpc
      rw [h3] at h1
      have h1 : Trail own F ([], [(tab (segPassRow plan prog x).emit.ins, (segPassRow plan prog x).emit.cells)])
          (toSegMem z) := hz ▸ h1
      rw [List.map_cons, List.foldl_cons]
      exact ih hrs' ⟨h1.owns, h1.nbump, h1.pending, h1.rows⟩ hr

/-- **A segment's row is an instruction of the plan's**, its emit's cells at most the instruction's counts. -/
theorem segRows_cells [GPowTable T] [SharedGPowTable T] {plan : Plan} {prog : LeanIsaProgram}
    (hpos : 0 < plan.prog.size) {stop : Stop} {x : WalkState T × SegOut} {rs : List PassRow} (h : SegRows plan prog stop x rs) :
    ∀ r ∈ rs, ∃ (i : Nat) (hi : i < plan.prog.size), r.emit.ins = Trace.insAt prog i ∧
      r.emit.cells.length ≤ opCounts plan.prog[i] := by
  induction h with
  | done => intro r hr; cases hr
  | @next x z rs' hh _ hst _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨y', hw, -, -⟩ := segStep_eq hst
      have hw := walkStepE_of_M (prog := prog) hw
      have hpc : x.2.1.pc < plan.prog.size := by
        have hh : walkHead plan x.2.1 = .ok false := hh
        unfold walkHead at hh
        dsimp only at hh
        split at hh
        · cases hh
        · split at hh
          · cases hh
          · omega
      refine ⟨x.2.1.pc, hpc, ?_, ?_⟩
      · exact walkStepE_ins hw
      · have := walkStepE_cells hw
        rwa [getElem!_pos plan.prog x.2.1.pc hpc] at this
    · exact ih r hr

/-- The trail at a segment's start: nothing. -/
theorem trail_init [GPowTable T] (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    Trail (ownIn (segOwn p bs c)) ([], fun _ ↦ 0) ([], []) (toSegMem (segInit s p bs c)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end

#guard_axioms segWalk_fixups
#guard_axioms segRows_cells
#guard_axioms trail_init

end ProverAsm.Model.Segments
