module

public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.CountsSeen
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Trace.Counts
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.EmitKeccak

/-!
# A pass's counts, over any machine

`Execute.walkStep_cnt` says of `walk::<Mem>` that a pass adds one to a cell's access count for each
time its emit names the cell. Here over any machine whose operations do so (`Counting`): a read and a
`bump` add one to their cell's, every other operation keeps the counts.

- `Owes l x L`: where the computation `x` succeeds with `a`, the machine having already counted the
  cells `l`, it has counted `L a` in all;
- `walkStepM_counts`: a pass counts its emit's cells;
- `segWalk_counts`: a segment's walk raises the counts it sees (`SegMem.view`) by its rows' cells, and
  its bytecode counts by its rows' pcs. No relation to a serial run is asked.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open Machine

@[expose] public section

variable {M : Type}

/-- **The machine's operations count**: `cnt m c` the count of cell `c` in `m`. -/
structure Counting [Machine M] (cnt : M → Nat → Nat) : Prop where
  ensure : ∀ m c, cnt (Machine.ensure m c) = cnt m
  written : ∀ m c, cnt (Machine.written m c).2 = cnt m
  get : ∀ m c, cnt (Machine.get m c).2 = cnt m
  read : ∀ m c i, cnt (Machine.read m c).2.2 i = cnt m i + if i = c then 1 else 0
  put : ∀ m c v m', Machine.put m c v = .ok m' → cnt m' = cnt m
  bump : ∀ m c i, cnt (Machine.bump m c).2 i = cnt m i + if i = c then 1 else 0
  derefCell : ∀ m a b m', Machine.derefCell m a b = .ok m' → cnt m' = cnt m
  row : ∀ m t, cnt (Machine.row m t) = cnt m
  gNote : ∀ m k, cnt (Machine.gNote m k) = cnt m
  gGrow : ∀ m k, cnt (Machine.gGrow m k) = cnt m
  gPow : ∀ m k, cnt (Machine.gPow m k).2 = cnt m
  gLogBelow : ∀ m x b, cnt (Machine.gLogBelow m x b).2 = cnt m

/-- **`x` counts, with `l` counted before it, `L a` in all.** -/
def Owes (cnt : M → Nat → Nat) {α : Type} (l : List Nat) (x : MachineM M α) (L : α → List Nat) :
    Prop :=
  ∀ m a m', x m = .ok (a, m') → ∀ i, cnt m' i + l.count i = cnt m i + (L a).count i

namespace Owes

variable {cnt : M → Nat → Nat} {α β : Type} {l l' : List Nat} {L : β → List Nat}

theorem pure {b : β} (h : L b = l) : Owes cnt l (Pure.pure b : MachineM M β) L := by
  intro m a m' e i
  cases e
  rw [h]

theorem throw (e : Fault) : Owes cnt l (MonadExcept.throw e : MachineM M β) L := by
  intro _ _ _ h; cases h

/-- A computation that counts `l'`, then the rest. -/
theorem bind {P : α → Prop} {x : MachineM M α} {f : α → MachineM M β}
    (hx : Owes cnt [] x fun _ ↦ l') (hP : ResS P x) (hf : ∀ a, P a → Owes cnt (l ++ l') (f a) L) :
    Owes cnt l (x >>= f) L := by
  intro m b m' h i
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    have h1 := hx m p.1 p.2 hxm i
    have h2 := hf p.1 (hP m p.1 p.2 hxm) p.2 b m' h i
    simp only [List.count_append, List.count_nil] at h1 h2
    omega

/-- A computation that counts nothing, then the rest. -/
theorem quiet {x : MachineM M α} {f : α → MachineM M β} (hx : Owes cnt [] x fun _ ↦ [])
    (hf : ∀ a, Owes cnt l (f a) L) : Owes cnt l (x >>= f) L :=
  bind hx (ResS.triv x) fun a _ ↦ by rw [List.append_nil]; exact hf a

theorem of_lift (x : Except Fault α) :
    Owes cnt [] (MonadLiftT.monadLift x : MachineM M α) fun _ ↦ [] := by
  intro m a m' h i
  cases x with
  | error => cases h
  | ok => cases h; rfl

/-- A cell's address, then the rest at it. -/
theorem cell {b o : Nat} {f : Nat → MachineM M β} (hf : Owes cnt l (f (b + o)) L) :
    Owes cnt l ((MonadLiftT.monadLift (cellAt b o) : MachineM M Nat) >>= f) L :=
  bind (l' := []) (of_lift _) (ResS.lift _) fun a h ↦ by
    rw [List.append_nil, cellAt_ok' h]; exact hf

theorem foldlM {γ : Type} {f : β → γ → MachineM M β} (hf : ∀ b a, Owes cnt [] (f b a) fun _ ↦ []) :
    ∀ (xs : List γ) (b : β), Owes cnt [] (xs.foldlM f b) fun _ ↦ []
  | [], _ => pure rfl
  | a :: xs, b => quiet (hf b a) fun b' ↦ foldlM hf xs b'

theorem forM {γ : Type} {f : γ → MachineM M PUnit} {cell : γ → Nat}
    (hf : ∀ a, Owes cnt [] (f a) fun _ ↦ [cell a]) :
    ∀ xs : List γ, Owes cnt [] (xs.forM f) fun _ ↦ xs.map cell
  | [] => pure rfl
  | a :: xs => by
    intro m b m' h i
    have h : (f a >>= fun _ ↦ xs.forM f) m = .ok (b, m') := h
    rw [MachineM.bind_apply] at h
    cases hxm : f a m with
    | error => rw [hxm] at h; cases h
    | ok p =>
      rw [hxm] at h
      have h1 := hf a m p.1 p.2 hxm i
      have h2 := forM hf xs p.2 b m' h i
      simp only [List.map_cons, List.count_cons, List.count_nil] at h1 h2 ⊢
      omega

theorem forM_quiet {γ : Type} {f : γ → MachineM M PUnit} (hf : ∀ a, Owes cnt [] (f a) fun _ ↦ []) :
    ∀ xs : List γ, Owes cnt [] (xs.forM f) fun _ ↦ []
  | [] => pure rfl
  | a :: xs => quiet (hf a) fun _ ↦ forM_quiet hf xs

end Owes

/-- A primitive's step, as `Prod.snd` of its result. -/
private theorem ok_snd {α : Type} {m' : M} {a : α} {p : α × M}
    (h : (Except.ok p : Except Fault _) = .ok (a, m')) : m' = p.2 :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

theorem owes_discard {cnt : M → Nat → Nat} {α : Type} {x : MachineM M α} (h : Owes cnt [] x fun _ ↦ []) :
    Owes cnt [] (Functor.discard x) fun _ ↦ [] := by
  intro m b m' e i
  rw [MachineM.discard_apply] at e
  cases hxm : x m with
  | error => rw [hxm] at e; cases e
  | ok p => rw [hxm] at e; cases e; exact h m p.1 p.2 hxm i

section Ops

variable [Machine M] {cnt : M → Nat → Nat} (hC : Counting cnt)
include hC

theorem owes_ensureS (c : Nat) : Owes cnt [] (ensureS c : MachineM M Unit) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.ensure m c) i
theorem owes_writtenS (c : Nat) : Owes cnt [] (writtenS c : MachineM M Bool) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.written m c) i
theorem owes_getS (c : Nat) : Owes cnt [] (getS c : MachineM M E) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.get m c) i
theorem owes_readS (c : Nat) : Owes cnt [] (readS c : MachineM M E) fun _ ↦ [c] := by
  intro m _ m' h i
  rw [ok_snd h, hC.read m c i]
  by_cases e : i = c
  · subst e; simp
  · simp [e, Ne.symm e]
theorem owes_putS (c : Nat) (v : E) : Owes cnt [] (putS c v : MachineM M Unit) fun _ ↦ [] := by
  intro m _ m' h i
  simp only [Machine.putS] at h
  rcases hp : Machine.put m c v with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [ok_snd h]; exact congrFun (hC.put m c v m1 hp) i
theorem owes_bumpS (c : Nat) : Owes cnt [] (bumpS c : MachineM M Unit) fun _ ↦ [c] := by
  intro m _ m' h i
  rw [ok_snd h, hC.bump m c i]
  by_cases e : i = c
  · subst e; simp
  · simp [e, Ne.symm e]
theorem owes_derefCellS (a b : Nat) : Owes cnt [] (derefCellS a b : MachineM M Unit) fun _ ↦ [] := by
  intro m _ m' h i
  simp only [Machine.derefCellS] at h
  rcases hp : Machine.derefCell m a b with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [ok_snd h]; exact congrFun (hC.derefCell m a b m1 hp) i
theorem owes_rowS (t : Nat) : Owes cnt [] (rowS t : MachineM M Unit) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.row m t) i
theorem owes_gNoteS (k : Nat) : Owes cnt [] (gNoteS k : MachineM M Unit) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.gNote m k) i
theorem owes_gGrowS (k : Nat) : Owes cnt [] (gGrowS k : MachineM M Unit) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.gGrow m k) i
theorem owes_gNotePowS (k : Nat) : Owes cnt [] (gNotePowS k : MachineM M K) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun ((hC.gPow _ k).trans (hC.gNote m k)) i
theorem owes_gGrowPowS (k : Nat) : Owes cnt [] (gGrowPowS k : MachineM M K) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun ((hC.gPow _ k).trans (hC.gGrow m k)) i
theorem owes_gLogBelowS (x : K) (b : Nat) :
    Owes cnt [] (gLogBelowS x b : MachineM M (Option Nat)) fun _ ↦ [] := by
  intro m _ m' h i; rw [ok_snd h]; exact congrFun (hC.gLogBelow m x b) i

/-- One step of `owes`: a primitive, a split, a cell's address, or a bind. -/
local syntax "owes_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| owes_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact Owes.pure rfl
  | with_reducible exact Owes.throw _
  | with_reducible exact Owes.of_lift _
  | with_reducible exact owes_ensureS hC _ | with_reducible exact owes_writtenS hC _
  | with_reducible exact owes_getS hC _ | with_reducible exact owes_readS hC _
  | with_reducible exact owes_putS hC _ _ | with_reducible exact owes_bumpS hC _
  | with_reducible exact owes_derefCellS hC _ _ | with_reducible exact owes_rowS hC _
  | with_reducible exact owes_gNoteS hC _ | with_reducible exact owes_gGrowS hC _
  | with_reducible exact owes_gNotePowS hC _ | with_reducible exact owes_gGrowPowS hC _
  | with_reducible exact owes_gLogBelowS hC _ _
  | with_reducible refine Owes.cell ?_
  | with_reducible refine Owes.bind (owes_readS hC _) (ResS.triv _) fun _ _ ↦ ?_
  | with_reducible refine Owes.bind (owes_bumpS hC _) (ResS.triv _) fun _ _ ↦ ?_
  | with_reducible refine Owes.forM_quiet (fun _ ↦ ?_) _
  | with_reducible refine Owes.foldlM (fun _ _ ↦ ?_) _ _
  | with_reducible refine Owes.quiet ?_ fun _ ↦ ?_)

/-- Close a goal `Owes l x L` by `x`'s structure. -/
local macro "owes" : tactic => `(tactic| repeat' owes_step)

theorem owes_putCountedS (c : Nat) (v : E) :
    Owes cnt [] (putCountedS c v : MachineM M Unit) fun _ ↦ [c] := by
  unfold putCountedS
  exact Owes.quiet (owes_putS hC _ _) fun _ ↦ owes_bumpS hC _

theorem owes_gLogOrS (x : K) (b : Nat) (f : Fault) :
    Owes cnt [] (gLogOrS x b f : MachineM M Nat) fun _ ↦ [] := by
  unfold gLogOrS; owes

set_option hygiene false in
local macro_rules | `(tactic| owes_step) => `(tactic| first
  | with_reducible exact owes_putCountedS hC _ _
  | with_reducible exact owes_gLogOrS hC _ _ _
  | with_reducible refine owes_discard ?_
  | with_reducible refine Owes.bind (owes_putCountedS hC _ _) (ResS.triv _) fun _ _ ↦ ?_)

theorem owes_heapBaseS (c : Nat) : Owes cnt [] (heapBaseS c : MachineM M Nat) fun _ ↦ [] := by
  unfold heapBaseS; owes

set_option hygiene false in
local macro_rules | `(tactic| owes_step) => `(tactic| with_reducible exact owes_heapBaseS hC _)

theorem owes_bitsBaseS (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    Owes cnt [] (bitsBaseS fp d len : MachineM M Nat) fun _ ↦ [] := by
  unfold bitsBaseS; owes

theorem owes_putRunS (b : Nat) (vs : List E) :
    Owes cnt [] (putRunS b vs : MachineM M Unit) fun _ ↦ [] := by
  unfold putRunS; owes

theorem owes_putEachS (b n : Nat) (f : Nat → E) :
    Owes cnt [] (putEachS b n f : MachineM M Unit) fun _ ↦ [] := by
  unfold putEachS; owes

theorem owes_allocateS (r : Run) (ptr size : Nat) :
    Owes cnt [] (allocateS r ptr size : MachineM M Run) fun _ ↦ [] := by
  unfold allocateS; owes

theorem owes_log2CeilWordS (b nbits : Nat) :
    Owes cnt [] (log2CeilWordS b nbits : MachineM M Nat) fun _ ↦ [] := by
  unfold log2CeilWordS; owes

set_option hygiene false in
local macro_rules | `(tactic| owes_step) => `(tactic| first
  | with_reducible exact owes_bitsBaseS hC _ _ _ | with_reducible exact owes_putRunS hC _ _
  | with_reducible exact owes_putEachS hC _ _ _ | with_reducible exact owes_allocateS hC _ _ _
  | with_reducible exact owes_log2CeilWordS hC _ _)

/-- A hint counts nothing. -/
theorem owes_runHintS (r : Run) (h : RHint) (sid : Nat) :
    Owes cnt [] (runHintS r h sid : MachineM M Run) fun _ ↦ [] := by
  unfold runHintS; cases h <;> owes

/-- `XOR` and `MUL` count their three cells. -/
theorem owes_runArithS (isXor : Bool) (r : Run) (a b c : Nat) :
    Owes cnt [] (runArithS isXor r a b c : MachineM M Run)
      fun _ ↦ [r.fp + a, r.fp + b, r.fp + c] := by
  unfold runArithS; owes

theorem owes_keccakReadsS : ∀ cs : List Nat,
    Owes cnt [] (keccakReadsS cs : MachineM M (List (K × K))) fun _ ↦ cs
  | [] => Owes.pure rfl
  | c :: cs => by
    unfold keccakReadsS
    refine Owes.bind (owes_readS hC _) (ResS.triv _) fun w _ ↦ ?_
    have ih := owes_keccakReadsS cs
    split
    · exact Owes.quiet (Owes.throw _) fun _ ↦
        Owes.bind ih (ResS.triv _) fun _ _ ↦ Owes.pure rfl
    · exact Owes.bind ih (ResS.triv _) fun _ _ ↦ Owes.pure rfl

/-- Reads of words count nothing and return as many. -/
theorem owes_mapM_getS : ∀ cs : List Nat,
    Owes cnt [] (cs.mapM getS : MachineM M (List E)) (fun _ ↦ []) ∧
      ResS (fun ws ↦ ws.length = cs.length) (cs.mapM getS : MachineM M (List E))
  | [] => ⟨Owes.pure rfl, ResS.pure rfl⟩
  | c :: cs => by
    obtain ⟨h1, h2⟩ := owes_mapM_getS cs
    rw [List.mapM_cons]
    exact ⟨Owes.quiet (owes_getS hC c) fun _ ↦ Owes.quiet h1 fun _ ↦ Owes.pure rfl,
      ResS.bind (ResS.triv _) fun _ _ ↦ ResS.bind h2 fun _ h ↦ ResS.pure (by simp [h])⟩

theorem owes_keccakWriteE (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    Owes cnt [] (keccakWriteE base flags output : MachineM M (Vector UInt64 4))
      fun _ ↦ (List.range flags.written).map (base + ·) := by
  unfold keccakWriteE
  split
  · rename_i c hc
    refine Owes.bind (l' := []) (Owes.of_lift _) (ResS.lift _) fun outs ho ↦ ?_
    have ho := except_mapM_map (fun _ _ hb ↦ cellAt_ok' hb) ho
    subst ho
    obtain ⟨h1, h2⟩ := owes_mapM_getS hC ((List.range flags.written).map (base + ·))
    refine Owes.bind (l' := []) h1 h2 fun ws hw ↦ ?_
    dsimp only
    refine Owes.bind (l' := (List.range flags.written).map (base + ·)) ?_ (ResS.triv _)
      fun _ _ ↦ Owes.pure rfl
    have h3 := Owes.forM (cnt := cnt) (cell := Prod.fst)
      (f := fun x : Nat × (K × K) ↦ (putCountedS x.1 (E.ofLimbs x.2.1 x.2.2 0) : MachineM M Unit))
      (fun x ↦ owes_putCountedS hC x.1 _)
      (((List.range flags.written).map (base + ·)).zip
        (placeValue (ws.map fun w ↦ (w.c0, w.c1)) output c))
    rwa [List.map_fst_zip (by simpa [placeValue] using hw.ge)] at h3
  · refine Owes.bind (l' := (List.range flags.written).map (base + ·)) ?_ (ResS.triv _)
      fun _ _ ↦ Owes.pure rfl
    exact Owes.forM (cell := (base + ·)) (fun j ↦ Owes.cell (owes_putCountedS hC _ _)) _

/-- **An instruction counts its emit's cells.** -/
theorem owes_runOpE (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (op : Op) : Owes cnt [] (runOpE plan prog ks r op :
      MachineM M ((Run × Array KeccakState) × Trace.Emit)) fun y ↦ y.2.cells := by
  unfold runOpE
  cases op <;> dsimp only
  case xor a b c =>
    exact Owes.bind (owes_runArithS hC _ _ _ _ _) (ResS.triv _) fun _ _ ↦ Owes.pure rfl
  case mul a b c =>
    exact Owes.bind (owes_runArithS hC _ _ _ _ _) (ResS.triv _) fun _ _ ↦ Owes.pure rfl
  case set => owes
  case deref => owes
  case jump => owes
  case keccak mo tail b8 cap out x flags =>
    refine Owes.quiet (Owes.of_lift _) fun cells ↦ ?_
    refine Owes.bind (owes_keccakReadsS hC cells) (ResS.triv _) fun reads _ ↦ ?_
    rcases keccakInputOf flags reads with _ | lanes
    · exact Owes.throw _
    · refine Owes.cell (Owes.bind (owes_keccakWriteE hC _ _ _) (ResS.triv _) fun placed _ ↦ ?_)
      exact Owes.quiet (owes_rowS hC _) fun _ ↦ Owes.pure rfl

/-- **A pass counts its emit's cells.** -/
theorem walkStepM_counts {plan : Plan} (prog : LeanIsaProgram) {ks : Array KeccakState} {m : M}
    {r : Run} {y : M × Run × Array KeccakState} (h : walkStepM plan ks m r = .ok y) (i : Nat) :
    cnt y.1 i = cnt m i + (passEmit plan prog ks m r).cells.count i := by
  have hE := walkStepE_of_M (prog := prog) h
  generalize passEmit plan prog ks m r = e at hE ⊢
  unfold walkStepE at hE
  split at hE
  · cases hE
  split at hE
  · cases hE
  rename_i r' ks' e' m' hs
  cases hE
  have hO : Owes cnt [] (stepAtE plan prog ks r :
      MachineM M ((Run × Array KeccakState) × Trace.Emit)) fun y ↦ y.2.cells := by
    unfold stepAtE
    exact Owes.quiet (Owes.foldlM (fun _ _ ↦ owes_runHintS hC _ _ _) _ _) fun _ ↦
      Owes.quiet (owes_gGrowS hC _) fun _ ↦ owes_runOpE hC _ _ _ _ _
  simpa using hO m _ m' hs i

end Ops

/-! ## The bytecode counts -/

section Bytecode

variable [Machine M]

local syntax "res_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| res_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure ⟨rfl, rfl⟩
  | with_reducible exact ResS.pure ⟨rfl, trivial⟩
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

theorem allocateS_bc (r : Run) (ptr size : Nat) :
    ResS (fun r' ↦ r'.bytecodeCount = r.bytecodeCount ∧ r'.pc = r.pc)
      (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; repeat' res_step

theorem runHintS_bc (r : Run) (h : RHint) (sid : Nat) :
    ResS (fun r' ↦ r'.bytecodeCount = r.bytecodeCount ∧ r'.pc = r.pc)
      (runHintS r h sid : MachineM M Run) := by
  unfold runHintS
  cases h <;> repeat' (first | with_reducible exact allocateS_bc _ _ _ | res_step)

local syntax "bc_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| bc_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure ⟨rfl, rfl⟩
  | with_reducible exact ResS.pure ⟨rfl, trivial⟩
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

theorem runArithS_bc (isXor : Bool) (r : Run) (a b c : Nat) :
    ResS (fun r' ↦ r'.bytecodeCount = r.bytecodeCount ∧ True)
      (runArithS isXor r a b c : MachineM M Run) := by
  unfold runArithS; repeat' bc_step

/-- An instruction keeps the bytecode counts, its emit's pc the run's. -/
theorem runOpE_bc (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun y ↦ y.1.1.bytecodeCount = r.bytecodeCount ∧ y.2.pc = UInt32.ofNat r.pc)
      (runOpE plan prog ks r op : MachineM M ((Run × Array KeccakState) × Trace.Emit)) := by
  unfold runOpE
  cases op <;> dsimp only
  case xor => exact ResS.bind (runArithS_bc _ _ _ _ _) fun _ h ↦ ResS.pure ⟨h.1, rfl⟩
  case mul => exact ResS.bind (runArithS_bc _ _ _ _ _) fun _ h ↦ ResS.pure ⟨h.1, rfl⟩
  all_goals repeat' bc_step

/-- **A pass counts its emit's pc**, the pc in range. -/
theorem walkStepM_bc {plan : Plan} (prog : LeanIsaProgram) {ks : Array KeccakState} {m : M}
    {r : Run} {y : M × Run × Array KeccakState} (h : walkStepM plan ks m r = .ok y)
    (hpc : r.pc < 2 ^ 32) (i : Nat) :
    y.2.1.bytecodeCount i = r.bytecodeCount i +
      if (passEmit plan prog ks m r).pc.toNat = i then 1 else 0 := by
  have hE := walkStepE_of_M (prog := prog) h
  generalize passEmit plan prog ks m r = e at hE ⊢
  unfold walkStepE at hE
  split at hE
  · cases hE
  split at hE
  · cases hE
  rename_i r' ks' e' m' hs
  cases hE
  have hR : ResS (fun y : (Run × Array KeccakState) × Trace.Emit ↦
      (y.1.1.bytecodeCount = fun i ↦ if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i) ∧
        y.2.pc = UInt32.ofNat r.pc) (stepAtE plan prog ks r :
          MachineM M ((Run × Array KeccakState) × Trace.Emit)) := by
    unfold stepAtE
    refine ResS.bind (P := fun r1 ↦ r1.bytecodeCount = r.bytecodeCount ∧ r1.pc = r.pc) ?_
      fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ ↦ ?_
    · have hf := ResS.foldlM (M := M) (E' := fun r : Run ↦ (r.bytecodeCount, r.pc))
        (f := fun (r : Run) (x : RHint × Nat) ↦ runHintS r x.1 x.2)
        (fun r x m a m' h ↦ by
          obtain ⟨h1, h2⟩ := runHintS_bc r x.1 x.2 m a m' h
          exact Prod.ext h1 h2) (plan.hintsAt r.pc) r
      intro m a m' h
      have := hf m a m' h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · intro m a m' h
      obtain ⟨h2, h3⟩ := runOpE_bc plan prog ks _ _ m a m' h
      refine ⟨h2.trans ?_, h3.trans (by rw [h1.2])⟩
      dsimp only
      rw [h1.1, h1.2]
  obtain ⟨h1, h2⟩ := hR m _ m' hs
  dsimp only at h1 h2 ⊢
  rw [h1, h2, UInt32.toNat_ofNat_of_lt' (by
    have : UInt32.size = 2 ^ 32 := rfl
    omega)]
  dsimp only
  by_cases hi : i = r.pc
  · rw [ite_eq_left hi, ite_eq_left hi.symm]
  · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), Nat.add_zero]

end Bytecode

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable Counting walkStepM
  walkStepM_counts walkStepM_bc walkHead PassRow ExecError)
open ProverAsm.Model.Trace (esCnt esBc)

@[expose] public section

namespace SegMem

variable {T : Type}

/-- The count of cell `c` as the segment sees it. -/
def cnt (s : SegMem T) (c : Nat) : Nat := (s.view c).count

variable {s s' : SegMem T}

theorem SameCnt.cnt (h : SameCnt s s') : s'.cnt = s.cnt := funext h.2

theorem cnt_bump (s : SegMem T) (c i : Nat) :
    (s.bump c).2.cnt i = s.cnt i + if i = c then 1 else 0 := by
  have hv : (((s.ensure c).slot c).2.setSlot c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }).view =
      setAt s.view c { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } := by
    rw [setSlot_view _ (slot_entered _ _), slot_view, view_ensure]
  have hx : ((s.ensure c).slot c).1.count = (s.view c).count := by rw [slot_fst, view_ensure]
  have h : (s.bump c).2.view =
      setAt s.view c { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } := by
    rw [← hv]
    unfold SegMem.bump
    dsimp only
    split <;> rfl
  unfold cnt
  rw [h]
  unfold setAt
  split
  · subst_vars
    dsimp only
    rw [hx]
  · rfl

theorem cnt_read (s : SegMem T) (c i : Nat) :
    (s.read c).2.2.cnt i = s.cnt i + if i = c then 1 else 0 := by
  have h0 : SameCnt s (s.ensure c) := ⟨rfl, fun _ ↦ rfl⟩
  have h1 : SameCnt s ((s.ensure c).slot c).2 := h0.trans (slot_sameCnt _ c)
  have h2 : SameCnt s ((s.ensure c).slot c).2.abandon := ⟨h1.1, h1.2⟩
  unfold SegMem.read
  dsimp only
  split
  · exact (cnt_bump _ c i).trans (by rw [h2.cnt])
  · exact (cnt_bump _ c i).trans (by rw [h1.cnt])

variable [GPowTable T] [SharedGPowTable T]

/-- **A segment's operations count**, on the cells as it sees them. -/
theorem counting : Counting (M := SegMem T) SegMem.cnt where
  ensure _ _ := rfl
  written s c := by
    show SegMem.cnt (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2 = _
    have := (observe_sameCnt s c).cnt
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c := by
    show SegMem.cnt (match s.observe c with | (x, s) => (x.word, s)).2 = _
    have := (observe_sameCnt s c).cnt
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read := cnt_read
  put s c v m' e := by cases e; exact (put_sameCnt s c v).cnt
  bump := cnt_bump
  derefCell s a b m' e := by cases e; exact (derefCell_sameCnt s a b).cnt
  row _ _ := rfl
  gNote s k := by
    show SegMem.cnt (s.gNote k) = _
    unfold SegMem.gNote; split <;> rfl
  gGrow s k := by
    show SegMem.cnt (s.gGrow k) = _
    unfold SegMem.gGrow; split <;> rfl
  gPow s k := by
    show SegMem.cnt (s.gPow k).2 = _
    unfold SegMem.gPow; split <;> rfl
  gLogBelow s x b := by
    show SegMem.cnt (s.gLogBelow x b).2 = _
    unfold SegMem.gLogBelow
    split
    · rfl
    · split <;> rfl

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk counts its rows**: each cell's count, as the segment sees it, rises by the
times its rows name it, and each pc's bytecode count by the rows at it, at most one a step. -/
theorem segWalk_counts {plan : Plan} {prog : LeanIsaProgram} (hsz : plan.prog.size ≤ 2 ^ 32)
    {stop : Stop} {x y : WalkState T × SegOut}
    (h : Walk (segInterp plan) stop x (.ok (true, y))) {rs : List PassRow}
    (hrs : SegRows plan prog stop x rs) :
    (∀ k, (toSegMem y).cnt k = (toSegMem x).cnt k + esCnt (rs.map (·.emit)) k) ∧
      ∀ i, y.2.1.bytecodeCount i = x.2.1.bytecodeCount i + esBc (rs.map (·.emit)) i ∧
        y.2.1.bytecodeCount i + x.2.1.steps ≤ x.2.1.bytecodeCount i + y.2.1.steps := by
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at h
  induction h generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | stopped hh hrc =>
    cases hr
    cases hrs with
    | done => exact ⟨fun k ↦ by simp [esCnt], fun i ↦ ⟨by simp [esBc], Nat.le_refl _⟩⟩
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
      obtain ⟨ih1, ih2⟩ := ih hrs' hr
      obtain ⟨y', hw', hz, -⟩ := segStep_eq hst
      have hpc : x.2.1.pc < 2 ^ 32 := by
        have hh' : walkHead plan x.2.1 = .ok false := hh
        unfold walkHead at hh'
        dsimp only at hh'
        split_ifs at hh' <;> omega
      have h1 : ∀ k, y'.cnt k = (toSegMem x).cnt k + (segPassRow plan prog x).emit.cells.count k :=
        walkStepM_counts SegMem.counting prog hw'
      have h3 : ∀ i, z.2.1.bytecodeCount i = x.2.1.bytecodeCount i +
          if (segPassRow plan prog x).emit.pc.toNat = i then 1 else 0 := walkStepM_bc prog hw' hpc
      refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
      · rw [ih1 k, hz, h1 k]
        simp only [esCnt, List.map_cons, List.flatMap_cons, List.count_append]
        exact Nat.add_assoc _ _ _
      · obtain ⟨h4, h5⟩ := ih2 i
        have h6 : z.2.1.steps = x.2.1.steps + 1 := (Execute.walkStepM_steps hw').1
        rw [h3 i] at h4 h5
        simp only [esBc, List.map_cons, List.countP_cons, decide_eq_true_eq] at h4 ⊢
        refine ⟨by omega, ?_⟩
        split at h5 <;> omega

end

end ProverAsm.Model.Segments
