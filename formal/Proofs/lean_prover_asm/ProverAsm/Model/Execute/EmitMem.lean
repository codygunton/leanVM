module

public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Execute.MemFacts

/-!
# On `Mem`, a pass's emit is `stepEmit`

`walk::<Mem>`'s pass pushes the row `emitOf` names on the state its instruction runs from
(`stepEmit`, `ProverAsm.Model.Execute.Emit`). The generic interpreter's emit (`passEmit`,
`ProverAsm.Model.Execute.EmitM`) reads the words the instruction itself read; they are the words
`emitOf` reads from memory where memory holds no word past `used` (`Mem.ZeroAbove`), which the
statement's relation gives (`MemRel.zeroAbove`). So on such a memory the two emits agree
(`runOpE_emit_mem`, `passEmit_mem`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Machine

@[expose] public section

variable {T : Type}

/-- Memory holds no word past `used`. -/
def Mem.ZeroAbove (m : Mem T) : Prop := ∀ c, m.used ≤ c → (m.cells c).word = 0

theorem Mem.word_eq_cells {m : Mem T} (h : m.ZeroAbove) (c : Nat) : m.word c = (m.cells c).word := by
  unfold Mem.word Mem.covered
  by_cases hc : c < m.used
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]; exact (h c (by omega)).symm

/-- The statement's relation leaves no word past `used`. -/
theorem MemRel.zeroAbove {m : Mem T} {sm : Exec.Mem} (h : MemRel m sm) : m.ZeroAbove := by
  intro c hc
  rw [h.word c]
  have := (h.above c (h.used ▸ hc)).1
  unfold Exec.Mem.peek
  rw [this]
  rfl

/-- A read keeps every word and grows `used`. -/
theorem Mem.read_word (m : Mem T) (c i : Nat) : ((m.read c).2.2.cells i).word = (m.cells i).word := by
  rw [read_cells]; split <;> simp_all

theorem Mem.used_le_read (m : Mem T) (c : Nat) : m.used ≤ (m.read c).2.2.used := by
  rw [read_used]; unfold Mem.ensure Mem.grow Mem.reserve; split <;> simp; omega

/-- Words kept and `used` grown keep `ZeroAbove`. -/
theorem Mem.ZeroAbove.of_le {m m' : Mem T} (h : m.ZeroAbove) (hw : ∀ i, (m'.cells i).word = (m.cells i).word)
    (hu : m.used ≤ m'.used) : m'.ZeroAbove := fun c hc ↦ by rw [hw]; exact h c (by omega)

/-- A `mapM` whose every success is `g`'s value is `map g`. -/
theorem mapM_ok_eq {α β ε : Type} {f : α → Except ε β} {g : α → β}
    (hf : ∀ a b, f a = .ok b → b = g a) : ∀ {l : List α} {bs : List β}, l.mapM f = .ok bs → bs = l.map g
  | [], bs, h => by cases h; rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs' hbs
        cases h
        rw [hf a b hb, mapM_ok_eq hf hbs, List.map_cons]

theorem cellAt_ok_eq {b o c : Nat} (h : cellAt b o = .ok c) : c = b + o := by
  unfold cellAt runAt at h
  split_ifs at h
  cases h; rfl

/-! ## The emit of an instruction on `Mem` -/

/-- Every success of `c` pushes the emit `E`. -/
def EmitIs {α : Type} (E : Trace.Emit) (c : MachineM (Mem T) (α × Trace.Emit)) : Prop :=
  ∀ m a m', c m = .ok (a, m') → a.2 = E

namespace EmitIs

variable {α β : Type} {E : Trace.Emit}

theorem bind {x : MachineM (Mem T) β} {f : β → MachineM (Mem T) (α × Trace.Emit)}
    (hf : ∀ b, EmitIs E (f b)) : EmitIs E (x >>= f) := by
  intro m a m' h
  rw [MachineM.bind_apply] at h
  rcases hx : x m with _ | ⟨b, m1⟩ <;> rw [hx] at h
  · cases h
  · exact hf b m1 a m' h

theorem pure {q : α × Trace.Emit} (hq : q.2 = E) :
    EmitIs E (Pure.pure q : MachineM (Mem T) (α × Trace.Emit)) := by
  intro m a m' h; rw [MachineM.pure_apply] at h; cases h; exact hq

theorem throw (e : Fault) :
    EmitIs E (MonadExcept.throw e : MachineM (Mem T) (α × Trace.Emit)) := by
  intro m a m' h; rw [MachineM.throw_apply] at h; cases h

theorem ite {c : Prop} [Decidable c] {x y : MachineM (Mem T) (α × Trace.Emit)} (hx : EmitIs E x)
    (hy : EmitIs E y) : EmitIs E (if c then x else y) := by
  split <;> assumption

end EmitIs

variable [GPowTable T]

/-- `KECCAK`'s reads on `Mem`: the words of its cells, memory's words kept and `used` grown. -/
theorem keccakReadsS_mem : ∀ {cs : List Nat} {m m' : Mem T} {ws : List (K × K)},
    (keccakReadsS cs : MachineM (Mem T) _) m = .ok (ws, m') →
    ws = cs.map (fun c ↦ ((m.cells c).word.c0, (m.cells c).word.c1)) ∧
      (∀ i, (m'.cells i).word = (m.cells i).word) ∧ m.used ≤ m'.used
  | [], m, m', ws, h => by cases h; exact ⟨rfl, fun _ ↦ rfl, le_rfl⟩
  | c :: cs, m, m', ws, h => by
    simp only [keccakReadsS, MachineM.bind_apply, readS_mem, Except.ok_bind'] at h
    split at h
    · cases h
    · rcases hr : (keccakReadsS cs : MachineM (Mem T) _) (m.read c).2.2 with err | ⟨ws', m''⟩
      · rw [MachineM.bind_apply, hr] at h; cases h
      · rw [MachineM.bind_apply, hr] at h
        cases h
        obtain ⟨h1, h2, h3⟩ := keccakReadsS_mem hr
        refine ⟨?_, fun i ↦ (h2 i).trans (Mem.read_word m c i), le_trans (Mem.used_le_read m c) h3⟩
        rw [h1, read_fst, List.map_cons]
        simp only [Mem.read_word]

/-- Close an `EmitIs` goal whose emit does not depend on the computation's results. -/
local macro "emit_const" : tactic => `(tactic| repeat' (first
  | (refine EmitIs.bind fun _ ↦ ?_)
  | (refine EmitIs.pure ?_; rfl)
  | exact EmitIs.throw _
  | (refine EmitIs.ite ?_ ?_)
  | split))

/-- `KECCAK`'s placed write on `Mem` returns the fills of the written cells' words. -/
theorem keccakWriteE_mem {m m' : Mem T} (hz : m.ZeroAbove) {base : Nat} {flags : KeccakFlags}
    {output : KeccakState} {placed : Vector UInt64 4}
    (h : (keccakWriteE base flags output : MachineM (Mem T) _) m = .ok (placed, m')) :
    placed = match flags.place with
      | some c => placeFillsOf ((List.range flags.written).map fun j ↦
          ((m.cells (base + j)).word.c0, (m.cells (base + j)).word.c1)) (2 * c.val)
      | none => Vector.replicate 4 0 := by
  unfold keccakWriteE at h
  cases hp : flags.place <;> simp only [hp] at h ⊢
  · simp only [MachineM.bind_apply] at h
    rcases hf : ((List.range flags.written).forM fun j ↦ do
        putCountedS (← cellAt base j)
          (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩) :
        MachineM (Mem T) Unit) m with err | ⟨_, m1⟩ <;> rw [hf] at h
    · cases h
    · simp only [Except.ok_bind', MachineM.pure_apply] at h; cases h; rfl
  · simp only [MachineM.bind_apply, MachineM.monadLift_apply] at h
    rcases ho : (List.range flags.written).mapM (fun j ↦ cellAt base j) with err | outs <;>
      rw [ho] at h
    · cases h
    have houts := mapM_ok_eq (g := (base + ·)) (fun _ _ h ↦ cellAt_ok_eq h) ho
    subst houts
    simp only [Except.ok_bind', getsS_mem, List.map_map] at h
    revert h
    generalize ((List.range flags.written).map (base + ·)).zip _ = l
    intro h
    rcases hf : (l.forM fun (a, (w0, w1)) ↦ (putCountedS a (E.ofLimbs w0 w1 0) :
        MachineM (Mem T) Unit)) m with err | ⟨_, m1⟩ <;> rw [hf] at h
    · cases h
    · simp only [Except.ok_bind', MachineM.pure_apply] at h
      cases h
      simp only [Function.comp_def, Mem.word_eq_cells hz]

/-- **On `Mem`, an instruction's emit is `emitOf`'s**, on a memory with no word past `used`. -/
theorem runOpE_emit_mem {plan : Plan} {prog : LeanIsaProgram} {ks : Array KeccakState} {r : Run}
    {m : Mem T} (hz : m.ZeroAbove) {op : Op} {x : (Run × Array KeccakState) × Trace.Emit}
    {m' : Mem T} (h : runOpE plan prog ks r op m = .ok (x, m')) : x.2 = emitOf prog m r op := by
  cases op
  case deref o1 o2 o3 mode =>
    rcases hc : cellAt r.fp o1 with err | a1
    · simp only [runOpE, hc, MachineM.bind_apply, MachineM.monadLift_apply,
        Except.error_bind'] at h
      cases h
    have ha1 := cellAt_ok_eq hc
    subst ha1
    simp only [runOpE, hc, MachineM.bind_apply, MachineM.monadLift_apply,
      Except.ok_bind', readS_mem] at h
    rcases hp : asBase (m.read (r.fp + o1)).1 with _ | pAddr
    · simp only [hp, MachineM.throw_apply] at h; cases h
    simp only [hp, MachineM.bind_apply, gLogBelowS_mem] at h
    -- The second cell: the pointer's log plus `o2`, or the product's log.
    have hE : ∀ a2, emitOf prog m r (.deref o1 o2 o3 mode) =
        { emitBase prog r with cells := [r.fp + o1, a2, r.fp + o3] } →
        ∀ m1, (do
          let a3 ← liftM (cellAt r.fp o3)
          match mode with
            | DerefMode.cell => do
              derefCellS a2 a3
              bumpS a2
              bumpS a3
              rowS 3
              pure (({ r with pc := r.pc + 1 }, ks),
                { emitBase prog r with cells := [r.fp + o1, a2, r.fp + o3] })
            | DerefMode.pc => do
              putS a2 (ofK (← gNotePowS (r.pc + 2)))
              bumpS a2
              bumpS a3
              rowS 3
              pure (({ r with pc := r.pc + 1 }, ks),
                { emitBase prog r with cells := [r.fp + o1, a2, r.fp + o3] })
            | DerefMode.fp => do
              putS a2 (ofK (← gNotePowS r.fp))
              bumpS a2
              bumpS a3
              rowS 3
              pure (({ r with pc := r.pc + 1 }, ks),
                { emitBase prog r with cells := [r.fp + o1, a2, r.fp + o3] }) :
            MachineM (Mem T) ((Run × Array KeccakState) × Trace.Emit)) m1 = .ok (x, m') →
        x.2 = emitOf prog m r (.deref o1 o2 o3 mode) := by
      intro a2 ht m1 h
      rw [ht]
      exact (show EmitIs _ _ by emit_const) m1 x m' h
    rcases hg : (m.read (r.fp + o1)).2.2.gLogBelow pAddr maxCells with ⟨_ | b, m2⟩ <;>
      rw [hg] at h <;> simp only [Except.ok_bind'] at h
    · simp only [MachineM.bind_apply, gLogOrS_mem] at h
      unfold Mem.gLogOr at h
      rcases hg2 : m2.gLogBelow (pAddr * g ^ o2) maxCells with ⟨_ | k, m3⟩ <;> rw [hg2] at h
      · cases h
      · refine hE k ?_ m3 h
        simp [emitOf, derefTarget, derefFrom, hp, hg, hg2]
    · by_cases hlt : b + o2 < maxCells
      · simp only [hlt, ↓reduceIte, MachineM.bind_apply, MachineM.pure_apply, Except.ok_bind'] at h
        refine hE (b + o2) ?_ m2 h
        simp [emitOf, derefTarget, derefFrom, hp, hg, hlt]
      · simp only [hlt, ↓reduceIte, MachineM.bind_apply, gLogOrS_mem] at h
        unfold Mem.gLogOr at h
        rcases hg2 : m2.gLogBelow (pAddr * g ^ o2) maxCells with ⟨_ | k, m3⟩ <;> rw [hg2] at h
        · cases h
        · refine hE k ?_ m3 h
          simp [emitOf, derefTarget, derefFrom, hp, hg, hg2, hlt]
  case keccak mo tail b8 cap out xs flags =>
    simp only [runOpE, MachineM.bind_apply, MachineM.monadLift_apply] at h
    rcases hcs : (List.range 17).mapM (fun c ↦ do
        let __do_lift ← cellAt r.fp (cellParts (keccakOffsets mo tail b8 cap out xs) c).1
        cellAt __do_lift (cellParts (keccakOffsets mo tail b8 cap out xs) c).2) with err | cells <;>
      rw [hcs] at h
    · cases h
    have hcells : cells = (List.range 17).map fun c ↦
        r.fp + (cellParts (keccakOffsets mo tail b8 cap out xs) c).1 +
          (cellParts (keccakOffsets mo tail b8 cap out xs) c).2 := by
      refine mapM_ok_eq (fun c y hy ↦ ?_) hcs
      simp only [bind, Except.bind] at hy
      split at hy
      · cases hy
      · rename_i a ha
        rw [cellAt_ok_eq hy, cellAt_ok_eq ha]
    simp only [Except.ok_bind'] at h
    rcases hrd : (keccakReadsS cells : MachineM (Mem T) _) m with err | ⟨reads, m1⟩ <;> rw [hrd] at h
    · cases h
    obtain ⟨hreads, hw1, hu1⟩ := keccakReadsS_mem hrd
    simp only [Except.ok_bind'] at h
    rcases hin : keccakInputOf flags reads with _ | lanes <;> rw [hin] at h
    · cases h
    simp only [MachineM.bind_apply, MachineM.monadLift_apply] at h
    rcases hb : cellAt r.fp out with err | base <;> rw [hb] at h
    · cases h
    have hbase := cellAt_ok_eq hb
    subst hbase
    simp only [Except.ok_bind'] at h
    rcases hwr : (keccakWriteE (r.fp + out) flags (keccakF1600 lanes) : MachineM (Mem T) _) m1 with
      err | ⟨placed, m2⟩ <;> rw [hwr] at h
    · cases h
    have hz1 : m1.ZeroAbove := hz.of_le hw1 hu1
    have hpl := keccakWriteE_mem hz1 hwr
    simp only [Except.ok_bind', rowS, MachineM.pure_apply] at h
    cases h
    subst hcells hreads
    simp only [emitOf, hpl, hw1, Mem.word_eq_cells hz, List.map_map, Function.comp_def,
      Nat.add_assoc]
    cases flags.place <;> rfl
  all_goals
    refine (show EmitIs (emitOf prog m r _) (runOpE plan prog ks r _) by
      unfold runOpE; emit_const) m _ _ h

/-- The hints of a pass over `Mem` are the `Mem` interpreter's. -/
theorem hintsFoldS_mem (l : List (RHint × Nat)) (r : Run) (m : Mem T) :
    (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) r : MachineM (Mem T) Run) m =
      (l.foldlM hintStep (m, r)).map Prod.swap := by
  induction l generalizing r m with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldlM_cons, MachineM.bind_apply, runHint_eq_M, ih, Except.bind_eq',
      Except.map_eq_bind', Except.bind_assoc', Except.ok_bind', Prod.fst_swap, Prod.snd_swap,
      hintStep]

/-- **On `Mem`, a pass's emit is `stepEmit`'s**, where the hints leave no word past `used`. -/
theorem passEmit_mem {plan : Plan} {prog : LeanIsaProgram} {ks : Array KeccakState} {m : Mem T}
    {r : Run} {y : Mem T × Run × Array KeccakState} (hw : walkStep plan ks m r = .ok y)
    (hz : ∀ m1 r1, (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1) → m1.ZeroAbove) :
    passEmit plan prog ks m r = stepEmit plan prog m r := by
  have hwM : walkStepM plan ks m r = .ok y := by rw [walkStep_eq_M]; exact hw
  have hwE := walkStepE_of_M (prog := prog) hwM
  unfold walkStepE at hwE
  split at hwE
  · cases hwE
  rcases hst : stepAtE plan prog ks r m with err | ⟨⟨⟨r', ks'⟩, e⟩, m'⟩ <;> rw [hst] at hwE
  · cases hwE
  cases hwE
  unfold stepAtE at hst
  rw [MachineM.bind_apply, hintsFoldS_mem] at hst
  rcases hh : (plan.hintsAt r.pc).foldlM hintStep (m, r) with err | ⟨m1, r1⟩ <;> rw [hh] at hst
  · cases hst
  simp only [Except.map_eq_bind', Except.ok_bind', Prod.fst_swap, Prod.snd_swap,
    MachineM.bind_apply, gGrowS_mem] at hst
  have hz1 : (m1.gGrow (max (r1.pc + 2) r1.fp)).ZeroAbove := hz m1 r1 hh
  have he := runOpE_emit_mem hz1 hst
  unfold stepEmit stepFrom
  rw [hh]
  exact he

end

end ProverAsm.Model.Execute
