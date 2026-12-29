module

public import ProverAsm.Model.Segments.RunTrace
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Execute.EmitBc

/-!
# The lanes that a run hands `keccak_steps`

Each `KECCAK` pushes the state that it permutes (`runOp`'s `KECCAK` arm). `LanesAt`: the states pushed are the inputs of the `KECCAK` steps of the emits, read
from the cells of the memory (`laneIn`), which are written and hold no third limb.

- `LanesAt.keep`: a memory that keeps the written cells keeps it, as a cell is written once;
- `LanesAt.step`: a pass of `walk` keeps it;
- `RunSteps.ends`: what a run of `execute_once`, with segments or without them, ends with.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-- **The state that a `KECCAK` step permutes**: its input from the two low limbs of the 17 cells that it reads, of words `w`; `none` for another step. -/
def laneIn (plan : Plan) (w : Nat → E) (e : Trace.Emit) : Option KeccakState :=
  match plan.prog[e.pc.toNat]? with
  | some (.keccak _ _ _ _ _ _ flags) => keccakInputOf flags ((e.cells.take 17).map fun c ↦ ((w c).c0, (w c).c1))
  | _ => none

variable {T : Type}

/-- **The states `ks` are the inputs of the `KECCAK` steps among `es`**, in order, as the memory `m` holds their cells. -/
structure LanesAt (plan : Plan) (m : Mem T) (ks : Array KeccakState) (es : List Trace.Emit) : Prop where
  eq : ks.toList = es.filterMap (laneIn plan fun c ↦ (m.cells c).word)
  read : ∀ e ∈ es, ∀ mo tail b8 cap out x flags, plan.prog[e.pc.toNat]? = some (.keccak mo tail b8 cap out x flags) →
    (laneIn plan (fun c ↦ (m.cells c).word) e).isSome ∧
      ∀ c ∈ e.cells.take 17, (m.cells c).state = .written ∧ (m.cells c).word.c2 = 0

end

public section

variable {T : Type}

theorem laneIn_congr {plan : Plan} {w w' : Nat → E} {e : Trace.Emit}
    (h : ∀ mo tail b8 cap out x flags, plan.prog[e.pc.toNat]? = some (.keccak mo tail b8 cap out x flags) → ∀ c ∈ e.cells.take 17, w' c = w c) :
    laneIn plan w' e = laneIn plan w e := by
  unfold laneIn
  split
  · next heq => exact congrArg _ (List.map_congr_left fun c hc ↦ by rw [h _ _ _ _ _ _ _ heq c hc])
  · rfl

theorem lanesAt_nil {plan : Plan} (m : Mem T) : LanesAt plan m #[] [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- **A memory that keeps the written cells keeps the lanes.** -/
theorem LanesAt.keep {plan : Plan} {m m' : Mem T} {ks : Array KeccakState} {es : List Trace.Emit} (h : LanesAt plan m ks es)
    (hk : Mem.KeepsWritten m m') : LanesAt plan m' ks es := by
  have hl : ∀ e ∈ es, laneIn plan (fun c ↦ (m'.cells c).word) e = laneIn plan (fun c ↦ (m.cells c).word) e := fun e he ↦
    laneIn_congr fun mo tail b8 cap out x flags hp c hc ↦ (hk c ((h.read e he mo tail b8 cap out x flags hp).2 c hc).1).2
  refine ⟨h.eq.trans (List.filterMap_congr fun e he ↦ (hl e he).symm), fun e he mo tail b8 cap out x flags hp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.read e he mo tail b8 cap out x flags hp
  refine ⟨by rw [hl e he]; exact h1, fun c hc ↦ ?_⟩
  obtain ⟨a, b⟩ := h2 c hc
  obtain ⟨a', b'⟩ := hk c a
  exact ⟨a', by rw [b']; exact b⟩

/-- **`KECCAK`'s reads** give the two low limbs of the cells, which they leave written, with no third limb. -/
theorem keccakReads_written : ∀ {cs : List Nat} {m : Mem T} {ws : List (K × K)} {m' : Mem T}, keccakReads m cs = .ok (ws, m') →
    Mem.KeepsWritten m m' ∧ ws = cs.map (fun c ↦ ((m'.cells c).word.c0, (m'.cells c).word.c1)) ∧
      ∀ c ∈ cs, (m'.cells c).state = .written ∧ (m'.cells c).word.c2 = 0
  | [], m, ws, m', h => by
    cases h
    exact ⟨.refl _, rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | c :: cs, m, ws, m', h => by
    simp only [keccakReads, bind, Except.bind] at h
    split_ifs at h with h0
    split at h
    · cases h
    · rename_i y hy
      obtain ⟨ws1, m1⟩ := y
      cases h
      obtain ⟨k1, e1, r1⟩ := keccakReads_written hy
      have hc : ((m.read c).2.2.cells c).state = .written ∧ ((m.read c).2.2.cells c).word = (m.read c).1 := by
        rw [read_cells, read_fst]
        simp
      obtain ⟨w1, w2⟩ := k1 c hc.1
      have hw : (m1.cells c).word = (m.read c).1 := w2.trans hc.2
      refine ⟨(Mem.keeps_read m c).trans k1, by rw [List.map_cons, hw, ← e1], fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨w1, by rw [hw]; exact not_not.1 h0⟩
      · exact r1 x hx

private theorem bind_ok {ε α β : Type} {X : Except ε α} {f : α → Except ε β} {b : β} (h : (X >>= f) = .ok b) : ∃ a, X = .ok a ∧ f a = .ok b := by
  cases X with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable [GPowTable T]

/-- Step through an instruction's binds to its result. -/
local macro "ks_same" : tactic => `(tactic| repeat' (first
  | with_reducible exact okP_throw _
  | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
  | ((with_reducible refine okP_pure ?_); rfl)
  | split))

/-- An instruction that is no `KECCAK` pushes no lanes. -/
theorem runOp_ks_same {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op} {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (h : runOp plan ks m r op = .ok (m', r', ks')) (hk : op.isKeccak = false) : ks' = ks := by
  revert h
  suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ y.2.2 = ks) (runOp plan ks m r op) from this (m', r', ks')
  cases op with
  | xor a b c => rw [runOp_xor]; exact okP_bind (okP_any _) fun _ _ ↦ okP_pure rfl
  | mul a b c => rw [runOp_mul]; exact okP_bind (okP_any _) fun _ _ ↦ okP_pure rfl
  | set o k => simp only [runOp]; ks_same
  | deref o1 o2 o3 mode => rw [runOp_deref]; dsimp only; ks_same
  | jump c d f => simp only [runOp]; ks_same
  | keccak => cases hk

/-- The hints at a pc keep the written cells. -/
theorem hintsFold_keeps : ∀ {hs : List (RHint × Nat)} {m : Mem T} {r : Run} {m' : Mem T} {r' : Run},
    hs.foldlM hintStep (m, r) = .ok (m', r') → Mem.KeepsWritten m m'
  | [], m, r, m', r', h => by cases h; exact .refl _
  | (h, sid) :: hs, m, r, m', r', hf => by
    rw [List.foldlM_cons] at hf
    simp only [bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i q hq
      obtain ⟨m1, r1⟩ := q
      have hq' : runHint m r h sid = .ok (m1, r1) := hq
      exact (runHintS_pres (Segments.mem_keepsWritten_preserves m) r h sid m r1 m1 (.refl _) (by rw [runHint_eq_M, hq']; rfl)).trans
        (hintsFold_keeps hf)

/-- An instruction keeps the written cells. -/
theorem runOp_keeps {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op} {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (h : runOp plan ks m r op = .ok (m', r', ks')) : Mem.KeepsWritten m m' :=
  runOpS_pres (Segments.mem_keepsWritten_preserves m) plan ks r op m (r', ks') m' (.refl _) (by rw [runOp_eq_M, h]; rfl)

/-- **An instruction's lanes**: a `KECCAK` pushes the state that it permutes, its input from the cells that it reads as the memory after it holds them;
another instruction pushes none. -/
theorem runOp_lanes {plan : Plan} (prog : LeanIsaProgram) {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op} {m' : Mem T} {r' : Run}
    {ks' : Array KeccakState} (h : runOp plan ks m r op = .ok (m', r', ks')) (hpc : r.pc < 2 ^ 32) (hop : plan.prog[r.pc]? = some op)
    {es : List Trace.Emit} (hk : Mem.KeepsWritten m m') (hl : LanesAt plan m ks es) : LanesAt plan m' ks' (es ++ [emitOf prog m r op]) := by
  have hl' := hl.keep hk
  have hpc' : plan.prog[(emitOf prog m r op).pc.toNat]? = some op := by
    rw [(emitOf_head prog m r op).1, toNat_ofNat_lt hpc]
    exact hop
  by_cases hkc : ∃ mo tail b8 cap out x flags, op = .keccak mo tail b8 cap out x flags
  · obtain ⟨mo, tail, b8, cap, out, x, flags, rfl⟩ := hkc
    simp only [runOp] at h
    obtain ⟨cells, hc, h⟩ := bind_ok h
    obtain ⟨⟨reads, m1⟩, hr, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · rename_i lanes hin
      obtain ⟨base, -, h⟩ := bind_ok h
      obtain ⟨m2, hw, h⟩ := bind_ok h
      cases h
      obtain ⟨-, e1, r1⟩ := keccakReads_written hr
      have hkw : Mem.KeepsWritten m1 m' := by
        refine keccakWriteS_pres (Segments.mem_keepsWritten_preserves m1) base flags (keccakF1600 lanes) m1 () m' (.refl _) ?_
        rw [keccakWrite_eq_M, hw]
        rfl
      have hcells : (emitOf prog m r (.keccak mo tail b8 cap out x flags)).cells.take 17 = cells := by
        rw [keccakCellsOf_ok hc]
        exact List.take_left' (by simp)
      have hlane : laneIn plan (fun c ↦ (m'.cells c).word) (emitOf prog m r (.keccak mo tail b8 cap out x flags)) = some lanes := by
        unfold laneIn
        rw [hpc', hcells]
        dsimp only
        rw [← hin, e1]
        exact congrArg _ (List.map_congr_left fun c hc ↦ by rw [(hkw c (r1 c hc).1).2])
      refine ⟨?_, fun e he mo' tail' b8' cap' out' x' flags' hp ↦ ?_⟩
      · rw [List.filterMap_append, ← hl'.eq]
        simp [hlane]
      · rcases List.mem_append.1 he with he | he
        · exact hl'.read e he _ _ _ _ _ _ _ hp
        · obtain rfl := List.mem_singleton.1 he
          refine ⟨by rw [hlane]; rfl, fun c hc ↦ ?_⟩
          rw [hcells] at hc
          obtain ⟨a, b⟩ := r1 c hc
          obtain ⟨a', b'⟩ := hkw c a
          exact ⟨a', by rw [b']; exact b⟩
    · cases h
  · have hne : ∀ mo tail b8 cap out x flags, some op ≠ some (Op.keccak mo tail b8 cap out x flags) := fun _ _ _ _ _ _ _ e ↦
      hkc ⟨_, _, _, _, _, _, _, Option.some.inj e⟩
    have hks : ks' = ks := runOp_ks_same h (by
      cases op with
      | keccak mo tail b8 cap out x flags => exact absurd ⟨_, _, _, _, _, _, _, rfl⟩ hkc
      | _ => rfl)
    subst hks
    have hlane : laneIn plan (fun c ↦ (m'.cells c).word) (emitOf prog m r op) = none := by
      unfold laneIn
      rw [hpc']
      split
      · next heq => exact absurd heq (hne _ _ _ _ _ _ _)
      · rfl
    refine ⟨?_, fun e he mo' tail' b8' cap' out' x' flags' hp ↦ ?_⟩
    · rw [List.filterMap_append, ← hl'.eq]
      simp [hlane]
    · rcases List.mem_append.1 he with he | he
      · exact hl'.read e he _ _ _ _ _ _ _ hp
      · obtain rfl := List.mem_singleton.1 he
        rw [hpc'] at hp
        exact absurd hp (hne _ _ _ _ _ _ _)

/-- **A pass of `walk` keeps the lanes**, with its emit. -/
theorem LanesAt.step {plan : Plan} (prog : LeanIsaProgram) (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) {ks : Array KeccakState} {m : Mem T} {r : Run} {m' : Mem T}
    {r' : Run} {ks' : Array KeccakState} (hh : walkHead plan r = .ok false) (h : walkStep plan ks m r = .ok (m', r', ks')) {es : List Trace.Emit}
    (hl : LanesAt plan m ks es) : LanesAt plan m' ks' (es ++ [stepEmit plan prog m r]) := by
  have hpc : r.pc < plan.prog.size := by
    unfold walkHead at hh
    dsimp only at hh
    split_ifs at hh with h1 h2
    all_goals omega
  unfold walkStep at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i x hx
  cases h
  rw [stepAt_eq] at hx
  simp only [bind, Except.bind] at hx
  rcases he : (plan.hintsAt r.pc).foldlM hintStep (m, r) with e | ⟨m1, r1⟩
  · rw [he] at hx; cases hx
  rw [he] at hx
  dsimp only at hx
  have hpc1 : r1.pc = r.pc := (hintsFold_bc he).2
  have hk1 : Mem.KeepsWritten m m1 := hintsFold_keeps he
  have hfrom : stepEmit plan prog m r = emitOf prog (m1.gGrow (max (r1.pc + 2) r1.fp))
      { r1 with bytecodeCount := fun i ↦ (if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i) } (plan.prog[r1.pc]!) := by
    unfold stepEmit stepFrom
    rw [he]
  rw [hfrom]
  have hg : Mem.KeepsWritten m1 (m1.gGrow (max (r1.pc + 2) r1.fp)) := fun _ h ↦ ⟨h, rfl⟩
  refine runOp_lanes prog hx (by show r1.pc < _; omega) ?_ ?_ (hl.keep (hk1.trans hg))
  · show plan.prog[r1.pc]? = _
    rw [hpc1, Array.getElem?_eq_getElem hpc, getElem!_pos plan.prog r.pc hpc]
  · exact runOp_keeps hx

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Mem GPowTable LawfulGPowTable ExecError Arms GInj PlanRel StRelG StreamRel walk walkEmits walkStep maxSteps
  maxIndex LanesAt lanesAt_nil)
open ProverAsm.Model.Trace (CountRow)

public section

variable {T : Type} [GPowTable T] {plan : Plan} {prog : LeanIsaProgram}

/-- A serial piece keeps the lanes. -/
theorem reachRows_lanes (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) {x t : WalkState T} {rs es : List Trace.Emit}
    (h : ReachRows (execInterp plan) (stepRow plan prog) x t rs) (hl : LanesAt plan x.1 x.2.2 es) : LanesAt plan t.1 t.2.2 (es ++ rs) := by
  induction h generalizing es with
  | refl => rwa [List.append_nil]
  | @step x t u rs hh hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    have := ih (hl.step prog hsz hpos hh hs')
    rwa [List.append_assoc, List.singleton_append] at this

/-- A serial walk keeps the lanes. -/
theorem walkRows_lanes (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) {stop : Stop} {x y : WalkState T} {b : Bool} {rs es : List Trace.Emit}
    (hw : Walk (execInterp plan) stop x (.ok (b, y))) (h : WalkRows (execInterp plan) (stepRow plan prog) stop x rs)
    (hl : LanesAt plan x.1 x.2.2 es) : LanesAt plan y.1 y.2.2 (es ++ rs) := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × WalkState T)) = r at hw
  induction hw generalizing rs es with
  | @halt x hh =>
    cases hr
    cases h with
    | done => rwa [List.append_nil]
    | next hh' _ _ _ => rw [hh] at hh'; cases hh'
  | fault => cases hr
  | @stopped x hh hrc =>
    cases hr
    cases h with
    | done => rwa [List.append_nil]
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | fail => cases hr
  | @next x z res hh hrc hs _ ih =>
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'; cases hs'
      have hs2 : walkStep plan x.2.2 x.1 x.2.1 = .ok (z.1, z.2.1, z.2.2) := hs
      have := ih hrs (hl.step prog hsz hpos hh hs2) hr
      rwa [List.append_assoc, List.singleton_append] at this

variable [SharedGPowTable T] [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx}

omit [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- A serial piece from a tracked state whose run succeeds ends in one with the same run. -/
theorem reaches_run (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)
    {x t : WalkState T} (h : Reaches (execInterp plan) x t) {σ : Exec.St} (hσ : StRelG names C x.1 x.2.1 σ) (hok : ∃ σf, specRun C σ = .ok σf) :
    ∃ σ', specRun C σ = specRun C σ' ∧ StRelG names C t.1 t.2.1 σ' := by
  obtain ⟨σ', he, ht⟩ := reaches_tracks hg A hP hsz hpos h (K := x.2.2.size + specKeccaks C σ) (.inl ⟨hσ, rfl⟩)
  rcases ht with ⟨ht, _⟩ | ⟨_, e', he', _⟩
  · exact ⟨σ', he, ht⟩
  · obtain ⟨σf, hf⟩ := hok
    rw [he, he'] at hf
    cases hf

omit [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- A walk that halts, from a tracked state whose run succeeds, ends in a state related to the run's end. -/
theorem halts_run (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)
    {stop : Stop} {x y : WalkState T} (h : Walk (execInterp plan) stop x (.ok (false, y))) {σ : Exec.St} (hσ : StRelG names C x.1 x.2.1 σ)
    (hok : ∃ σf, specRun C σ = .ok σf) : ∃ σ', specRun C σ = .ok σ' ∧ StRelG names C y.1 y.2.1 σ' := by
  rcases loopsSim_of_walkSim (walk_tracks hg A hP hsz hpos h (K := x.2.2.size + specKeccaks C σ) (.inl ⟨hσ, rfl⟩)) with
    ⟨σ', h1, h2, -⟩ | ⟨-, e', he, -⟩
  · exact ⟨σ', h1, h2⟩
  · obtain ⟨σf, hf⟩ := hok
    rw [he] at hf
    cases hf

/-- **A run with segments keeps the lanes and the serial memory's bounds, and ends where the statement's run ends**: a merge leaves the serial memory's
cells, its counts and the states that the serial run pushes. -/
theorem loopsRows_lanes (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)
    {threads : Nat} {s y : WalkState T} {rows : List CountRow} (h : LoopsRows plan prog threads s y rows) :
    ∀ {σ : Exec.St} {es : List Trace.Emit}, StRelG names C s.1 s.2.1 σ → s.1.SerialOk → (∃ σf, specRun C σ = .ok σf) →
      LanesAt plan s.1 s.2.2 es → LanesAt plan y.1 y.2.2 (es ++ rows.map (·.emit)) ∧ y.1.SerialOk ∧
        ∃ σ', specRun C σ = .ok σ' ∧ StRelG names C y.1 y.2.1 σ' := by
  have hsz' : plan.prog.size ≤ maxIndex := le_trans hsz (Nat.pow_le_pow_right (by decide) (by decide))
  induction h with
  | done hw hrs =>
    intro _ _ hσ hc hok hl
    exact ⟨walkRows_lanes hsz hpos hw (walkRows_count hsz hrs hc.1).1 hl, walk_serialOk hw hc, halts_run hg A hP hsz hpos hw hσ hok⟩
  | brk hw hrs hq hrs' =>
    intro _ _ hσ hc hok hl
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    have hct := walk_serialOk hw hc
    have h1 := reachRows_lanes hsz hpos (reachRows_count hsz (hrs.reach hw) hc.1).1 hl
    obtain ⟨σt, he, ht⟩ := reaches_run hg A hP hsz hpos hw.reaches hσ hok
    rw [List.map_append, ← List.append_assoc, he]
    exact ⟨walkRows_lanes hsz hpos hq' (walkRows_count hsz hrs' hct.1).1 h1, walk_serialOk hq' hct, halts_run hg A hP hsz hpos hq' ht (he ▸ hok)⟩
  | @cont s t u y rs rs' rs'' hw hrs hq hrr _ ih =>
    intro σ es hσ hc hok hl
    have hr : Reaches (execInterp plan) s u := hw.reaches.trans hrr.reaches
    obtain ⟨σu, he, hu⟩ := reaches_run hg A hP hsz hpos hr hσ hok
    have hct := walk_serialOk hw hc
    have h1 := reachRows_lanes hsz hpos (reachRows_count hsz (hrs.reach hw) hc.1).1 hl
    have h2 := reachRows_lanes hsz hpos (reachRows_count hsz hrr hct.1).1 h1
    have h3 := ih hu (reaches_serialOk hr hc) (he ▸ hok) h2
    rw [List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc, he]
    exact h3
  | @dispatch s t v w y s' p n gs rs rs' rs'' rows hw hrs hq hrr hd hrsg hsr _ ih =>
    intro σ es hσ hc hok hl
    have hrv : Reaches (execInterp plan) s v := hw.reaches.trans hrr.reaches
    obtain ⟨σv, hev, hv⟩ := reaches_run hg A hP hsz hpos hrv hσ hok
    have hcv := reaches_serialOk hrv hc
    obtain ⟨t', ht', hwr, hgw, hrows⟩ := dispatch_countRows hsz' prog hv hcv (ready_of_prep hq) hd hrsg hsr
    obtain ⟨σt, het, htr⟩ := reaches_run hg A hP hsz hpos ht' hv (hev ▸ hok)
    have hct := walk_serialOk hw hc
    have h1 := reachRows_lanes hsz hpos (reachRows_count hsz (hrs.reach hw) hc.1).1 hl
    have h2 := reachRows_lanes hsz hpos (reachRows_count hsz hrr hct.1).1 h1
    have h3 := reachRows_lanes hsz hpos (reachRows_count hsz hrows hcv.1).1 h2
    have h4 : LanesAt plan w.1 w.2.2 (es ++ rs.map (·.emit) ++ rs'.map (·.emit) ++ rows.map (·.emit)) := by
      obtain ⟨e1, e2⟩ := h3
      refine ⟨?_, ?_⟩
      · rw [hwr.1.cells, hwr.2]; exact e1
      · rw [hwr.1.cells]; exact e2
    have h5 := ih (StRelG.of_rel htr hwr hgw) (Mem.SerialOk.of_rel (reaches_serialOk ht' hcv) hwr) (het ▸ hev ▸ hok) h4
    rw [List.map_append, List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, hev, het]
    exact h5

/-- **The end of a run of `execute_once`**, with segments or without them, where the statement's executor halts in `e`:

- the steps `es` are the serial walk's, from the start's memory `m`;
- `keccak_steps` are the inputs of their `KECCAK` steps;
- each cell's and each pc's count is its number of reads and of steps, and no cell's count is above `counts`;
- the state is related to the end of the statement's run, which gives `e`. -/
theorem RunSteps.ends {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice} (hC : Exec.Ctx.of prog adv = .ok C)
    (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e) {threads : Nat} {segments : Bool} {y : WalkState T}
    {es : List Trace.Emit} (h : RunSteps T plan prog threads segments (pi.word0, pi.word1) y es) :
    (∃ m, startMem T plan (pi.word0, pi.word1) = .ok m ∧ es = walkEmits plan prog .never #[] m (run0 plan)) ∧
      y.2.1.bytecodeCount = Trace.esBc es ∧ y.1.cnt = Trace.esCnt es ∧ LanesAt plan y.1 y.2.2 es ∧ y.1.SerialOk ∧
      ∃ σ : Exec.St, StRelG names C y.1 y.2.1 σ ∧ (⟨σ.mem.image.1, σ.mem.image.2, σ.steps⟩ : LeanVM.Semantics.Execution prog) = e := by
  have hser := h.serial hlog hC hP hstr hmf hex
  obtain ⟨m, hm, hrun⟩ := h
  obtain ⟨m', hm', he', hbc, hcnt⟩ := hser
  obtain rfl : m = m' := Except.ok.inj (hm.symm.trans hm')
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  obtain ⟨σ, hσ, hso, -, σf, hσf, hef⟩ := start_tracks hlog hC hP hstr hmf hex hm
  have hg := Execute.gInj
  have A := Execute.arms T
  refine ⟨⟨m, hm, he'⟩, hbc, hcnt, ?_⟩
  cases segments with
  | true =>
    obtain ⟨rows, hrows, rfl⟩ := hrun
    obtain ⟨h1, h2, σ', h3, h4⟩ := loopsRows_lanes hg A hP hsz hpos hrows hσ hso ⟨σf, hσf⟩ (lanesAt_nil m)
    obtain rfl := Except.ok.inj (h3.symm.trans hσf)
    exact ⟨by simpa using h1, h2, σ', h4, hef⟩
  | false =>
    obtain ⟨⟨b, hw⟩, he⟩ := hrun
    have hW := walk_never (T := T) plan #[] m (run0 plan)
    rw [hw] at hW
    change Walk _ _ _ (.ok (b, y)) at hW
    obtain ⟨rs, hrs⟩ := hW.rows (serialRow plan prog)
    have hR := (walkRows_count hsz hrs hso.1).1
    have h1 := walkRows_lanes hsz hpos hW hR (lanesAt_nil m)
    cases b with
    | true => exact absurd hW never_stops
    | false =>
      have hE := walkRows_halt hW hR
      rw [List.nil_append, ← hE, show walkEmits plan prog .never _ _ _ = es from he.symm] at h1
      obtain ⟨σ', h3, h4⟩ := halts_run hg A hP hsz hpos hW hσ ⟨σf, hσf⟩
      obtain rfl := Except.ok.inj (h3.symm.trans hσf)
      exact ⟨h1, walk_serialOk hW hso, σ', h4, hef⟩

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.RunSteps.ends
