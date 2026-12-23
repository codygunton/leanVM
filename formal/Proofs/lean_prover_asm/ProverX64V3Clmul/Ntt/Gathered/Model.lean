module

public import ProverAsm.Model.Ntt.Drivers.Gathered
public import ProverAsm.Runtime.Sites.Commit.Ntt

/-!
# `GatheredPass::run`'s task closure: one claim in the model

The closure runs one claim `[lo, hi)` of the pass's tasks: the model's `gatheredPass` on the one
chunk `[(lo, hi)]`. Its contract (`GatheredRunSpec`) states the claim's effect as the site's
(`gatheredEff`): the tasks `lo, …, hi - 1` in order, each setting the rows it owns
(`gatheredOwn`, residues by batches of `batch`) to the layers on the source's replicas (`ownEff`).

- `owned_range`: tasks `lo, …, lo + n - 1` that own their slots set each slot one of them owns to
  `G v`, and leave the others (`owned_prefix` from `lo`).
- `src_reads`: a source's replicas read, at a row a task owns, only that task's rows.
- `claim_eq`: on the window's rows (every lane of a row, the lanes of a lane-major message's rows),
  the model's claim is the tasks' `ownEff` loop.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## Tasks from `lo` -/

section
variable {β : Type}

/-- **Tasks `lo, …, lo + n - 1` that own their slots** set each slot one of them owns to `G v` and
leave the others, if `G` at a slot reads only its task's slots and unowned ones. -/
theorem owned_range {own : Nat → Option Nat} {G : (Nat → β) → Nat → β} (hG : Reads own G) (lo : Nat) :
    ∀ (n : Nat) (v : Nat → β), (List.range' lo n).foldl (fun d i ↦ ownEff own G i d) v =
      fun p ↦ if (own p).any (fun t ↦ decide (lo ≤ t ∧ t < lo + n)) then G v p else v p
  | 0, v => by
    funext p
    cases own p <;> simp
  | n + 1, v => by
    rw [List.range'_concat, List.foldl_append, owned_range hG lo n v, List.foldl_cons, List.foldl_nil,
      Nat.one_mul]
    funext p
    show (if own p = some (lo + n) then G _ p else _) = _
    by_cases h : own p = some (lo + n)
    · have hany : (own p).any (fun t ↦ decide (lo ≤ t ∧ t < lo + (n + 1))) = true := by rw [h]; simp
      rw [ite_eq_left h, ite_eq_left hany]
      refine hG _ _ p (by rw [h]; exact Option.some_ne_none _) fun q hq ↦ ?_
      have hq' : (own q).any (fun t ↦ decide (lo ≤ t ∧ t < lo + n)) = false := by
        rcases hq with hq | hq <;> rw [hq] <;> simp [h]
      show (if (own q).any (fun t ↦ decide (lo ≤ t ∧ t < lo + n)) = true then G v q else v q) = v q
      simp only [hq', Bool.false_eq_true, ↓reduceIte]
    · have hany : (own p).any (fun t ↦ decide (lo ≤ t ∧ t < lo + (n + 1))) =
          (own p).any (fun t ↦ decide (lo ≤ t ∧ t < lo + n)) := by
        cases hp : own p with
        | none => rfl
        | some t =>
          have : t ≠ lo + n := fun e ↦ h (hp.trans (congrArg some e))
          simp only [Option.any_some, decide_eq_decide]
          omega
      rw [ite_eq_right h, hany]

end

/-! ## The owner and the source -/

/-- The owner of a row in a pass of `batch` residues a task. -/
abbrev ownOf (gp : Gathered) (batch : Nat) : Nat → Option Nat :=
  gatheredOwn (gp.D - gp.layer) gp.logStep batch gp.firstBlock (gp.held / gp.B)

/-- The layers a task writes at its rows, on the source's replicas of the buffer. -/
abbrev layersOf (gp : Gathered) (src : Source) : Buf → Buf :=
  fun f ↦ layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g (src.buf gp.B gp.firstRow gp.numNtts f)

/-- The owner is the row's block and residue's. -/
theorem ownOf_key (gp : Gathered) (batch p q : Nat)
    (h : (q / 2 ^ (gp.D - gp.layer), q % 2 ^ (gp.D - gp.layer - gp.g)) =
      (p / 2 ^ (gp.D - gp.layer), p % 2 ^ (gp.D - gp.layer - gp.g))) :
    ownOf gp batch q = ownOf gp batch p := by
  unfold ownOf gatheredOwn Gathered.logStep
  rw [show q / 2 ^ (gp.D - gp.layer) = p / 2 ^ (gp.D - gp.layer) from congrArg Prod.fst h,
    show q % 2 ^ (gp.D - gp.layer - gp.g) = p % 2 ^ (gp.D - gp.layer - gp.g) from congrArg Prod.snd h]

/-- **A source's replicas read, at a row a task owns, only that task's rows**: the buffer itself, the
window's first block at the row's offset, or a message held apart. -/
theorem src_reads (gp : Gathered) (hok : gp.Ok) (batch : Nat) (src : Source) :
    Reads (ownOf gp batch) fun f p ↦ src.buf gp.B gp.firstRow gp.numNtts f p := by
  cases src with
  | replicas => exact fun _ _ p _ h ↦ h p (.inl rfl)
  | inPlace =>
    have e := inPlaceSrc_reads (stepLog := gp.logStep) (blockLog := gp.D - gp.layer) (batch := batch)
      (firstBlock := gp.firstBlock) (nBlocks := gp.held / gp.B)
      (by unfold Gathered.logStep; omega)
    have hB : gp.firstBlock * 2 ^ (gp.D - gp.layer) = gp.firstRow := Nat.div_mul_cancel hok.first
    rw [hB] at e
    exact e
  | rows m => exact Reads.const _ _
  | lanes msg n => exact Reads.const _ _

/-- The layers on the source's replicas read, at a row a task owns, only that task's rows. -/
theorem layersOf_reads (gp : Gathered) (hok : gp.Ok) (batch : Nat) (src : Source) :
    Reads (ownOf gp batch) fun f ↦ layersOf gp src f :=
  (gatheredLayers_reads (AdditiveNtt.standard gp.D).twiddle hok.layer_g).comp_reads
    (fun p q h ↦ ownOf_key gp batch p q h) (src_reads gp hok batch src)

/-- A row's owner, in the window: the row's residue by batches. -/
theorem ownOf_any (gp : Gathered) (batch lo hi p : Nat) :
    (ownOf gp batch p).any (fun t ↦ decide (lo ≤ t ∧ t < lo + (hi - lo))) = true ↔
      p / gp.B ∈ gp.blocks ∧ lo ≤ p % gp.step / batch ∧ p % gp.step / batch < hi := by
  rw [Gathered.mem_blocks]
  unfold ownOf gatheredOwn Gathered.step Gathered.B
  by_cases hw : gp.firstBlock ≤ p / 2 ^ (gp.D - gp.layer) ∧
      p / 2 ^ (gp.D - gp.layer) < gp.firstBlock + gp.held / 2 ^ (gp.D - gp.layer)
  · rw [ite_eq_left hw]; simp only [Option.any_some, decide_eq_true_eq]; omega
  · rw [ite_eq_right hw]; simp only [Option.any_none, Bool.false_eq_true, false_iff]; tauto

/-! ## The claim -/

/-- The batch of residues a task takes: `8` with a lane-major message (`BATCH`), else `1`. -/
def batchOf : Source → Nat
  | .lanes .. => 8
  | _ => 1

theorem nodup_stagedTasks_one (m lo hi : Nat) : (stagedTasks m [(lo, hi)]).Nodup := by
  simp only [stagedTasks, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.nodup_flatMap]
  refine ⟨fun o _ ↦ (List.nodup_range' ..).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  exact List.nodup_range.imp fun {a b} hab ↦ by
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact hab (Prod.mk.inj h).1.symm

theorem mem_stagedTasks_one (m lo hi o tb : Nat) :
    (o, tb) ∈ stagedTasks m [(lo, hi)] ↔ o < m ∧ lo ≤ tb ∧ tb < hi := by
  simp only [stagedTasks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨o', ho', tb', htb', rfl, rfl⟩; omega
  · rintro ⟨ho, h1, h2⟩; exact ⟨o, ho, tb, by omega, rfl, rfl⟩

/-- **One claim of a gathered pass is its tasks' `ownEff` loop**: on the window's rows, every lane
(below `numNtts`, for a lane-major message, whose rows `numNtts` divides by octets), the model's run
of the chunk `[(lo, hi)]` is the tasks `lo, …, hi - 1` each setting the rows it owns to the layers
on the source's replicas of the buffer. -/
theorem claim_eq (gp : Gathered) (hok : gp.Ok) (src : Source) (lo hi : Nat)
    (hhi : hi ≤ src.tasks gp.step)
    (hlanes : ∀ msg n, src = .lanes msg n → 3 ≤ gp.logStep ∧ gp.numNtts % 8 = 0)
    (st : Buf × Buf) (p l : Nat) (hl : ∀ msg n, src = .lanes msg n → l < gp.numNtts) :
    (gatheredPass (AdditiveNtt.standard gp.D) gp src [(lo, hi)] st).1 p l =
      (List.range' lo (hi - lo)).foldl (fun d i ↦ ownEff (ownOf gp (batchOf src)) (layersOf gp src) i d) st.1 p l := by
  rw [owned_range (layersOf_reads gp hok (batchOf src) src) lo (hi - lo) st.1]
  have hpr := Nat.mod_lt p gp.step_pos
  cases src with
  | lanes msg n =>
    obtain ⟨h8, hn8⟩ := hlanes msg n rfl
    have hl' := hl msg n rfl
    have hfold : gatheredPass (AdditiveNtt.standard gp.D) gp (.lanes msg n) [(lo, hi)] st =
        (stagedTasks (gp.numNtts / 8) [(lo, hi)]).foldl
          (fun st k ↦ stagedTask (AdditiveNtt.standard gp.D) gp msg n k.1 k.2 st) st := by
      simp only [gatheredPass, forEachChunk, stagedTasks, List.foldl_flatMap, List.foldl_map]
    rw [hfold]
    simp only [batchOf]
    by_cases hc : p / gp.B ∈ gp.blocks ∧ lo ≤ p % gp.step / 8 ∧ p % gp.step / 8 < hi
    · simp only [(ownOf_any gp 8 lo hi p).2 hc, ↓reduceIte]
      have htb : p % gp.step / 8 < gp.step / 8 := by
        have : 2 ^ 3 ∣ gp.step := Nat.pow_dvd_pow 2 h8
        omega
      exact foldl_disjoint Prod.fst _ (fun k p l ↦ p / gp.B ∈ gp.blocks ∧ p % gp.step / 8 = k.2 ∧ l / 8 = k.1)
        st.1 _ (fun a b p l ha hb ↦ Prod.ext (by omega) (by omega))
        (fun k s p l hn ↦ stagedTask_out _ gp msg n k.1 k.2 s p l hn) _
        (fun k hk s _ p l hc ↦ stagedTask_in gp hok h8 msg n k.1 k.2
          (by have := (mem_stagedTasks_one _ lo hi _ _).1 hk; simp only [Source.tasks] at hhi; omega)
          s st.1 p l hc)
        st (nodup_stagedTasks_one _ lo hi) (fun _ _ _ _ _ ↦ rfl) (l / 8, p % gp.step / 8)
        ((mem_stagedTasks_one _ lo hi _ _).2 ⟨by omega, hc.2⟩) p l ⟨hc.1, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.2 (fun h ↦ hc ((ownOf_any gp 8 lo hi p).1 h)), Bool.false_eq_true,
        ↓reduceIte]
      exact foldl_out Prod.fst _ (fun k p l ↦ p / gp.B ∈ gp.blocks ∧ p % gp.step / 8 = k.2 ∧ l / 8 = k.1)
        (fun k s p l hn ↦ stagedTask_out _ gp msg n k.1 k.2 s p l hn) _ st p l
        fun k hk h ↦ hc ⟨h.1, by have := (mem_stagedTasks_one _ lo hi _ _).1 hk; omega⟩
  | replicas | inPlace | rows m =>
    simp only [gatheredPass, forEachChunk, List.foldl_cons, List.foldl_nil, batchOf]
    by_cases hc : p / gp.B ∈ gp.blocks ∧ lo ≤ p % gp.step / 1 ∧ p % gp.step / 1 < hi
    · simp only [(ownOf_any gp 1 lo hi p).2 hc, ↓reduceIte]
      rw [Nat.div_one] at hc
      refine foldl_disjoint Prod.fst _ (fun r p _ ↦ p / gp.B ∈ gp.blocks ∧ p % gp.step = r) st.1 _
        (fun a b p l ha hb ↦ by omega) (fun r s p l hn ↦ gatheredTask_out _ gp _ r s p l hn) _
        (fun r hr s hs p l hc ↦ gatheredTask_in gp hok _ r
          (by have := List.mem_range'_1.1 hr; simp only [Source.tasks] at hhi; omega) s _ ?_ ?_ p l hc.1 hc.2)
        st (List.nodup_range' ..) (fun _ _ _ _ _ ↦ rfl) (p % gp.step) (List.mem_range'_1.2 ⟨hc.2.1, by omega⟩)
        p l ⟨hc.1, rfl⟩
      · exact messageRows_spec gp hok _ r
          (by have := List.mem_range'_1.1 hr; simp only [Source.tasks] at hhi; omega) s.1 st.1 hs
      · intro h
        first
          | exact fun p l hb hr' ↦ hs p l ⟨hb, hr'⟩
          | simp [messageRows] at h
    · simp only [Bool.eq_false_iff.2 (fun h ↦ hc ((ownOf_any gp 1 lo hi p).1 h)), Bool.false_eq_true,
        ↓reduceIte]
      rw [Nat.div_one] at hc
      exact foldl_out Prod.fst _ (fun r p _ ↦ p / gp.B ∈ gp.blocks ∧ p % gp.step = r)
        (fun r s p l hn ↦ gatheredTask_out _ gp _ r s p l hn) _ st p l
        fun r hr h ↦ hc ⟨h.1, by have := List.mem_range'_1.1 hr; omega⟩

end

end ProverX64V3Clmul.Ntt.Gathered
