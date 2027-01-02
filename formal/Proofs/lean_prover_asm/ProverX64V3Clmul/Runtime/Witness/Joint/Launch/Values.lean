module

public import ProverAsm.Model.Segments.GPowTable
public import ProverAsm.Model.Segments.Exec
import ProverAsm.Model.Execute.GInj
import ProverAsm.Model.Execute.Dlog
import ProverAsm.Heavy

/-!
# A loop that `segments::run` cuts into two segments: the values

The program has one instruction, a `JUMP` to itself, whose hint pops the instruction's cells from a stream of 22 entries. Each iteration has the next two cells as its frame. With two threads the
iterations `5` to `20` are two segments.

- `St k`: the state after `k` iterations; `serial_step`, `seg_step`: one iteration, on memory and on a segment;
- **`ready`**: from `St 0` the tests before the dispatch lead to the dispatch of `pred`;
- **`segs_run`**: the two segments succeed, with the results `out5`, `out13`; **`segs_merge`**: their merge succeeds.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute hiding Stop
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

@[expose] public section

/-- The frame of iteration `k`. -/
def F (k : Nat) : Nat := 65536 + 2 * k

/-- The heap's start: above each frame. -/
def N0 : Nat := 65600

/-- Entry `k` of the stream: the condition and the target `g^0`, and the next frame. -/
def ent (k : Nat) : List E := [1, ofK (g ^ F (k + 1))]

def ents : Array (List E) := Array.ofFn fun i : Fin 22 ↦ ent i

theorem extend_size (x : K) : ∀ (n : Nat) (t : GPow), (GPow.extendLoop x n t).strides.size = t.strides.size + n
  | 0, _ => by rw [GPow.extendLoop]; rfl
  | n + 1, t => by
    rw [GPow.extendLoop, extend_size x n]
    simp only [Array.size_push]
    omega

theorem grow_size {t : GPow} {k : Nat} : (t.growTo k).strides.size ≤ max t.strides.size (k / 64 + 1) := by
  unfold GPow.growTo GPow.extend
  rw [ProverAsm.Model.Hints.stride_eq]
  split
  · rw [extend_size]; omega
  · omega

/-! ## The exponents in the slots are short -/

/-- Each slot's exponent, also an empty one's, is below `2 ^ 32`. -/
def Short (t : ProverAsm.Model.Hints.Index) : Prop := ∀ e ∈ t.slots, e.2 < 2 ^ 32

theorem short_place {t : ProverAsm.Model.Hints.Index} {x : K} {k : Nat} (h : Short t) (hk : k < 2 ^ 32) : Short (t.place x k) := fun e he ↦ by
  unfold ProverAsm.Model.Hints.Index.place at he
  simp only [Array.set!_eq_setIfInBounds] at he
  rcases Array.mem_or_eq_of_mem_setIfInBounds he with he | rfl
  · exact h e he
  · exact hk

theorem short_zero (n : Nat) (g : Array UInt8) : Short ⟨Array.replicate n (0, 0), g, 0⟩ := fun e he ↦ by
  rw [(Array.mem_replicate.1 he).2]
  exact (by decide : (0 : Nat) < 2 ^ 32)

theorem short_insert {t : ProverAsm.Model.Hints.Index} {x : K} {k : Nat} (h : Short t) (hk : k < 2 ^ 32) : Short (t.insert x k) := by
  unfold ProverAsm.Model.Hints.Index.insert
  refine short_place ?_ hk
  split
  · have key : ∀ (l : List (K × Nat)) (u : ProverAsm.Model.Hints.Index), (∀ e ∈ l, e.2 < 2 ^ 32) → Short u → Short (l.foldl (fun t e ↦ t.place e.1 e.2) u) := by
      intro l
      induction l with
      | nil => exact fun _ _ h ↦ h
      | cons a l ih => exact fun u hl hu ↦ ih _ (fun e he ↦ hl e (List.mem_cons_of_mem _ he)) (short_place hu (hl a List.mem_cons_self))
    dsimp only
    rw [← Array.foldl_toList]
    refine key _ _ (fun e he ↦ h e ?_) (short_zero _ _)
    exact (Array.mem_filter.1 (Array.mem_toList_iff.1 he)).1
  · exact h

/-- Both indices. -/
def ShortG (t : GPow) : Prop := Short t.index ∧ Short t.coarse

theorem short_extend (x : K) : ∀ (n : Nat) (t : GPow), ShortG t → (t.strides.size + n) * 64 ≤ 2 ^ 32 → ShortG (GPow.extendLoop x n t)
  | 0, _, h, _ => by rw [GPow.extendLoop]; exact h
  | n + 1, t, h, hn => by
    rw [GPow.extendLoop]
    refine short_extend x n _ ⟨h.1, short_insert h.2 ?_⟩ (by simp only [Array.size_push]; omega)
    rw [ProverAsm.Model.Hints.stride_eq]
    omega

theorem short_grow {t : GPow} {k : Nat} (h : ShortG t) (hk : k < 2 ^ 31) : ShortG (t.growTo k) := by
  unfold GPow.growTo GPow.extend
  rw [ProverAsm.Model.Hints.stride_eq]
  split
  · exact short_extend _ _ _ h (by omega)
  · exact h

theorem short_note {t : GPow} {k : Nat} (h : ShortG t) (hk : k < 2 ^ 31) : ShortG (t.note k) := by
  have h1 := short_grow h hk
  rw [GPow.note.eq_1]
  split
  · exact ⟨short_insert h1.1 (by omega), h1.2⟩
  · exact h1

theorem short_new {n : Nat} (hn : n < 2 ^ 31) : ShortG (GPow.new n) := by
  have h : Short ProverAsm.Model.Hints.Index.new := short_zero _ _
  unfold GPow.new
  exact short_grow ⟨h, short_insert h (by decide)⟩ hn

/-- **A table** that covers `n`, has announced the exponents `l` and no other, and has few strides. -/
theorem exists_table {n : Nat} (hn : n < ProverAsm.Model.Hints.maxIndex) (h31 : n < 2 ^ 31) (l : List Nat) (hl : ∀ k ∈ l, k ≤ n) :
    ∃ t : GPow, (t.Inv ∧ t.covers n = true ∧ (∀ y j, t.index.Mem y j ↔ j ∈ l ∧ y = g ^ j) ∧ t.strides.size ≤ n / 64 + 1) ∧ ShortG t := by
  have h0 := GPow.Inv.new hn
  have hs0 : (GPow.new n).strides.size ≤ n / 64 + 1 := by
    unfold GPow.new
    refine grow_size.trans ?_
    simp only [List.size_toArray, List.length_cons, List.length_nil]
    omega
  have step : ∀ (l : List Nat) (t : GPow), t.Inv → t.covers n = true → t.strides.size ≤ n / 64 + 1 → (∀ k ∈ l, k ≤ n) → (l.foldl GPow.note t).Inv ∧ (l.foldl GPow.note t).covers n = true ∧
      (∀ y j, (l.foldl GPow.note t).index.Mem y j ↔ t.index.Mem y j ∨ (j ∈ l ∧ y = g ^ j)) ∧ (l.foldl GPow.note t).strides.size ≤ n / 64 + 1 := by
    intro l
    induction l with
    | nil => exact fun t h1 h2 h3 _ ↦ ⟨h1, h2, fun y j ↦ by simp, h3⟩
    | cons k l ih =>
      intro t h1 h2 h3 hl
      have hk := hl k (by simp)
      obtain ⟨a1, a2, -, a4⟩ := h1.note (Nat.lt_of_le_of_lt hk hn)
      have a5 : (t.note k).strides.size ≤ n / 64 + 1 := by
        have : (t.note k).strides.size = (t.growTo k).strides.size := by
          rw [GPow.note.eq_1]
          split <;> rfl
        rw [this]
        refine grow_size.trans ?_
        have := Nat.div_le_div_right (c := 64) hk
        omega
      obtain ⟨b1, b2, b3, b4⟩ := ih _ a1 (a2 _ h2) a5 fun k hk ↦ hl k (by simp [hk])
      refine ⟨b1, b2, fun y j ↦ ?_, b4⟩
      rw [List.foldl_cons, b3, a4, List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩) | ⟨h, rfl⟩)
        · exact .inl h
        · exact .inr ⟨.inl rfl, rfl⟩
        · exact .inr ⟨.inr h, rfl⟩
      · rintro (h | ⟨rfl | h, rfl⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨rfl, rfl⟩)
        · exact .inr ⟨h, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := step l _ h0.1 h0.2.1 hs0 hl
  have hsh : ∀ (l : List Nat) (t : GPow), ShortG t → (∀ k ∈ l, k ≤ n) → ShortG (l.foldl GPow.note t) := by
    intro l
    induction l with
    | nil => exact fun _ h _ ↦ h
    | cons a l ih => exact fun t h hl ↦ ih _ (short_note h (Nat.lt_of_le_of_lt (hl a (by simp)) h31)) fun k hk ↦ hl k (by simp [hk])
  exact ⟨_, ⟨h1, h2, fun y j ↦ (h3 y j).trans ⟨fun h ↦ h.resolve_left (h0.2.2 y j), .inr⟩, h4⟩, hsh l _ (short_new h31) hl⟩

theorem F_le {k : Nat} (h : k ∈ 0 :: (List.range 23).map F) : k ≤ N0 := by
  have : k = 0 ∨ ∃ a < 23, F a = k := by simpa using h
  unfold F at this
  unfold N0
  omega

theorem table0 : ∃ t : GPow, (t.Inv ∧ t.covers N0 = true ∧ (∀ y j, t.index.Mem y j ↔ j ∈ 0 :: (List.range 23).map F ∧ y = g ^ j) ∧ t.strides.size ≤ N0 / 64 + 1) ∧ ShortG t :=
  exists_table (by decide) (by decide) _ fun _ ↦ F_le

/-- The table with its facts. Opaque, so that no check evaluates it. -/
noncomputable opaque T0pkg : { t : GPow // (t.Inv ∧ t.covers N0 = true ∧ (∀ y j, t.index.Mem y j ↔ j ∈ 0 :: (List.range 23).map F ∧ y = g ^ j) ∧ t.strides.size ≤ N0 / 64 + 1) ∧ ShortG t } :=
  ⟨table0.choose, table0.choose_spec⟩

/-- The table: it covers the heap's start, and has announced `0` and each frame. -/
noncomputable def T0 : GPow := T0pkg.1

def theHint : RHint := .witnessStack "s" 0 2

def thePlan : Plan where
  prog := #[.jump 0 0 1]
  mainFrame := 0
  lists pc := if pc = 0 then some ⟨[(theHint, 0)], some 0⟩ else none
  streams := #[⟨some ents, 0⟩]

/-- The cells after `k` iterations. -/
def cellsK (k : Nat) (c : Nat) : Cell :=
  if 65536 ≤ c ∧ c < F k then
    if c % 2 = 0 then ⟨1, 2, .written⟩ else ⟨ofK (g ^ (c + 1)), 1, .written⟩
  else .unwritten

/-- A memory of two pages, with the cells `cs`. -/
noncomputable def M (cs : Nat → Cell) (n : Nat) : Mem GPow := ⟨cs, 2, N0, n, fun _ ↦ [], #[], T0⟩

def runK (k steps bc : Nat) : Run := ⟨0, F k, N0, steps, #[⟨some ents, k⟩], fun i ↦ if i = 0 then bc else 0⟩

/-- The most a cell is read, once an iteration ran. -/
def cntK (k : Nat) : Nat := if k = 0 then 0 else 2

/-- **The state after `k` iterations.** -/
noncomputable def St (k : Nat) : WalkState GPow := (M (cellsK k) (cntK k), runK k k k, #[])

/-- The prediction. -/
def pred : Prediction Arg := ⟨0, 0, ⟨F 2, N0, [2]⟩, 2, 0, [1], []⟩

end

public section

/-! ## The table -/

theorem T0_inv : T0.Inv ∧ T0.covers N0 = true ∧ (∀ y j, T0.index.Mem y j ↔ j ∈ 0 :: (List.range 23).map F ∧ y = g ^ j) ∧ T0.strides.size ≤ N0 / 64 + 1 := T0pkg.2.1

/-- Its slots' exponents are short. -/
theorem T0_short : ShortG T0 := T0pkg.2.2

/-- Each index of the table has few slots. -/
theorem T0_slots : T0.index.slots.size ≤ 2 ^ 19 ∧ T0.coarse.slots.size ≤ 2 ^ 19 := by
  obtain ⟨hi, -, hm, hs⟩ := T0_inv
  have h1 := hi.index_wf.len_le (f := fun k ↦ g ^ k) (N := N0 + 1) fun y k h ↦ by
    obtain ⟨a, b⟩ := (hm y k).1 h
    exact ⟨b, Nat.lt_succ_of_le (F_le a)⟩
  have h2 := hi.coarse_wf.len_le (f := fun k ↦ g ^ k) hi.coarse
  have h3 := hi.index_tight
  have h4 := hi.coarse_tight
  unfold ProverAsm.Model.Hints.Index.Tight at h3 h4
  unfold N0 at h1 hs
  omega

theorem T0_lookup {k : Nat} (hk : k < 23) : T0.lookup (g ^ F k) = some (F k) :=
  (ProverAsm.Model.Hints.Index.find_eq_some_iff T0_inv.1.index_wf).2 ((T0_inv.2.2.1 _ _).2 ⟨List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩), rfl⟩)

theorem T0_lookup0 : T0.lookup 1 = some 0 :=
  (ProverAsm.Model.Hints.Index.find_eq_some_iff T0_inv.1.index_wf).2 ((T0_inv.2.2.1 _ _).2 ⟨List.mem_cons_self, (pow_zero g).symm⟩)

theorem T0_strides : 1025 < T0.strides.size := by
  have := (GPow.covers_iff _ _).1 T0_inv.2.1
  exact this

theorem T0_covers {k : Nat} (hk : k ≤ N0) : T0.covers k = true := by
  have := T0_strides
  rw [GPow.covers_iff]
  unfold N0 at hk
  omega

theorem T0_grow {k : Nat} (hk : k ≤ N0) : GPowTable.growTo T0 k = T0 := by
  have := T0_strides
  show GPow.growTo T0 k = T0
  unfold GPow.growTo
  rw [ProverAsm.Model.Hints.stride_eq, ite_eq_right]
  unfold N0 at hk
  omega

theorem T0_log {k b : Nat} {x : K} (h : T0.lookup x = some k) (hb : k < b) : GPowTable.logBelow T0 x b = (some k, T0) := by
  show GPow.logBelow T0 x b = _
  rw [GPow.logBelow_of_lookup_some h, Option.filter_some, ite_eq_left (by simpa using hb)]

/-! ## The operations on such a memory -/

theorem M_ensure {cs : Nat → Cell} {n c : Nat} (hc : c < N0) : (M cs n).ensure c = M cs n := by
  unfold Mem.ensure
  exact ite_eq_right (Nat.not_le.2 hc)

/-- The cells with `x` at `c`. -/
@[expose] def upd (cs : Nat → Cell) (c : Nat) (x : Cell) : Nat → Cell := fun i ↦ if i = c then x else cs i

theorem M_put {cs : Nat → Cell} {n c : Nat} {v : E} (hc : c < N0) (hs : (cs c).state = .unwritten) :
    (M cs n).put c v = .ok (M (upd cs c ⟨v, (cs c).count, .written⟩) n) := by
  unfold Mem.put Mem.store
  rw [M_ensure hc]
  have h1 : ((M cs n).cells c).state = .unwritten := hs
  simp only [h1, reduceCtorEq, false_and, ↓reduceIte]
  rfl

theorem M_read {cs : Nat → Cell} {n c : Nat} (hc : c < N0) (hs : (cs c).state = .written) :
    (M cs n).read c = ((cs c).word, (cs c).count, M (upd cs c ⟨(cs c).word, (cs c).count + 1, .written⟩) (max n ((cs c).count + 1))) := by
  unfold Mem.read
  rw [M_ensure hc]
  have h1 : ((M cs n).cells c).state = .written := hs
  simp only [h1, ↓reduceIte]
  rfl

theorem M_grow {cs : Nat → Cell} {n k : Nat} (hk : k ≤ N0) : (M cs n).gGrow k = M cs n := by
  unfold Mem.gGrow
  rw [show (M cs n).g = T0 from rfl, T0_grow hk]
  rfl

/-- A logarithm that the table gives without a change of it. For any table, so that no check evaluates the search. -/
theorem gLogOr_of {T : Type} [GPowTable T] {m : Mem T} {k b : Nat} {x : K} {f : Fault} (h : GPowTable.logBelow m.g x b = (some k, m.g)) : m.gLogOr x b f = .ok (k, m) := by
  unfold Mem.gLogOr Mem.gLogBelow
  rw [h]
  rfl

theorem M_log {cs : Nat → Cell} {n k b : Nat} {x : K} {f : Fault} (h : T0.lookup x = some k) (hb : k < b) : (M cs n).gLogOr x b f = .ok (k, M cs n) :=
  gLogOr_of (m := M cs n) (T0_log h hb)

/-- **The cells after the iteration's two stores and three reads.** -/
theorem cells_next (k : Nat) :
    (let c1 := upd (cellsK k) (F k) ⟨1, 0, .written⟩
     let c2 := upd c1 (F k + 1) ⟨ofK (g ^ F (k + 1)), 0, .written⟩
     let c3 := upd c2 (F k) ⟨1, 1, .written⟩
     let c4 := upd c3 (F k) ⟨1, 2, .written⟩
     upd c4 (F k + 1) ⟨ofK (g ^ F (k + 1)), 1, .written⟩) = cellsK (k + 1) := by
  funext c
  simp only [upd, cellsK]
  by_cases h1 : c = F k + 1
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left (by unfold F; omega), ite_eq_right (by unfold F; omega)]
    rfl
  by_cases h2 : c = F k
  · subst h2
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left (by unfold F; omega), ite_eq_left (by unfold F; omega)]
  · simp only [h1, h2, ↓reduceIte]
    congr 1
    unfold F at *
    exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

theorem cellsK_at {k : Nat} {c : Nat} (h : F k ≤ c) : cellsK k c = .unwritten := ite_eq_right (by omega)

theorem ents_at {k : Nat} (hk : k < 22) : ents[k]? = some (ent k) := by
  unfold ents
  rw [Array.getElem?_ofFn, dite_eq_left hk]

theorem inK_ofK (x : K) : inK (ofK x) = .ok x := by
  unfold inK
  exact ite_eq_left ⟨rfl, rfl⟩

theorem one_ofK : (1 : E) = ofK 1 := rfl

theorem F_lt {k : Nat} (hk : k < 23) : F k + 2 ≤ N0 := by unfold F N0; omega

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- The numbers that each iteration needs. -/
theorem frame_ok {k : Nat} (hk : k < 22) : runAt (F k) 0 2 = .ok (F k) ∧ cellAt (F k) 0 = .ok (F k) ∧ cellAt (F k) 1 = .ok (F k + 1) ∧ F k + 1 < N0 ∧ F k < N0 ∧ F (k + 1) < maxCells := by
  have hmc : maxCells = 268435456 := rfl
  have hF : F k = 65536 + 2 * k := rfl
  have hF' : F (k + 1) = 65536 + 2 * (k + 1) := rfl
  have hN : N0 = 65600 := rfl
  exact ⟨ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), by omega, by omega, by omega⟩

theorem pop_ok {k : Nat} (hk : k < 22) : popStream #[⟨some ents, k⟩] 0 2 = .ok (ent k, #[⟨some ents, k + 1⟩]) := by
  have h : popStream #[⟨some ents, k⟩] 0 2 = Stream.pop ⟨some ents, k⟩ 2 >>= fun x ↦ pure (x.1, #[(⟨some ents, k⟩ : Stream)].set! 0 x.2) := rfl
  rw [h]
  unfold Stream.pop
  simp only [ents_at hk]
  rfl

/-- The cells after the two stores. -/
@[expose] def cellsP (k : Nat) : Nat → Cell := upd (upd (cellsK k) (F k) ⟨1, 0, .written⟩) (F k + 1) ⟨ofK (g ^ F (k + 1)), 0, .written⟩

theorem cellsP_0 (k : Nat) : cellsP k (F k) = ⟨1, 0, .written⟩ := by
  rw [cellsP, upd, ite_eq_right (Nat.succ_ne_self _).symm, upd, ite_eq_left rfl]

theorem cellsP_1 (k : Nat) : cellsP k (F k + 1) = ⟨ofK (g ^ F (k + 1)), 0, .written⟩ := by
  rw [cellsP, upd, ite_eq_left rfl]

/-- The three reads, from the cells after the stores. -/
theorem cells_read (k : Nat) :
    upd (upd (upd (cellsP k) (F k) ⟨1, 1, .written⟩) (F k) ⟨1, 2, .written⟩) (F k + 1) ⟨ofK (g ^ F (k + 1)), 1, .written⟩ = cellsK (k + 1) := cells_next k

theorem puts_ok {k n : Nat} (hk : k < 22) : putRun (M (cellsK k) n) (F k) (ent k) = .ok (M (cellsP k) n) := by
  obtain ⟨-, -, -, h1, h0, -⟩ := frame_ok hk
  have e0 : cellsK k (F k) = .unwritten := cellsK_at (Nat.le_refl _)
  have e1 : upd (cellsK k) (F k) ⟨1, 0, .written⟩ (F k + 1) = .unwritten := by
    rw [upd, ite_eq_right (Nat.succ_ne_self _), cellsK_at (Nat.le_succ _)]
  have h : putRun (M (cellsK k) n) (F k) (ent k) = (M (cellsK k) n).put (F k) 1 >>= fun m ↦ m.put (F k + 1) (ofK (g ^ F (k + 1))) >>= pure := rfl
  rw [h, M_put h0 (by rw [e0]; rfl), e0, ok_bind]
  show (M (upd (cellsK k) (F k) ⟨1, 0, .written⟩) n).put (F k + 1) (ofK (g ^ F (k + 1))) >>= pure = _
  rw [M_put h1 (by rw [e1]; rfl), e1]
  rfl

/-- **One iteration of the serial run.** -/
theorem serial_step {k : Nat} (hk : k < 22) : interpStep thePlan (St k) = .ok (St (k + 1)) := by
  obtain ⟨r0, c0, c1, h1, h0, hm⟩ := frame_ok hk
  have hint : runHint (M (cellsK k) (cntK k)) (runK k k k) theHint 0 = .ok (M (cellsP k) (cntK k), { runK k k k with streams := #[⟨some ents, k + 1⟩] }) := by
    have h : runHint (M (cellsK k) (cntK k)) (runK k k k) theHint 0 = runAt (F k) 0 2 >>= fun b ↦ popStream #[⟨some ents, k⟩] 0 2 >>= fun x ↦
      putRun (M (cellsK k) (cntK k)) b x.1 >>= fun m ↦ pure (m, { runK k k k with streams := x.2 }) := rfl
    rw [h, r0, ok_bind, pop_ok hk, ok_bind, puts_ok hk, ok_bind]
    rfl
  let r1 : Run := ⟨0, F k, N0, k, #[⟨some ents, k + 1⟩], fun i ↦ if i = 0 then k + 1 else 0⟩
  have hbc : (fun i ↦ if i = 0 then (runK k k k).bytecodeCount i + 1 else (runK k k k).bytecodeCount i) = r1.bytecodeCount := by
    funext i
    by_cases hi : i = 0 <;> simp [runK, r1, hi]
  have jump : runOp thePlan #[] (M (cellsP k) (cntK k)) r1 (.jump 0 0 1) = .ok (M (cellsK (k + 1)) 2, { r1 with fp := F (k + 1) }, #[]) := by
    unfold runOp
    simp only [show r1.fp = F k from rfl, c0, c1, ok_bind]
    rw [M_read h0 (by rw [cellsP_0])]
    simp only [cellsP_0]
    rw [M_read h0 (by rw [upd, ite_eq_left rfl])]
    have e0 : upd (cellsP k) (F k) ⟨1, 0 + 1, .written⟩ (F k) = ⟨1, 1, .written⟩ := ite_eq_left rfl
    simp only [e0]
    have e1 : upd (upd (cellsP k) (F k) ⟨1, 0 + 1, .written⟩) (F k) ⟨1, 1 + 1, .written⟩ (F k + 1) = ⟨ofK (g ^ F (k + 1)), 0, .written⟩ := by
      rw [upd, ite_eq_right (Nat.succ_ne_self _), upd, ite_eq_right (Nat.succ_ne_self _), cellsP_1]
    rw [M_read h1 (by rw [e1])]
    simp only [e1]
    rw [one_ofK, inK_ofK, inK_ofK]
    simp only [ok_bind]
    rw [ite_eq_left (by decide)]
    rw [M_log T0_lookup0 (by decide), ok_bind]
    simp only
    rw [M_log (T0_lookup (by omega)) hm, ok_bind]
    have e2 : max (max (max (cntK k) (0 + 1)) (1 + 1)) (0 + 1) = 2 := by unfold cntK; split <;> rfl
    rw [e2, ← cells_read k]
    rfl
  have hst : stepAt thePlan #[] (M (cellsK k) (cntK k)) (runK k k k) = .ok (M (cellsK (k + 1)) 2, { r1 with fp := F (k + 1) }, #[]) := by
    have h : stepAt thePlan #[] (M (cellsK k) (cntK k)) (runK k k k) = (runHint (M (cellsK k) (cntK k)) (runK k k k) theHint 0 >>= pure) >>= fun x ↦
      runOp thePlan #[] (x.1.gGrow (max (x.2.pc + 2) x.2.fp)) { x.2 with bytecodeCount := fun i ↦ if i = x.2.pc then x.2.bytecodeCount i + 1 else x.2.bytecodeCount i } thePlan.prog[x.2.pc]! := rfl
    rw [h, hint, ok_bind, pure_ok, ok_bind]
    simp only
    rw [M_grow (by show max 2 (F k) ≤ N0; unfold N0; unfold N0 at h0; omega)]
    show runOp thePlan #[] (M (cellsP k) (cntK k)) ⟨0, F k, N0, k, #[⟨some ents, k + 1⟩], fun i ↦ if i = 0 then (runK k k k).bytecodeCount i + 1 else (runK k k k).bytecodeCount i⟩ (.jump 0 0 1) = _
    rw [hbc]
    exact jump
  show walkStep thePlan #[] (M (cellsK k) (cntK k)) (runK k k k) = _
  unfold walkStep
  rw [ite_eq_right (by show ¬ maxSteps ≤ k; have : 1000 ≤ maxSteps := by decide
                       omega), hst]
  rfl

end

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
