module

public import ProverAsm.Model.Segments.MemInv
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Pool.Fixups.Common

/-!
# `Segment::spread`: the model as the machine runs it

The machine runs `spread`'s loop until its stack is empty (`SegMem.SpreadsTo`); the model bounds its
passes. `spread_spreadsTo`: with every link a `u32` (`links_lt`, from memory), the bound is never
reached: a pass pops a cell and pushes only linked cells, each of which it writes. Unlike
`SegMem.Clean.spread_spreadsTo` it asks nothing of the machine's `used`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open LeanVM LeanVM.Parameters
open NativeRustcX64
open ProverAsm.Model.Execute (linkedCount linkedCount_le linkedCount_lt linkedCount_le_self)
open ProverAsm.Model.Segments ProverAsm.Model.Segments.SegMem
open ProverX64V3Clmul.Execute.SegRun (LinksAt)

public section

variable {T : Type}

/-- **A pass** over cells `ps` below `u` does not raise the stack's length plus the linked cells
below `u`. -/
theorem spreadTo_count_lt (v : E) {u : Nat} : ∀ {ps todo : List Nat} {s : SegMem T},
    (∀ p ∈ ps, p < u) →
    (∀ c, ((spreadTo v ps (todo, s)).2.view c).state = .linked → (s.view c).state = .linked) ∧
      (spreadTo v ps (todo, s)).1.length + linkedCount (spreadTo v ps (todo, s)).2.view u ≤
        todo.length + linkedCount s.view u
  | [], _, _, _ => ⟨fun _ h ↦ h, le_rfl⟩
  | p :: ps, todo, s, hps => by
    rw [spreadTo_cons]
    obtain ⟨x, hx, hxs, hxl⟩ := store_view s p v
    have hcell : ∀ i, ((s.store p v).2.view i).state = .linked → (s.view i).state = .linked := by
      intro i hi
      rw [hx] at hi
      unfold setAt at hi
      split at hi
      · subst_vars
        rcases hxs with rfl | hw
        · exact hi
        · rw [hw] at hi; cases hi
      · exact hi
    obtain ⟨hsub, hcount⟩ := spreadTo_count_lt v (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))
      (ps := ps) (todo := if (s.store p v).1 then p :: todo else todo) (s := (s.store p v).2)
    refine ⟨fun c hc ↦ hcell c (hsub c hc), ?_⟩
    cases hb : (s.store p v).1
    · rw [hb] at hcount
      simp only [Bool.false_eq_true, ↓reduceIte] at hcount ⊢
      have := linkedCount_le (u := u) hcell
      omega
    · rw [hb] at hcount
      simp only [↓reduceIte, List.length_cons] at hcount ⊢
      obtain ⟨hpl, hxw⟩ := hxl hb
      have := linkedCount_lt (u := u) hcell hpl
        (by rw [hx]; simp only [setAt, ↓reduceIte, hxw]; exact fun h ↦ by cases h)
        (hps p List.mem_cons_self)
      omega

/-- With every link below `u`, the loop with at least the stack's length plus the linked cells
below `u` passes is the loop without a bound. -/
theorem spreadLoop_spreadsTo_lt (v : E) {u : Nat} : ∀ (n : Nat) {todo : List Nat} {s : SegMem T},
    (∀ c, ∀ p ∈ s.seg.links c, p < u) → todo.length + linkedCount s.view u ≤ n →
    SpreadsTo v todo s (spreadLoop v n todo s)
  | n, [], s, _, _ => by rw [spreadLoop_nil]; exact .done s
  | 0, _ :: _, _, _, hn => by simp only [List.length_cons] at hn; omega
  | n + 1, c :: todo, s, hl, hn => by
    rw [spreadLoop_cons]
    obtain ⟨-, hcount⟩ := spreadTo_count_lt v (u := u) (s := s.clearLinks c) (ps := s.seg.links c)
      (todo := todo) (hl c)
    have hlinks := (spreadTo_frame v (s.seg.links c) todo (s.clearLinks c)).2.2
    simp only [List.length_cons] at hn
    refine .step (spreadLoop_spreadsTo_lt v (u := u) n (fun c' p hp ↦ ?_) (by
      change _ + linkedCount _ u ≤ todo.length + linkedCount s.view u at hcount
      omega))
    rw [hlinks] at hp
    change p ∈ setAt s.seg.links c [] c' at hp
    unfold setAt at hp
    split at hp
    · cases hp
    · exact hl c' p hp

/-- **`spread` is its loop without a bound**, every link a `u32`. -/
theorem spread_spreadsTo {s : SegMem T} (hl : ∀ c, ∀ p ∈ s.seg.links c, p < 2 ^ 32) (c : Nat)
    (v : E) : SpreadsTo v [c] s (s.spread c v) :=
  spreadLoop_spreadsTo_lt v (u := 2 ^ 32) _ hl (by
    simp only [List.length_singleton]
    have := linkedCount_le_self s.view (2 ^ 32)
    omega)

/-- **A link in memory is a `u32`.** -/
theorem links_lt {d : DataMem} {a ctrl : BitVec 64} {t : RawTable (List Nat)} {links : Nat → List Nat}
    (hl : LinksAt d a ctrl t links)
    (hfull : ∀ i ≤ t.mask + 15, (t.ctrl i).toNat < 0x80 → (t.ctrl (i &&& t.mask)).toNat < 0x80) :
    ∀ c, ∀ p ∈ links c, p < 2 ^ 32 := by
  intro c p hp
  obtain ⟨mp, hr, hget⟩ := hl.rep
  rw [← hget c] at hp
  rcases hmp : mp c with _ | v
  · rw [hmp] at hp; cases hp
  rw [hmp, Option.getD_some] at hp
  obtain ⟨i, hi, -, hv⟩ := RawTable.find_of_mem hr hmp
  obtain ⟨q, hq, j, hj, hh, rfl⟩ := RawTable.probe_some t c _ _ _ _ Nat.and_le_right hi
  simp only [RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨-, vh, -, hw⟩ := hl.full _ Nat.and_le_right
    (hfull (q + j) (by omega) (by rw [hh.1]; exact RawTable.h2_lt c))
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hv ▸ hp)
  have h2 := (hw k hk).2
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt (hw k hk)
  simpa using this

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
