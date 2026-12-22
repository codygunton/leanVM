module

public import ProverAsm.Model.KeccakGkr.Witness.Model
public import ProverAsm.Model.KeccakGkr.Witness.Bits

/-!
# `block`'s steps read only the state's words

`linearB`, `chi` and `iota` on buffers of a state's `12800` words read and write only those: two
buffers that agree on them give results that agree on them (`linearB_congr`, `chi_congr`,
`iota_congr`). A machine proof states a buffer in memory by its first `12800` words only, so it
needs these to apply the model's steps to it.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Protocol.Verifier

@[expose] public section

/-- A fold keeps a relation that each step keeps. -/
theorem foldl_rel {α β : Type} (R : α → α → Prop) {f g : α → β → α} {l : List β} {a a' : α}
    (h : ∀ x x' b, b ∈ l → R x x' → R (f x b) (g x' b)) (ha : R a a') :
    R (l.foldl f a) (l.foldl g a') := by
  induction l generalizing a a' with
  | nil => exact ha
  | cons b l ih =>
    exact ih (fun x x' c hc hr ↦ h x x' c (List.mem_cons_of_mem _ hc) hr)
      (h a a' b List.mem_cons_self ha)

/-- A store keeps a relation below `N` when the stored values are related. -/
theorem upd_rel {α : Type} (R : α → α → Prop) {N : Nat} {s s' : Nat → α}
    (hs : ∀ j < N, R (s j) (s' j)) (i : Nat) {v v' : α} (hv : i < N → R v v') :
    ∀ j < N, R (upd s i v j) (upd s' i v' j) := by
  intro j hj
  unfold upd
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact hv hj
  · simp only [h, ↓reduceIte]; exact hs j hj

/-- A store keeps a relation everywhere when the stored values are related. -/
theorem upd_rel_all {α : Type} (R : α → α → Prop) {s s' : Nat → α} (hs : ∀ j, R (s j) (s' j))
    (i : Nat) {v v' : α} (hv : R v v') : ∀ j, R (upd s i v j) (upd s' i v' j) := by
  intro j
  unfold upd
  by_cases h : j = i
  · simp only [h, ↓reduceIte]; exact hv
  · simp only [h, ↓reduceIte]; exact hs j

/-- **`linear` reads and writes the first `1600` positions only**, over any XOR and relation it
keeps. -/
theorem linear_congr {T : Type} (xor : T → T → T) (zero : T) (R : T → T → Prop)
    (hR : ∀ x y x' y', R x x' → R y y' → R (xor x y) (xor x' y')) (hz : R zero zero)
    {a a' out out' : Nat → T} (ha : ∀ j < 1600, R (a j) (a' j))
    (ho : ∀ j < 1600, R (out j) (out' j)) :
    ∀ j < 1600, R (linear xor zero a out j) (linear xor zero a' out' j) := by
  -- θ's column parities
  have hc : ∀ i, R
      ((List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
        upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦ xor acc (a (64 * (x + 5 * y) + z)))
          (a (64 * x + z)))) c) (fun _ ↦ zero) i)
      ((List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
        upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦ xor acc (a' (64 * (x + 5 * y) + z)))
          (a' (64 * x + z)))) c) (fun _ ↦ zero) i) := by
    refine foldl_rel (fun (s s' : Nat → T) ↦ ∀ i, R (s i) (s' i)) (fun s s' x hx hs ↦ ?_) (fun _ ↦ hz)
    refine foldl_rel (fun (s s' : Nat → T) ↦ ∀ i, R (s i) (s' i)) (fun s s' z hz' hs ↦ ?_) hs
    have hx' := List.mem_range.mp hx
    have hz'' := List.mem_range.mp hz'
    refine upd_rel_all R hs _ ?_
    refine foldl_rel R (fun acc acc' y hy h ↦ hR _ _ _ _ h (ha _ ?_)) (ha _ (by omega))
    have := List.mem_range'.mp hy
    omega
  -- θ's effects
  have hd : ∀ i, R
      ((List.range 5).foldl (fun d x ↦ (List.range 64).foldl (fun d z ↦
        upd d (64 * x + z) (xor
          ((List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
            upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦
              xor acc (a (64 * (x + 5 * y) + z))) (a (64 * x + z)))) c) (fun _ ↦ zero)
            (64 * ((x + 4) % 5) + z))
          ((List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
            upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦
              xor acc (a (64 * (x + 5 * y) + z))) (a (64 * x + z)))) c) (fun _ ↦ zero)
            (64 * ((x + 1) % 5) + (z + 63) % 64)))) d) (fun _ ↦ zero) i)
      ((List.range 5).foldl (fun d x ↦ (List.range 64).foldl (fun d z ↦
        upd d (64 * x + z) (xor
          ((List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
            upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦
              xor acc (a' (64 * (x + 5 * y) + z))) (a' (64 * x + z)))) c) (fun _ ↦ zero)
            (64 * ((x + 4) % 5) + z))
          ((List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
            upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦
              xor acc (a' (64 * (x + 5 * y) + z))) (a' (64 * x + z)))) c) (fun _ ↦ zero)
            (64 * ((x + 1) % 5) + (z + 63) % 64)))) d) (fun _ ↦ zero) i) := by
    refine foldl_rel (fun (s s' : Nat → T) ↦ ∀ i, R (s i) (s' i)) (fun s s' x hx hs ↦ ?_) (fun _ ↦ hz)
    refine foldl_rel (fun (s s' : Nat → T) ↦ ∀ i, R (s i) (s' i)) (fun s s' z hz' hs ↦ ?_) hs
    exact upd_rel_all R hs _ (hR _ _ _ _ (hc _) (hc _))
  intro j hj
  unfold linear
  refine foldl_rel (fun (s s' : Nat → T) ↦ ∀ j < 1600, R (s j) (s' j)) (fun s s' lane hl hs ↦ ?_) ho j hj
  refine foldl_rel (fun (s s' : Nat → T) ↦ ∀ j < 1600, R (s j) (s' j)) (fun s s' z hz' hs ↦ ?_) hs
  have hl' := List.mem_range.mp hl
  have hz'' := List.mem_range.mp hz'
  exact upd_rel R hs _ fun _ ↦ hR _ _ _ _ (ha _ (by omega)) (hd _)

/-- **`linearB` reads and writes the first `12800` words only.** -/
theorem linearB_congr {st st' u u' : Buf} (hs : ∀ k < 12800, st k = st' k)
    (hu : ∀ k < 12800, u k = u' k) : ∀ k < 12800, linearB st u k = linearB st' u' k := by
  intro k hk
  unfold linearB
  exact linear_congr xorW (fun _ ↦ 0) (fun x y ↦ ∀ w < 8, x w = y w)
    (fun x y x' y' h1 h2 w hw ↦ by simp only [xorW, h1 w hw, h2 w hw]) (fun _ _ ↦ rfl)
    (fun j hj w hw ↦ hs _ (by omega)) (fun j hj w hw ↦ hu _ (by omega)) (k / 8) (by omega)
    (k % 8) (by omega)

/-- **χ reads and writes the first `12800` words only.** -/
theorem chi_congr {u u' st st' : Buf} (hu : ∀ k < 12800, u k = u' k)
    (hs : ∀ k < 12800, st k = st' k) : ∀ k < 12800, chi u st k = chi u' st' k := by
  intro k hk
  unfold chi
  refine foldl_rel (fun (s s' : Buf) ↦ ∀ j < 12800, s j = s' j) (fun s s' lane hl hs ↦ ?_) hs k hk
  refine foldl_rel (fun (s s' : Buf) ↦ ∀ j < 12800, s j = s' j) (fun s s' j hj hs ↦ ?_) hs
  have hl' := List.mem_range.mp hl
  have hj' := List.mem_range.mp hj
  have hb := keccakAlong_lt 1 (show 64 * lane < 1600 by omega)
  have hc := keccakAlong_lt 2 (show 64 * lane < 1600 by omega)
  have hb64 : keccakAlong (64 * lane) 1 % 64 = 0 := by rw [keccakAlong_def]; omega
  have hc64 : keccakAlong (64 * lane) 2 % 64 = 0 := by rw [keccakAlong_def]; omega
  refine upd_rel Eq hs _ fun _ ↦ ?_
  rw [hu _ (by omega), hu _ (by omega), hu _ (by omega)]

/-- **ι reads and writes each word in place.** -/
theorem iota_congr (round : Nat) {st st' : Buf} {N : Nat} (hs : ∀ k < N, st k = st' k) :
    ∀ k < N, iota round st k = iota round st' k := by
  intro k hk
  unfold iota
  refine foldl_rel (fun (s s' : Buf) ↦ ∀ j < N, s j = s' j) (fun s s' z hz hs j hj ↦ ?_) hs k hk
  simp only [hs j hj]

end

end ProverAsm.Model.KeccakGkr.Witness
