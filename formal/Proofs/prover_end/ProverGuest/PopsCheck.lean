module

public import ProverGuest.PopsSize
public import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.CoreIds
import LeanVM.Guest.Frames
import LeanVM.Guest.CoreRef
import all LeanVM.Guest.Data.Functions
import ProverAsm.Heavy

/-!
# Each function of the guest pops itself at most 15 times its frame

**`fn_pops`**. The kernel reads the pinned core program once, beside the list of the frame sizes. `blockR` is `fnPops` on top of a count, written with the recursor of `Stmt` and with the count evaluated at each step: this form takes the kernel about a quarter of the
time of `fnPops` itself. The program is read in four parts (`part_0` to `part_3`), each a theorem of its own.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

/-- An atom's pops on top of `n`. -/
noncomputable def atomR (a : Atom) (n : Nat) : Nat :=
  Atom.rec (motive := fun _ ↦ Nat) (fun _ _ ↦ n) (fun _ _ _ ↦ n) (fun _ _ _ ↦ n) (fun _ _ ↦ n) (fun _ _ _ ↦ n) (fun _ _ ↦ n) (fun _ _ _ ↦ n) (fun _ _ _ _ _ ↦ n) (fun _ _ ↦ n) (fun _ _ _ ↦ n) (fun _ _ ↦ n)
    (fun h ↦ match h with
      | .witness s d => Nat.add n (Nat.succ (Nat.add (destLen d) s.utf8ByteSize))
      | _ => n) (fun _ _ ↦ n) a

/-- `f n`, with `n` evaluated first. -/
noncomputable def evalFirst (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ ↦ Nat) (f 0) (fun m _ ↦ f (Nat.succ m)) n

/-- The greater of two counts. -/
def maxR (a b : Nat) : Nat := bif Nat.ble a b then b else a

/-- A statement's pops on top of `n`. -/
noncomputable def stmtR (s : Stmt) (n : Nat) : Nat :=
  Stmt.rec (motive_1 := fun _ ↦ Nat → Nat) (motive_2 := fun _ ↦ Nat → Nat) (motive_3 := fun _ ↦ Nat → Nat) atomR (fun _ _ _ z k n ↦ maxR (z n) (k n)) (fun _ _ r n ↦ r n) (fun _ _ _ n ↦ n) (fun _ _ _ n ↦ n) (fun _ _ _ _ n ↦ n) (fun _ n ↦ n)
    (fun n ↦ n) (fun _ _ s ss n ↦ evalFirst ss (s n)) (fun n ↦ n) (fun _ _ a as n ↦ maxR (a n) (as n)) s n

/-- **The pops of a block on top of `n`.** -/
noncomputable def blockR (ss : List Stmt) (n : Nat) : Nat :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Nat → Nat) (motive_2 := fun _ ↦ Nat → Nat) (motive_3 := fun _ ↦ Nat → Nat) atomR (fun _ _ _ z k n ↦ maxR (z n) (k n)) (fun _ _ r n ↦ r n) (fun _ _ _ n ↦ n) (fun _ _ _ n ↦ n) (fun _ _ _ _ n ↦ n) (fun _ n ↦ n)
    (fun n ↦ n) (fun _ _ s ss n ↦ evalFirst ss (s n)) (fun n ↦ n) (fun _ _ a as n ↦ maxR (a n) (as n)) ss n

/-- The greatest of the arms on top of `n`. -/
noncomputable def armsR (as : List (List Stmt)) (n : Nat) : Nat :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Nat → Nat) (motive_2 := fun _ ↦ Nat → Nat) (motive_3 := fun _ ↦ Nat → Nat) atomR (fun _ _ _ z k n ↦ maxR (z n) (k n)) (fun _ _ r n ↦ r n) (fun _ _ _ n ↦ n) (fun _ _ _ n ↦ n) (fun _ _ _ _ n ↦ n) (fun _ n ↦ n)
    (fun n ↦ n) (fun _ _ s ss n ↦ evalFirst ss (s n)) (fun n ↦ n) (fun _ _ a as n ↦ maxR (a n) (as n)) as n

theorem evalFirst_eq (f : Nat → Nat) (n : Nat) : evalFirst f n = f n := by cases n <;> rfl

theorem maxR_eq (a b : Nat) : maxR a b = max a b := by
  by_cases h : a ≤ b
  · rw [maxR, Nat.ble_eq_true_of_le h, Nat.max_eq_right h, Bool.cond_true]
  · rw [maxR, Bool.eq_false_iff.2 fun e ↦ h (Nat.le_of_ble_eq_true e), Nat.max_eq_left (by omega), Bool.cond_false]

theorem atomR_eq (a : Atom) (n : Nat) : atomR a n = n + atomPops a := by
  cases a with
  | hint h =>
    cases h with
    | witness s d => show n + (destLen d + s.utf8ByteSize + 1) = n + (1 + destLen d + s.utf8ByteSize); omega
    | _ => rfl
  | _ => rfl

mutual
theorem stmtR_eq : ∀ (s : Stmt) (n : Nat), stmtR s n = n + stmtPops s
  | .atom a, n => by rw [stmtPops]; exact atomR_eq a n
  | .ite _ z k, n => by
    show maxR (blockR z n) (blockR k n) = _
    rw [maxR_eq, blockR_eq z, blockR_eq k, stmtPops]; omega
  | .match_ _ arms, n => by rw [stmtPops]; exact armsR_eq arms n
  | .call .., n => by rw [stmtPops] <;> first | rfl | simp
  | .callIf .., n => by rw [stmtPops] <;> first | rfl | simp
  | .dispatch .., n => by rw [stmtPops] <;> first | rfl | simp
  | .ret _, n => by rw [stmtPops] <;> first | rfl | simp

theorem blockR_eq : ∀ (ss : List Stmt) (n : Nat), blockR ss n = n + fnPops ss
  | [], n => by rw [fnPops]; rfl
  | s :: ss, n => by
    show evalFirst (blockR ss) (stmtR s n) = _
    rw [evalFirst_eq, blockR_eq ss, stmtR_eq s, fnPops]; omega

theorem armsR_eq : ∀ (as : List (List Stmt)) (n : Nat), armsR as n = n + armsPops as
  | [], n => by rw [armsPops]; rfl
  | a :: as, n => by
    show maxR (blockR a n) (armsR as n) = _
    rw [maxR_eq, blockR_eq a, armsR_eq as, armsPops]; omega
end

/-- Each function pops itself at most 15 times the size beside it. -/
noncomputable def fits (P : List Fn) (F : List Nat) : Bool :=
  List.rec (motive := fun _ ↦ List Nat → Bool) (fun _ ↦ true)
    (fun fn _ r F ↦ List.rec (motive := fun _ ↦ Bool) false (fun s F' _ ↦ bif Nat.ble (blockR fn.body 0) (Nat.mul 15 s) then r F' else false) F) P F

theorem fits_get : ∀ {P : List Fn} {F : List Nat}, fits P F = true → ∀ {i : Nat} {fn : Fn}, P[i]? = some fn → ∃ s, F[i]? = some s ∧ fnPops fn.body ≤ 15 * s
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => absurd (show false = true from h) (by decide)
  | p :: P, s :: F, h, i, fn, hi => by
    have h : (bif Nat.ble (blockR p.body 0) (Nat.mul 15 s) then fits P F else false) = true := h
    cases hb : Nat.ble (blockR p.body 0) (Nat.mul 15 s) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      cases i with
      | zero =>
        obtain rfl : p = fn := by simpa using hi
        have := Nat.le_of_ble_eq_true hb
        rw [blockR_eq, Nat.zero_add] at this
        exact ⟨s, rfl, this⟩
      | succ i => exact fits_get (P := P) (F := F) h (by simpa using hi)

/-- The frame sizes of the functions, in the order of the program. -/
def sizes : List Nat := B2C.mainFrame :: Data.frameSizes.drop 2

/-- A quarter of the functions, rounded up. -/
def quarter : Nat := core_count% / 4 + 1

/-- The quarter `j` of the program beside its sizes. -/
noncomputable def part (j : Nat) : Bool := fits ((coreProgram.drop (j * quarter)).take quarter) (sizes.drop (j * quarter))

theorem part_0 : part 0 = true := by decide +kernel

theorem part_1 : part 1 = true := by decide +kernel

theorem part_2 : part 2 = true := by decide +kernel

theorem part_3 : part 3 = true := by decide +kernel

theorem fn_pops_at {i : Nat} {fn : Fn} (h : coreProgram[i]? = some fn) : ∃ s, sizes[i]? = some s ∧ fnPops fn.body ≤ 15 * s := by
  have go : ∀ j, part j = true → j * quarter ≤ i → i < j * quarter + quarter → ∃ s, sizes[i]? = some s ∧ fnPops fn.body ≤ 15 * s := fun j hp h1 h2 ↦ by
    have := fits_get hp (i := i - j * quarter) (fn := fn) (by rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1, h])
    rwa [List.getElem?_drop, Nat.add_sub_cancel' h1] at this
  have hi : i < coreProgram.length := (List.getElem?_eq_some_iff.1 h).1
  rw [coreProgram_length] at hi
  have hq : quarter = core_count% / 4 + 1 := rfl
  rcases (by omega : i < quarter ∨ quarter ≤ i ∧ i < 2 * quarter ∨ 2 * quarter ≤ i ∧ i < 3 * quarter ∨ 3 * quarter ≤ i ∧ i < 4 * quarter) with h | h | h | h
  · exact go 0 part_0 (by omega) (by omega)
  · exact go 1 part_1 (by omega) (by omega)
  · exact go 2 part_2 (by omega) (by omega)
  · exact go 3 part_3 (by omega) (by omega)

/-- **Each function pops itself at most 15 times its frame.** -/
public theorem fn_pops (f : FnId) (fn : Fn) (h : coreProgram.find? f = some fn) : fnPops fn.body ≤ 15 * B2C.fs f := by
  have he : fn.id = f := by simpa using List.find?_some h
  obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some h)
  have hid : i + 1 = f := by rw [← he, ← hg, coreProgram_getElem_id hi]
  subst hid
  obtain ⟨s, hs, hle⟩ := fn_pops_at (List.getElem?_eq_some_iff.2 ⟨hi, hg⟩)
  have hl := B2C.coreProgram_length_succ
  rw [B2C.fs, B2C.idxOf_of_lt (Nat.succ_pos i) (by omega)]
  refine Nat.le_trans hle (Nat.mul_le_mul_left 15 ?_)
  show s ≤ B2C.fsN (i + 1)
  cases i with
  | zero => exact Nat.le_of_eq (Option.some.inj hs).symm
  | succ i =>
    rw [sizes, List.getElem?_cons_succ, List.getElem?_drop, Nat.add_comm 2 i] at hs
    show s ≤ max 2 (Data.frameSizes.getD (i + 2) 0)
    rw [List.getD_eq_getElem?_getD, hs]
    exact Nat.le_max_right _ _

end ProverGuest

#guard_axioms ProverGuest.fn_pops
