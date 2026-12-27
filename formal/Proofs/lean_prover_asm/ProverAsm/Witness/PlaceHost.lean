module

public import ProverAsm.Witness.SeqHost
public import ProverAsm.Witness.ImageWindows
import ProverAsm.Heavy

/-!
# The host of all pinned functions and of the data labels

The program is the functions one after the other from the address `0`, then a pad up to 16 MiB, then one window of
`0x4000` bytes for each entry of the list of data labels. So a data label is at `idxAddr`, the address that
`ImageWindows` uses.

- `place_placed`: each function is placed.
- `place_data`: each data label is at `idxAddr`.
- `place_label`: a label of a function is at the number of bytes before it. An entry of the list can be one label and
  its bytes. So the GOT slots and the thread-local offsets can come first and have small addresses.
-/

namespace ProverAsm.Witness.PlaceHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Witness.SeqHost ProverAsm.Witness.ImageWindows

@[expose] public section

/-! ## The data windows -/

/-- The address of the first data window, 16 MiB. -/
abbrev dataAt : Nat := 0x1000000

/-- One window for each entry of the list. A label that comes again gets no second label, only the bytes of its window.
So a label has the address of its first entry, as in `idxAddr`. -/
def windows : List Label → List Label → Program
  | _, [] => []
  | seen, l :: L => (if l ∈ seen then [.nops 0x4000] else [.label l, .nops 0x4000]) ++ windows (l :: seen) L

theorem windows_cons (seen : List Label) (l : Label) (L : List Label) : windows seen (l :: L) =
    (if l ∈ seen then [.nops 0x4000] else [.label l, .nops 0x4000]) ++ windows (l :: seen) L := rfl

/-- For each size `n`, so that no step unfolds a big number. -/
theorem window_bytes (seen : List Label) (l : Label) (n : Nat) :
    bytes (if l ∈ seen then [.nops n] else [.label l, .nops n]) = n := by
  split
  · rfl
  · exact Nat.zero_add n

theorem bytes_windows : ∀ seen L : List Label, bytes (windows seen L) = 0x4000 * L.length
  | _, [] => rfl
  | seen, l :: L => by
    rw [windows_cons, bytes_append, window_bytes, bytes_windows (l :: seen) L, List.length_cons]
    omega

/-- The labels of the windows are in the list and not seen before. -/
theorem windows_mem : ∀ {seen L : List Label} {l : Label}, l ∈ progLabels (windows seen L) → l ∈ L ∧ l ∉ seen
  | _, [], _, h => absurd h List.not_mem_nil
  | seen, a :: L, l, h => by
    rw [windows_cons, progLabels_append] at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · exact absurd h List.not_mem_nil
      · rename_i ha
        have he : l = a := List.mem_singleton.mp h
        exact ⟨he ▸ List.mem_cons_self, he ▸ ha⟩
    · obtain ⟨h1, h2⟩ := windows_mem h
      exact ⟨List.mem_cons_of_mem _ h1, fun h' => h2 (List.mem_cons_of_mem _ h')⟩

theorem windows_nodup : ∀ seen L : List Label, (progLabels (windows seen L)).Nodup
  | _, [] => List.nodup_nil
  | seen, a :: L => by
    rw [windows_cons, progLabels_append]
    refine List.pairwise_append.mpr ⟨?_, windows_nodup _ L, fun l hl l' hl' he => ?_⟩
    · split
      · exact List.nodup_nil
      · exact List.pairwise_singleton _ _
    · refine (windows_mem hl').2 (he ▸ ?_)
      split at hl
      · exact absurd hl List.not_mem_nil
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hl))

/-- **Each label of the list is there**, with the windows of the entries before it in front. -/
theorem windows_split : ∀ {seen L : List Label} {l : Label}, l ∈ L → l ∉ seen →
    ∃ Q R, windows seen L = Q ++ .label l :: R ∧ bytes Q = 0x4000 * L.idxOf l
  | _, [], _, h, _ => absurd h List.not_mem_nil
  | seen, a :: L, l, h, hs => by
    by_cases he : a = l
    · subst he
      exact ⟨[], .nops 0x4000 :: windows (a :: seen) L,
        (windows_cons seen a L).trans (congrArg (· ++ windows (a :: seen) L) (ite_eq_right hs)),
        (congrArg (0x4000 * ·) List.idxOf_cons_self).symm⟩
    · have hl : l ∈ L := (List.mem_cons.mp h).resolve_left fun e => he e.symm
      have hn : l ∉ a :: seen := fun h' => (List.mem_cons.mp h').elim (fun e => he e.symm) hs
      obtain ⟨Q, R, h1, h2⟩ := windows_split hl hn
      refine ⟨(if a ∈ seen then [.nops 0x4000] else [.label a, .nops 0x4000]) ++ Q, R,
        (windows_cons seen a L).trans ((congrArg (_ ++ ·) h1).trans (List.append_assoc _ _ _).symm), ?_⟩
      rw [bytes_append, window_bytes, h2, List.idxOf_cons, ite_eq_right fun e => he (eq_of_beq e)]
      omega

/-- **The program**: the functions, the pad, the windows. -/
def placeProg (fs : List Fn) (L : List Label) : Program :=
  joined fs ++ (.nops (dataAt - bytes (joined fs)) :: windows [] L)

variable {fs : List Fn} {L : List Label}

theorem place_bytes (hb : bytes (joined fs) ≤ dataAt) : bytes (placeProg fs L) = dataAt + 0x4000 * L.length := by
  have h : bytes (.nops (dataAt - bytes (joined fs)) :: windows [] L) =
      dataAt - bytes (joined fs) + 0x4000 * L.length :=
    congrArg (dataAt - bytes (joined fs) + ·) (bytes_windows [] L)
  unfold placeProg
  rw [bytes_append, h]
  omega

theorem place_nodup (ho : (fs.flatMap (·.own)).Nodup)
    (hd : ∀ l ∈ L, ownOf l ∉ fs.flatMap (·.own)) : (progLabels (placeProg fs L)).Nodup := by
  have hw : progLabels (.nops (dataAt - bytes (joined fs)) :: windows [] L) = progLabels (windows [] L) := rfl
  unfold placeProg
  rw [progLabels_append, hw]
  exact List.pairwise_append.mpr ⟨joined_nodup ho, windows_nodup [] L, fun l hl l' hl' he =>
    hd l' (windows_mem hl').1 (he ▸ joined_owned hl)⟩

/-! ## The host -/

theorem place_lt (hb : bytes (joined fs) ≤ dataAt) (hL : L.length ≤ 2 ^ 20) : bytes (placeProg fs L) < 2 ^ 64 := by
  have h0 : dataAt = 0x1000000 := rfl
  rw [place_bytes hb]
  omega

/-- **The host** of the functions `fs` and the data labels `L`. -/
@[instance_reducible]
def placeHost (fs : List Fn) (L : List Label) (hb : bytes (joined fs) ≤ dataAt) (hL : L.length ≤ 2 ^ 20) : Host :=
  seqHost (placeProg fs L) (place_lt hb hL)

/-- **Each function is placed.** -/
theorem place_placed (hb : bytes (joined fs) ≤ dataAt) (hc : L.length ≤ 2 ^ 20) (ho : (fs.flatMap (·.own)).Nodup)
    (hd : ∀ l ∈ L, ownOf l ∉ fs.flatMap (·.own)) {f : Fn} (hf : f ∈ fs) :
    ∃ k, @Placed (placeHost fs L hb hc) f.code k := by
  obtain ⟨k, t, ht⟩ := joined_infix hf
  refine ⟨k, seq_placed (place_nodup ho hd) ⟨t ++ List.drop (k - (joined fs).length)
    (.nops (dataAt - bytes (joined fs)) :: windows [] L), ?_⟩⟩
  unfold placeProg
  rw [List.drop_append, ← ht, List.append_assoc]

theorem get_mid {α : Type} : ∀ (q : List α) (x : α) (r : List α), (q ++ x :: r)[q.length]? = some x
  | [], _, _ => rfl
  | _ :: q, x, r => get_mid q x r

/-- **Each data label is at its window.** -/
theorem place_data (hb : bytes (joined fs) ≤ dataAt) (hc : L.length ≤ 2 ^ 20) (ho : (fs.flatMap (·.own)).Nodup)
    (hd : ∀ l ∈ L, ownOf l ∉ fs.flatMap (·.own)) {l : Label} (hl : l ∈ L) :
    @addrOf (@instLabelsOfHost (placeHost fs L hb hc)) l = BitVec.ofNat 64 (idxAddr L l) := by
  obtain ⟨Q, R, h1, h2⟩ := windows_split (seen := []) hl List.not_mem_nil
  have hp : placeProg fs L = (joined fs ++ .nops (dataAt - bytes (joined fs)) :: Q) ++ .label l :: R := by
    unfold placeProg
    rw [h1, List.append_assoc, List.cons_append]
  have hk : (placeProg fs L)[(joined fs ++ .nops (dataAt - bytes (joined fs)) :: Q).length]? = some (.label l) := by
    rw [hp]
    exact get_mid _ _ _
  have hq : bytes (.nops (dataAt - bytes (joined fs)) :: Q) = dataAt - bytes (joined fs) + 0x4000 * L.idxOf l :=
    congrArg (dataAt - bytes (joined fs) + ·) h2
  have hn : bytes ((placeProg fs L).take (joined fs ++ .nops (dataAt - bytes (joined fs)) :: Q).length) =
      dataAt + 0x4000 * L.idxOf l := by
    rw [hp, List.take_left, bytes_append, hq]
    omega
  exact congrArg (·.toBitVec) ((seq_label (place_nodup ho hd) hk).trans (congrArg Int64.ofNat hn))

theorem joined_append (fs gs : List Fn) : joined (fs ++ gs) = joined fs ++ joined gs := by
  unfold joined
  rw [List.map_append, List.flatten_append]

/-- **A label of a function** is at the number of bytes before it: those of the functions in front, then those in the
function's own code. -/
theorem place_label {as bs : List Fn} {f : Fn} (hb : bytes (joined (as ++ f :: bs)) ≤ dataAt) (hc : L.length ≤ 2 ^ 20)
    (ho : ((as ++ f :: bs).flatMap (·.own)).Nodup) (hd : ∀ l ∈ L, ownOf l ∉ (as ++ f :: bs).flatMap (·.own))
    {l : Label} {j : Nat} (hj : f.code[j]? = some (.label l)) :
    @addrOf (@instLabelsOfHost (placeHost (as ++ f :: bs) L hb hc)) l =
      BitVec.ofNat 64 (bytes (joined as) + bytes (f.code.take j)) := by
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  have hp : placeProg (as ++ f :: bs) L = joined as ++ (f.code ++ (joined bs ++
      (.nops (dataAt - bytes (joined (as ++ f :: bs))) :: windows [] L))) := by
    unfold placeProg
    rw [joined_append, joined_cons, List.append_assoc, List.append_assoc]
  have hk : (placeProg (as ++ f :: bs) L)[(joined as).length + j]? = some (.label l) := by
    rw [hp, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hlt, hj]
  have hn : bytes ((placeProg (as ++ f :: bs) L).take ((joined as).length + j)) =
      bytes (joined as) + bytes (f.code.take j) := by
    rw [hp, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.take_append_of_le_length (Nat.le_of_lt hlt), bytes_append]
  exact congrArg (·.toBitVec) ((seq_label (place_nodup ho hd) hk).trans (congrArg Int64.ofNat hn))

end

#guard_axioms place_placed
#guard_axioms place_data
#guard_axioms place_label

end ProverAsm.Witness.PlaceHost
