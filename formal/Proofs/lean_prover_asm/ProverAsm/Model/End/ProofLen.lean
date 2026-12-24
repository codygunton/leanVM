module

public import Spec.Prover.Run

/-!
# The proof's length, bounded by the verifier's program (Decision 22)

The transcript's bytes come from `runFrom` walking the verifier's program `P`: each `read` emits a scalar's bytes,
each `grind` the nonce's, each `commit` a root's, each `query` an opening, whatever the script supplies (a script that
does not follow `P` only gives defaults). So a bound on the proof's length is a property of `P` alone:
`ProgBytesLe cs n P`, every path of `P` emits at most `n` bytes, the trees committed so far of heights and row widths
`cs`. `runFrom_length_le`: a run's bytes are at most the bound. At every call that appends to the proof the remaining
budget bounds the call's bytes (`ProgBytesLe.read_le` …), so a caller that keeps `proof.length + budget ≤ 2 ^ 61`
gives `PsCallPre`'s `2 * (proof.length + nb) ≤ 2 ^ 63`.

The byte counts are the spec's encodings' lengths, by name: `readBytes` a scalar's (`E.toBytes`), `nonceBytes` a
nonce's (`nonceOf`), `rootBytes` a root's (`digestBytes`), `wordBytes8` a leaf word's (`K.toBytes`).
-/

namespace ProverAsm.Model.End

open LeanVM.Prover LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

@[expose] public section

/-- A scalar's bytes, as `read` emits them. -/
def readBytes : Nat := (0 : E).toBytes.length

/-- A nonce's bytes, as `grind` emits them. -/
def nonceBytes : Nat := (nonceOf 0).toBytes.length

/-- A Merkle root's bytes, as `commit` emits them. -/
def rootBytes : Nat := (digestBytes default).length

/-- A leaf word's bytes, as an opening holds them. -/
def wordBytes8 : Nat := (K.toBytes 0).length

theorem wordBytes_len (w : UInt64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

theorem K_toBytes_length (a : K) : (K.toBytes a).length = wordBytes8 := by
  unfold wordBytes8 K.toBytes
  rw [wordBytes_len, wordBytes_len]

theorem E_toBytes_length (x : E) : x.toBytes.length = readBytes := by
  unfold readBytes E.toBytes
  simp only [List.length_append, K_toBytes_length]

theorem nonce_toBytes_length (x : E) : x.toBytes.length = nonceBytes := by
  unfold nonceBytes
  rw [E_toBytes_length, E_toBytes_length]

theorem sum_map_const {β : Type} (l : List β) (c : Nat) : (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem digestBytes_length (d : Digest256) : (digestBytes d).length = rootBytes := by
  unfold rootBytes digestBytes
  simp only [List.length_flatMap, wordBytes_len, sum_map_const, Vector.length_toList]

/-- **The bytes an opening of a tree of height `ht`, rows of `row` words, at `npos` positions may hold**: a leaf's row
and a sibling per level, per position. -/
def openBound (ht row npos : Nat) : Nat := npos * (wordBytes8 * row + rootBytes * ht)

/-- **Every path of the program `P` emits at most `n` proof bytes**, the trees committed so far of heights and row
widths `cs`. -/
inductive ProgBytesLe {α : Type} : List (Nat × Nat) → Nat → VerifierProgram α → Prop
  | ret {cs n a} : ProgBytesLe cs n (.ret a)
  | fail {cs n} : ProgBytesLe cs n .fail
  | read {cs n k} : readBytes ≤ n → (∀ x, ProgBytesLe cs (n - readBytes) (k x)) → ProgBytesLe cs n (.read k)
  | sample {cs n k} : (∀ r, ProgBytesLe cs n (k r)) → ProgBytesLe cs n (.sample k)
  | grind {cs n bits k} : nonceBytes ≤ n → ProgBytesLe cs (n - nonceBytes) k → ProgBytesLe cs n (.grind bits k)
  | commit {cs n ht width row k} : rootBytes ≤ n → ProgBytesLe (cs ++ [(ht, row)]) (n - rootBytes) k →
      ProgBytesLe cs n (.commit ht width row k)
  | queryNone {cs n i ps k} : cs[i]? = none → ProgBytesLe cs n (.query i ps k)
  | query {cs n i ps k ht row} : cs[i]? = some (ht, row) → openBound ht row ps.length ≤ n →
      (∀ rows, ProgBytesLe cs (n - openBound ht row ps.length) (k rows)) → ProgBytesLe cs n (.query i ps k)

/-! ## The bytes of an opening -/

theorem length_drop_le' {β : Type} (l : List β) (k : Nat) : (l.drop (l.length - k)).length ≤ k := by
  rw [List.length_drop]
  omega

theorem eraseDups_length_le {β : Type} [BEq β] : ∀ (n : Nat) (l : List β), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hf := List.length_filter_le (fun b ↦ !b == a) as
    have := eraseDups_length_le n (as.filter fun b ↦ !b == a) (by simp at h; omega)
    omega

/-- The bytes of a list of tokens. -/
def tokBytes (l : List Bytes) : Nat := (l.map List.length).sum

theorem tokBytes_append (a b : List Bytes) : tokBytes (a ++ b) = tokBytes a + tokBytes b := by
  simp [tokBytes]

theorem tokBytes_map_le {β : Type} (l : List β) (f : β → Bytes) {c : Nat} (h : ∀ x ∈ l, (f x).length ≤ c) :
    tokBytes (l.map f) ≤ l.length * c := by
  induction l with
  | nil => simp [tokBytes]
  | cons x xs ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [tokBytes, List.map_map, List.map_cons, List.sum_cons, Function.comp_def] at h2 ⊢
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- A fold that adds at most `c` bytes a step, keeping its node list at most `D` long. -/
theorem foldl_tokBytes_le {f : List Bytes × List Nat → Nat → List Bytes × List Nat} {D c : Nat}
    (hf : ∀ acc l, acc.2.length ≤ D → tokBytes (f acc l).1 ≤ tokBytes acc.1 + c ∧ (f acc l).2.length ≤ D) :
    ∀ (ls : List Nat) (acc : List Bytes × List Nat), acc.2.length ≤ D →
      tokBytes (ls.foldl f acc).1 ≤ tokBytes acc.1 + ls.length * c ∧ (ls.foldl f acc).2.length ≤ D
  | [], acc, h => by simp [h]
  | l :: ls, acc, h => by
    obtain ⟨h1, h2⟩ := hf acc l h
    obtain ⟨h3, h4⟩ := foldl_tokBytes_le hf ls (f acc l) h2
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    exact ⟨by omega, h4⟩

/-- **An opening's bytes are at most `openBound`.** -/
theorem openingBytes_length_le (t : Tree) (row : Nat) (ps : List Nat) :
    (t.openingBytes row ps).length ≤ openBound t.height row ps.length := by
  obtain ⟨distinct, hdist⟩ : ∃ d : List Nat, d = ps.eraseDups.mergeSort (· ≤ ·) := ⟨_, rfl⟩
  have hD : distinct.length ≤ ps.length := by
    rw [hdist, List.length_mergeSort]
    exact eraseDups_length_le _ ps (Nat.le_refl _)
  have hflat : ∀ l : List Bytes, l.reverse.flatten.length = tokBytes l := fun l ↦ by
    simp [tokBytes, List.length_flatten, List.sum_reverse]
  simp only [Tree.openingBytes, Tree.openingTokens]
  rw [← hdist, hflat, tokBytes_append]
  have hrows := tokBytes_map_le distinct
    (fun q ↦ ((t.word (q % 2 ^ t.height)).drop ((t.word (q % 2 ^ t.height)).length - row)).flatMap K.toBytes)
    (c := wordBytes8 * row) fun q _ ↦ by
      rw [List.length_flatMap]
      simp only [K_toBytes_length, sum_map_const]
      have := length_drop_le' (t.word (q % 2 ^ t.height)) row
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ this
  have hsib := foldl_tokBytes_le (D := distinct.length) (c := distinct.length * rootBytes)
    (f := fun (acc : List Bytes × List Nat) l ↦
      (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦
          digestBytes ((t.levels.getD l #[]).getD (sibling i) default),
        (acc.2.map (· / 2)).eraseDups))
    (fun acc l h ↦ by
      refine ⟨?_, ?_⟩
      · show tokBytes (acc.1 ++ _) ≤ _
        rw [tokBytes_append]
        have := tokBytes_map_le (acc.2.filter fun i ↦ sibling i ∉ acc.2)
          (fun i ↦ digestBytes ((t.levels.getD l #[]).getD (sibling i) default)) (c := rootBytes)
          fun i _ ↦ Nat.le_of_eq (digestBytes_length _)
        have hf := List.length_filter_le (fun i ↦ decide (sibling i ∉ acc.2)) acc.2
        have : (acc.2.filter fun i ↦ sibling i ∉ acc.2).length * rootBytes ≤ distinct.length * rootBytes :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · show ((acc.2.map (· / 2)).eraseDups).length ≤ _
        have := eraseDups_length_le _ (acc.2.map (· / 2)) (Nat.le_refl _)
        rw [List.length_map] at this
        omega)
    (List.range t.height) ([], distinct) (Nat.le_refl _)
  rw [List.length_range] at hsib
  have hz : tokBytes ([] : List Bytes) = 0 := rfl
  rw [hz, Nat.zero_add] at hsib
  refine Nat.le_trans (Nat.add_le_add hrows hsib.1) ?_
  unfold openBound
  have e1 : distinct.length * (wordBytes8 * row) ≤ ps.length * (wordBytes8 * row) := Nat.mul_le_mul_right _ hD
  have e2 : t.height * (distinct.length * rootBytes) ≤ ps.length * (rootBytes * t.height) := by
    rw [Nat.mul_comm t.height, Nat.mul_assoc, Nat.mul_comm rootBytes]
    exact Nat.mul_le_mul_right _ hD
  rw [Nat.mul_add]
  omega

/-! ## The run -/

section
variable (F : KeccakState → Id KeccakState)

/-- A tree built at height `ht` has height `ht`. -/
theorem buildTreeM_height (ht : Nat) (w : Word) : (buildTreeM (m := Id) F ht w).run.height = ht := rfl

/-- **A run's bytes are at most the program's bound.** -/
theorem runFrom_length_le {α β : Type} {cs : List (Nat × Nat)} {n : Nat} {P : VerifierProgram α}
    (h : ProgBytesLe cs n P) :
    ∀ (S : Option (Script β)) (sp : Sponge) (ts : List (Tree × Nat)), ts.map (fun t ↦ (t.1.height, t.2)) = cs →
      ∀ bytes, (runFrom (m := Id) F P S sp ts).run = some bytes → bytes.length ≤ n := by
  induction h with
  | ret => intro S sp ts _ bytes hb; simp [runFrom] at hb; subst hb; simp
  | fail => intro S sp ts _ bytes hb; simp [runFrom] at hb; subst hb; simp
  | @read cs n k hn _ ih =>
    intro S sp ts hts bytes hb
    simp only [runFrom, Id.run_bind, Id.run_pure] at hb
    generalize hr : (runFrom (m := Id) F (k (Script.msgOf S)) (Script.afterSend S) _ ts).run = r at hb
    cases r with
    | none => simp at hb
    | some r =>
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      have := ih (Script.msgOf S) _ _ ts hts r hr
      rw [List.length_append, E_toBytes_length]
      omega
  | @sample cs n k _ ih =>
    intro S sp ts hts bytes hb
    simp only [runFrom, Id.run_bind] at hb
    exact ih _ _ _ ts hts bytes hb
  | @grind cs n bits k hn _ ih =>
    intro S sp ts hts bytes hb
    simp only [runFrom, Id.run_bind] at hb
    split at hb
    · simp at hb
    · rename_i x hx
      simp only [Id.run_bind, Id.run_pure] at hb
      generalize hr : (runFrom (m := Id) F k (Script.afterGrind S) _ ts).run = r at hb
      cases r with
      | none => simp at hb
      | some r =>
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        have := ih _ _ ts hts r hr
        rw [List.length_append, nonce_toBytes_length]
        omega
  | @commit cs n ht width row k hn _ ih =>
    intro S sp ts hts bytes hb
    simp only [runFrom, Id.run_bind, Id.run_pure] at hb
    generalize hr : (runFrom (m := Id) F k (Script.afterCommit S) _ (ts ++ _)).run = r at hb
    cases r with
    | none => simp at hb
    | some r =>
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      have := ih _ _ _ (by rw [List.map_append, hts]; rfl) r hr
      rw [List.length_append, digestBytes_length]
      omega
  | @queryNone cs n i ps k hi =>
    intro S sp ts hts bytes hb
    have : ts[i]? = none := by
      rw [← hts, List.getElem?_map] at hi
      cases h' : ts[i]? <;> simp_all
    simp only [runFrom, this, Id.run_pure, Option.some.injEq] at hb
    subst hb
    simp
  | @query cs n i ps k ht row hi hb0 _ ih =>
    intro S sp ts hts bytes hb
    rw [← hts, List.getElem?_map] at hi
    cases h' : ts[i]? with
    | none => simp [h'] at hi
    | some tr =>
      obtain ⟨tree, row'⟩ := tr
      simp only [h', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨h1, h2⟩ := hi
      subst h1 h2
      simp only [runFrom, h', Id.run_bind, Id.run_pure] at hb
      generalize hr : (runFrom (m := Id) F (k _) (Script.afterQuery _ S) sp ts).run = r at hb
      cases r with
      | none => simp at hb
      | some r =>
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        have := ih _ _ _ ts hts r hr
        have ho := openingBytes_length_le tree row' ps
        rw [List.length_append]
        omega

end

/-! ## The calls' bound

Every prefix a run emits, the one a failing grind or a script that stops early leaves included, is the bytes of the
moves taken so far: a caller that walks `P` keeps `proof.length + budget ≤ B`, the budget the `ProgBytesLe` index at the
node it stands at, and each move's bytes within the budget (`read_le`, `grind_le`, `commit_le`, `query_le`). -/

/-- **A call's bound** from the budget: the proof so far and the budget left at most `2 ^ 61`, the call's `nb` bytes
within the budget. -/
theorem call_bound {len budget nb : Nat} (h : len + budget ≤ 2 ^ 61) (hnb : nb ≤ budget) :
    2 * (len + nb) ≤ 2 ^ 63 := by
  omega

theorem ProgBytesLe.read_le {α : Type} {cs : List (Nat × Nat)} {n : Nat} {k : E → VerifierProgram α}
    (h : ProgBytesLe cs n (.read k)) : readBytes ≤ n ∧ ∀ x, ProgBytesLe cs (n - readBytes) (k x) := by
  cases h with
  | read h1 h2 => exact ⟨h1, h2⟩

theorem ProgBytesLe.grind_le {α : Type} {cs : List (Nat × Nat)} {n bits : Nat} {k : VerifierProgram α}
    (h : ProgBytesLe cs n (.grind bits k)) : nonceBytes ≤ n ∧ ProgBytesLe cs (n - nonceBytes) k := by
  cases h with
  | grind h1 h2 => exact ⟨h1, h2⟩

theorem ProgBytesLe.commit_le {α : Type} {cs : List (Nat × Nat)} {n ht width row : Nat} {k : VerifierProgram α}
    (h : ProgBytesLe cs n (.commit ht width row k)) :
    rootBytes ≤ n ∧ ProgBytesLe (cs ++ [(ht, row)]) (n - rootBytes) k := by
  cases h with
  | commit h1 h2 => exact ⟨h1, h2⟩

theorem ProgBytesLe.query_le {α : Type} {cs : List (Nat × Nat)} {n i ht row : Nat} {ps : List Nat}
    {k : List (List K) → VerifierProgram α} (h : ProgBytesLe cs n (.query i ps k)) (hi : cs[i]? = some (ht, row)) :
    openBound ht row ps.length ≤ n ∧ ∀ rows, ProgBytesLe cs (n - openBound ht row ps.length) (k rows) := by
  cases h with
  | queryNone h0 => rw [h0] at hi; cases hi
  | query h1 h2 h3 =>
    rw [h1, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨h2, h3⟩

theorem ProgBytesLe.sample_le {α : Type} {cs : List (Nat × Nat)} {n : Nat} {k : E → VerifierProgram α}
    (h : ProgBytesLe cs n (.sample k)) (r : E) : ProgBytesLe cs n (k r) := by
  cases h with
  | sample h1 => exact h1 r

end

end ProverAsm.Model.End
