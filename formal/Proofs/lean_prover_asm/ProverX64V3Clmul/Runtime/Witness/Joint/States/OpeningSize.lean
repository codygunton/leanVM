import ProverAsm.Model.Transcript.Prover
import ProverAsm.Witness.WhirPre
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# How much the opening can write, for a stack of `2 ^ 16` places at the rate `1 / 2`

- `Fits H R Q n j Post P`: along each way through the verifier's program `P`, a prover sends at most `n` scalars, nonces and roots and opens at most `j` trees, each at `Q` positions at most; the trees committed on the way have the height `H` at most
  and rows of `R` words at most; `Post` holds of what `P` returns;
- `proveFrom_size`: so a run of the prover beside `P` makes its proof longer by `32 * n` bytes at most, and its openings have `Q * (8 * R + 32 * H)` bytes at most each;
- `opening_fits`: the opening's program at `(16, 1)`, with any claims.
-/

namespace ProverAsm.Witness.OpeningCut

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Transcript

/-- **The program is small.** -/
def Fits (H R Q : Nat) {α : Type} (Post : α → Prop) : Nat → Nat → VerifierProgram α → Prop
  | _, _, .ret a => Post a
  | _, _, .fail => True
  | n, j, .read k => 0 < n ∧ ∀ x, Fits H R Q Post (n - 1) j (k x)
  | n, j, .sample k => ∀ x, Fits H R Q Post n j (k x)
  | n, j, .grind _ k => 0 < n ∧ Fits H R Q Post (n - 1) j k
  | n, j, .commit ht _ row k => (0 < n ∧ ht ≤ H ∧ row ≤ R) ∧ Fits H R Q Post (n - 1) j k
  | n, j, .query _ qs k => (0 < j ∧ qs.length ≤ Q) ∧ ∀ rows, Fits H R Q Post n (j - 1) (k rows)

section
variable {H R Q : Nat} {α β : Type}

theorem Fits.mono {Post' : β → Prop} : ∀ (P : VerifierProgram β) {n j N J : Nat}, Fits H R Q Post' n j P → n ≤ N → j ≤ J → Fits H R Q Post' N J P := by
  intro P
  induction P with
  | ret a => exact fun h _ _ ↦ h
  | fail => exact fun _ _ _ ↦ trivial
  | read k ih => exact fun h h1 h2 ↦ ⟨Nat.lt_of_lt_of_le h.1 h1, fun x ↦ ih x (h.2 x) (Nat.sub_le_sub_right h1 1) h2⟩
  | sample k ih => exact fun h h1 h2 x ↦ ih x (h x) h1 h2
  | grind b k ih => exact fun h h1 h2 ↦ ⟨Nat.lt_of_lt_of_le h.1 h1, ih h.2 (Nat.sub_le_sub_right h1 1) h2⟩
  | commit ht w row k ih => exact fun h h1 h2 ↦ ⟨⟨Nat.lt_of_lt_of_le h.1.1 h1, h.1.2⟩, ih h.2 (Nat.sub_le_sub_right h1 1) h2⟩
  | query i qs k ih => exact fun h h1 h2 ↦ ⟨⟨Nat.lt_of_lt_of_le h.1.1 h2, h.1.2⟩, fun x ↦ ih x (h.2 x) h1 (Nat.sub_le_sub_right h2 1)⟩

theorem Fits.bind {Post : α → Prop} {Post' : β → Prop} {f : α → VerifierProgram β} {m l : Nat} (hf : ∀ a, Post a → Fits H R Q Post' m l (f a)) {P : VerifierProgram α} : ∀ {n j N J : Nat}, Fits H R Q Post n j P → n + m ≤ N → j + l ≤ J →
    Fits H R Q Post' N J (P.bind f) := by
  induction P with
  | ret a => exact fun h h1 h2 ↦ Fits.mono _ (hf a h) (by omega) (by omega)
  | fail => exact fun _ _ _ ↦ trivial
  | read k ih => exact fun h h1 h2 ↦ ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by have := h.1; omega) h2⟩
  | sample k ih => exact fun h h1 h2 x ↦ ih x (h x) h1 h2
  | grind b k ih => exact fun h h1 h2 ↦ ⟨by have := h.1; omega, ih h.2 (by have := h.1; omega) h2⟩
  | commit ht w row k ih => exact fun h h1 h2 ↦ ⟨⟨by have := h.1.1; omega, h.1.2⟩, ih h.2 (by have := h.1.1; omega) h2⟩
  | query i qs k ih => exact fun h h1 h2 ↦ ⟨⟨by have := h.1.1; omega, h.1.2⟩, fun x ↦ ih x (h.2 x) h1 (by have := h.1.1; omega)⟩

/-! ## An opening's bytes -/

theorem eraseDups_le {γ : Type} [BEq γ] [LawfulBEq γ] (l : List γ) : l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst h
    match l with
    | [] => simp
    | a :: l =>
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      have h1 := List.length_filter_le (fun b ↦ !b == a) l
      have h2 := ih _ (by rw [List.length_cons]; omega) (l.filter fun b ↦ !b == a) rfl
      omega

theorem flatten_le {γ : Type} {c : Nat} : ∀ (l : List (List γ)), (∀ x ∈ l, x.length ≤ c) → l.flatten.length ≤ l.length * c
  | [], _ => by simp
  | x :: l, h => by
    have h1 := flatten_le l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have h2 := h x List.mem_cons_self
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem flatten_sum {γ : Type} (l : List (List γ)) : l.reverse.flatten.length = l.flatten.length := by
  rw [List.length_flatten, List.length_flatten, List.map_reverse, List.sum_reverse]

/-- **An opening has a row and a path for each position at most.** -/
theorem opening_le (t : Tree) (row : Nat) (qs : List Nat) : (t.openingBytes row qs).length ≤ qs.length * (8 * row + 32 * t.height) := by
  have hd : (qs.eraseDups.mergeSort (· ≤ ·)).length ≤ qs.length := by rw [List.length_mergeSort]; exact eraseDups_le qs
  unfold Tree.openingBytes
  rw [flatten_sum]
  unfold Tree.openingTokens
  dsimp only
  generalize qs.eraseDups.mergeSort (· ≤ ·) = ds at hd
  rw [List.flatten_append, List.length_append]
  have h1 : ((ds.map fun q ↦ ((t.word (q % 2 ^ t.height)).drop ((t.word (q % 2 ^ t.height)).length - row)).flatMap K.toBytes).flatten).length ≤ ds.length * (8 * row) := by
    refine (flatten_le (c := 8 * row) _ fun x hx ↦ ?_).trans (by rw [List.length_map])
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_drop]
    omega
  have h2 : ∀ (L : List Nat) (acc : List Bytes × List Nat), (∀ x ∈ acc.1, x.length ≤ 32) → acc.2.length ≤ ds.length →
      (∀ x ∈ (L.foldl (fun (acc : List Bytes × List Nat) l ↦ (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦ digestBytes ((t.levels.getD l #[]).getD (sibling i) default), (acc.2.map (· / 2)).eraseDups)) acc).1, x.length ≤ 32) ∧
      (L.foldl (fun (acc : List Bytes × List Nat) l ↦ (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦ digestBytes ((t.levels.getD l #[]).getD (sibling i) default), (acc.2.map (· / 2)).eraseDups)) acc).1.length ≤ acc.1.length + L.length * ds.length := by
    intro L
    induction L with
    | nil => exact fun acc h _ ↦ ⟨h, by simp⟩
    | cons l L ih =>
      intro acc ha hb
      have a1 : ∀ x ∈ acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦ digestBytes ((t.levels.getD l #[]).getD (sibling i) default), x.length ≤ 32 := fun x hx ↦ by
        rcases List.mem_append.1 hx with hx | hx
        · exact ha x hx
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
          exact Nat.le_of_eq (NativeProver.Transcript.length_digestBytes _)
      obtain ⟨g1, g2⟩ := ih (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦ digestBytes ((t.levels.getD l #[]).getD (sibling i) default), (acc.2.map (· / 2)).eraseDups) a1
        ((eraseDups_le _).trans (by rw [List.length_map]; exact hb))
      rw [List.foldl_cons]
      refine ⟨g1, g2.trans ?_⟩
      have := List.length_filter_le (fun i ↦ decide (sibling i ∉ acc.2)) acc.2
      rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      omega
  obtain ⟨g1, g2⟩ := h2 (List.range t.height) ([], ds) (fun _ h ↦ absurd h List.not_mem_nil) (Nat.le_refl _)
  have h3 := flatten_le _ g1
  rw [List.length_range, List.length_nil, Nat.zero_add] at g2
  refine (Nat.add_le_add h1 (h3.trans (Nat.mul_le_mul_right 32 g2))).trans ?_
  rw [show ds.length * (8 * row) + t.height * ds.length * 32 = ds.length * (8 * row + 32 * t.height) by ring]
  exact Nat.mul_le_mul_right _ hd

/-! ## The run -/

theorem scalar_len (x : E) : x.toBytes.length = 24 := rfl
theorem digest_len (r : Digest256) : (digestBytes r).length = 32 := NativeProver.Transcript.length_digestBytes r

/-- **What a run beside a small program writes.** The state after it still holds a sponge. -/
theorem proveFrom_size {π : KeccakState → KeccakState} {Post : α → Prop} : ∀ (P : VerifierProgram α) {n j : Nat} (_ : Fits H R Q Post n j P) (_ : GrindsOk P) (S : Option (Script β)) (ps : ProverState) (sp : Sponge) (_ : Holds ps.fs sp) (cs : List (Tree × Nat))
    (_ : ∀ c ∈ cs, c.1.height ≤ H ∧ c.2 ≤ R) (ps' : ProverState), proveFrom π P S ps cs = some ps' →
    (∃ sp', Holds ps'.fs sp') ∧ ps'.proof.length ≤ ps.proof.length + 32 * n ∧ ps'.openings.length ≤ ps.openings.length + j ∧ ∀ o ∈ ps'.openings, o ∈ ps.openings ∨ o.length ≤ Q * (8 * R + 32 * H) := by
  intro P
  induction P with
  | ret a =>
    intro n j _ _ S ps sp hs cs _ ps' h
    obtain rfl := Option.some.inj h
    exact ⟨⟨sp, hs⟩, by omega, by omega, fun _ h ↦ .inl h⟩
  | fail =>
    intro n j _ _ S ps sp hs cs _ ps' h
    obtain rfl := Option.some.inj h
    exact ⟨⟨sp, hs⟩, by omega, by omega, fun _ h ↦ .inl h⟩
  | read k ih =>
    intro n j hf hg S ps sp hs cs hc ps' h
    have hs' : Holds (ps.addScalar π (Script.msgOf S)).fs (Id.run (absorb (m := Id) π sp (Script.msgOf S) dsObserve)) := by rw [addScalar_fs]; exact holds_observe π hs _
    obtain ⟨h1, h2, h3, h4⟩ := ih _ (hf.2 _) (hg _) _ _ _ hs' cs hc ps' h
    rw [addScalar_proof, List.length_append, scalar_len] at h2
    rw [addScalar_openings] at h3 h4
    exact ⟨h1, by have := hf.1; omega, h3, h4⟩
  | sample k ih =>
    intro n j hf hg S ps sp hs cs hc ps' h
    have hs' : Holds (ps.sample π).2.fs (Id.run (squeeze (m := Id) π sp)).2 := by rw [sample_fs]; exact (holds_sample π hs).2
    obtain ⟨h1, h2, h3, h4⟩ := ih _ (hf _) (hg _) _ _ _ hs' cs hc ps' h
    rw [sample_proof] at h2
    rw [sample_openings] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  | grind bits k ih =>
    intro n j hf hg S ps sp hs cs hc ps' h
    simp only [proveFrom] at h
    rw [grind_of_pos' π ps hg.1] at h
    cases hn : grindNonce π ps.fs bits with
    | none => rw [hn] at h; cases h
    | some x =>
      rw [hn] at h
      have hs' : Holds (ps.fs.absorbNonce π x.toUInt64) (Id.run (absorbNonce (m := Id) π sp (nonceOf x))).2 := by rw [nonceOf_eq]; exact holds_absorbNonce π hs x.toUInt64
      obtain ⟨h1, h2, h3, h4⟩ := ih hf.2 hg.2.2 _ ⟨_, ps.proof ++ (nonceOf x).toBytes, ps.openings⟩ _ hs' cs hc ps' h
      rw [List.length_append, scalar_len] at h2
      exact ⟨h1, by have := hf.1; omega, h3, h4⟩
  | commit ht w row k ih =>
    intro n j hf hg S ps sp hs cs hc ps' h
    have hs' := fun r ↦ holds_observe π (holds_observe π hs (digestHalves r).1) (digestHalves r).2
    obtain ⟨h1, h2, h3, h4⟩ := ih hf.2 hg _ _ _ (by rw [addRoot_fs]; exact hs' _) _ (fun c hx ↦ by
      rcases List.mem_append.1 hx with hx | hx
      · exact hc c hx
      · obtain rfl := List.mem_singleton.1 hx
        exact hf.1.2) ps' h
    rw [addRoot_proof, List.length_append, digest_len] at h2
    rw [addRoot_openings] at h3 h4
    exact ⟨h1, by have := hf.1.1; omega, h3, h4⟩
  | query i qs k ih =>
    intro n j hf hg S ps sp hs cs hc ps' h
    simp only [proveFrom] at h
    cases ht : cs[i]? with
    | none =>
      rw [ht] at h
      obtain rfl := Option.some.inj h
      exact ⟨⟨sp, hs⟩, by omega, by omega, fun _ h ↦ .inl h⟩
    | some c =>
      rw [ht] at h
      obtain ⟨tree, row⟩ := c
      obtain ⟨k1, k2⟩ := hc _ (List.mem_of_getElem? ht)
      obtain ⟨h1, h2, h3, h4⟩ := ih _ (hf.2 _) (hg _) _ _ sp (by rw [addMerkleOpening_fs]; exact hs) cs hc ps' h
      rw [addMerkleOpening_proof] at h2
      rw [addMerkleOpening_openings, List.length_append, List.length_singleton] at h3
      rw [addMerkleOpening_openings] at h4
      refine ⟨h1, h2, by have := hf.1.1; omega, fun o ho ↦ (h4 o ho).elim (fun h ↦ ?_) .inr⟩
      refine (List.mem_append.1 h).imp id fun h ↦ ?_
      obtain rfl := List.mem_singleton.1 h
      exact (opening_le tree row qs).trans (Nat.mul_le_mul hf.1.2 (by dsimp only at k1 k2; omega))

/-! ## The pieces of the opening's program -/

theorem fits_ret {Post : α → Prop} {n j : Nat} {a : α} (h : Post a) : Fits H R Q Post n j (.ret a) := h
theorem fits_sample {Post : α → Prop} {n j : Nat} {k : E → VerifierProgram α} (h : ∀ x, Fits H R Q Post n j (k x)) : Fits H R Q Post n j (.sample k) := h
/-- A value that is returned goes on. -/
theorem fits_on {Post : β → Prop} {n j : Nat} {a : α} {f : α → VerifierProgram β} (h : Fits H R Q Post n j (f a)) : Fits H R Q Post n j ((VerifierProgram.ret a).bind f) := h
theorem fits_grind : Fits H R Q (fun _ : Unit ↦ True) 1 0 (VerifierProgram.grindProofOfWork Whir.queryGrindingBits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨Nat.one_pos, trivial⟩

theorem fits_samples : ∀ n, Fits H R Q (fun xs : List E ↦ xs.length = n) 0 0 (VerifierProgram.sampleChallenges n)
  | 0 => rfl
  | n + 1 => fun _ ↦ Fits.bind (m := 0) (l := 0) (f := fun xs ↦ .ret (_ :: xs)) (fun _ h ↦ fits_ret (congrArg (· + 1) h)) (fits_samples n) (Nat.le_refl _) (Nat.le_refl _)

theorem fits_reads : ∀ n, Fits H R Q (fun _ : List E ↦ True) n 0 (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => ⟨Nat.succ_pos n, fun _ ↦ Fits.bind (m := 0) (l := 0) (f := fun xs ↦ .ret (_ :: xs)) (fun _ _ ↦ fits_ret trivial) (fits_reads n) (Nat.le_refl _) (Nat.le_refl _)⟩

theorem fits_sumcheck : ∀ (k : Nat) (claim : E), Fits H R Q (fun r : List E × E ↦ r.1.length = k) (2 * k) 0 (sumcheck claim 3 (List.replicate k none))
  | 0, _ => rfl
  | k + 1, claim => by
    rw [List.replicate_succ]
    refine Fits.bind (Post := fun _ ↦ True) (n := 2) (j := 0) (m := 2 * k) (l := 0) (fun msg _ ↦ fits_sample fun c ↦ ?_) (P := sumcheckRoundPoly 3 claim none) ⟨by decide, fun _ ↦ ⟨by decide, fun _ ↦ trivial⟩⟩ (by omega) (Nat.le_refl _)
    exact Fits.bind (m := 0) (l := 0) (Post' := fun r : List E × E ↦ r.1.length = k + 1) (f := fun r : List E × E ↦ .ret (c :: r.1, r.2)) (fun _ h ↦ fits_ret (congrArg (· + 1) h)) (fits_sumcheck k _) (Nat.le_refl _) (Nat.le_refl _)

theorem fits_queries (depth : Nat) : ∀ fuel count, Fits H R Q (fun qs : List Nat ↦ qs.length ≤ count) 0 0 (sampleQueriesAux depth fuel count)
  | 0, _ => Nat.zero_le _
  | fuel + 1, count => by
    unfold sampleQueriesAux
    split
    · exact Nat.zero_le _
    · intro c
      refine Fits.bind (m := 0) (l := 0) (f := fun rest ↦ .ret (_ ++ rest)) (fun rest h ↦ ?_) (fits_queries depth fuel _) (Nat.le_refl _) (Nat.le_refl _)
      show (_ ++ rest).length ≤ count
      rw [List.length_append, List.length_map, List.length_range]
      omega

/-- **A level that is not the last.** -/
theorem fits_level {logN lf A i : Nat} {eb : List E → E} {level next : Whir.Level} {rest : List Whir.Level} {n j : Nat} (h1 : logN - (A + level.fold) - next.fold + next.logInvRate ≤ H) (h2 : 3 * 2 ^ next.fold ≤ R) (h3 : level.queries ≤ Q)
    (hr : ∀ s : WhirState, s.alphas.length = A + level.fold → Fits H R Q (fun _ ↦ True) n j (whirLevels logN lf eb (i + 1) (next :: rest) s)) (s : WhirState) (hs : s.alphas.length = A) :
    Fits H R Q (fun _ ↦ True) (2 * level.fold + (3 + n)) (j + 1) (whirLevels logN lf eb i (level :: next :: rest) s) := by
  unfold whirLevels
  refine Fits.bind (m := 3 + n) (l := j + 1) (fun r hr1 ↦ ?_) (fits_sumcheck level.fold s.claim) (Nat.le_refl _) (by omega)
  obtain ⟨alphas, claim⟩ := r
  have hr1 : alphas.length = level.fold := hr1
  have hl : (s.alphas ++ alphas).length = A + level.fold := by rw [List.length_append, hs, hr1]
  refine ⟨⟨by omega, by show logN - (s.alphas ++ alphas).length - next.fold + next.logInvRate ≤ H; rw [hl]; exact h1, h2⟩, ?_⟩
  refine fits_on ?_
  refine Fits.bind (m := 2 + n) (l := j + 1) (fun ood _ ↦ ?_) (fits_samples _) ?_ ?_
  rotate_left
  · omega
  · omega
  refine ⟨by omega, fun v ↦ ?_⟩
  refine fits_on ?_
  refine Fits.bind (m := n) (l := j + 1) (fun _ _ ↦ ?_) fits_grind ?_ ?_
  · refine Fits.bind (m := n) (l := j + 1) (fun qs hq ↦ ?_) (fits_queries _ _ _) ?_ ?_
    rotate_left
    · omega
    · omega
    intro lam
    refine ⟨⟨Nat.succ_pos j, hq.trans h3⟩, fun rows ↦ ?_⟩
    exact hr _ hl
  all_goals omega

theorem fits_require (c : Prop) [Decidable c] : Fits H R Q (fun _ ↦ True) 0 0 (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

/-- **The last level.** -/
theorem fits_last {logN lf A i : Nat} {eb : List E → E} {level : Whir.Level} (h3 : level.queries ≤ Q) (s : WhirState) (hs : s.alphas.length = A) :
    Fits H R Q (fun _ ↦ True) (2 * level.fold + (2 ^ (logN - (A + level.fold)) + (1 + 2 * (logN - (A + level.fold))))) 1 (whirLevels logN lf eb i [level] s) := by
  unfold whirLevels
  refine Fits.bind (m := 2 ^ (logN - (A + level.fold)) + (1 + 2 * (logN - (A + level.fold)))) (l := 1) (fun r hr1 ↦ ?_) (fits_sumcheck level.fold s.claim) (Nat.le_refl _) (by omega)
  obtain ⟨alphas, claim⟩ := r
  have hr1 : alphas.length = level.fold := hr1
  have hl : (s.alphas ++ alphas).length = A + level.fold := by rw [List.length_append, hs, hr1]
  dsimp only
  rw [hl]
  refine Fits.bind (m := 1 + 2 * (logN - (A + level.fold))) (l := 1) (fun folded _ ↦ ?_) (fits_reads _) (Nat.le_refl _) (by omega)
  refine Fits.bind (m := 2 * (logN - (A + level.fold))) (l := 1) (fun _ _ ↦ ?_) fits_grind ?_ ?_
  · refine Fits.bind (m := 2 * (logN - (A + level.fold))) (l := 1) (fun qs hq ↦ ?_) (fits_queries _ _ _) ?_ ?_
    rotate_left
    · omega
    · omega
    refine ⟨⟨Nat.one_pos, hq.trans h3⟩, fun rows ↦ ?_⟩
    refine fits_on ?_
    refine Fits.bind (m := 2 * (logN - (A + level.fold))) (l := 0) (fun _ _ ↦ ?_) (fits_require _) ?_ ?_
    rotate_left
    · omega
    · omega
    refine Fits.bind (m := 0) (l := 0) (fun _ _ ↦ ?_) (fits_sumcheck _ _) ?_ ?_
    rotate_left
    · omega
    · omega
    exact fits_require _
  all_goals omega

end

attribute [local irreducible] Fits in
/-- **The opening's program at `(16, 1)`**: three levels, so three trees to open. -/
theorem opening_fits (layout : Verifier.Layout) (point slices : List E) (rest : List ClaimDesc) :
    Fits 11 50 223 (fun _ ↦ True) 64 3 (ProverAsm.Statement.Whir.openingProgram 16 1 layout point slices rest) := by
  unfold ProverAsm.Statement.Whir.openingProgram
  refine Fits.bind (Post := fun _ ↦ True) (n := 0) (j := 0) (m := 64) (l := 3) (fun tw _ ↦ ?_) ?_ (Nat.le_refl _) (Nat.le_refl _)
  · unfold verifyStackedOpening
    refine Fits.bind (m := 64) (l := 3) (fun _ _ ↦ fits_sample fun c ↦ fits_on ?_) (fits_require _) (Nat.le_refl _) (Nat.le_refl _)
    unfold verifyWhir
    rw [ProverAsm.Witness.WhirPre.ladder_eq]
    refine Fits.bind (Post := fun l ↦ l = ProverAsm.Witness.WhirPre.levels) (n := 0) (j := 0) (m := 64) (l := 3) (fun l hl ↦ ?_) (P := liftOption (some ProverAsm.Witness.WhirPre.levels)) (fits_ret rfl) (Nat.le_refl _) (Nat.le_refl _)
    subst hl
    have h2 := fun (i : Nat) (lf : Nat) (eb : List E → E) ↦ fits_last (H := 11) (R := 50) (Q := 223) (logN := 16) (lf := lf) (A := 10) (i := i) (eb := eb) (level := ⟨4, 7, 30⟩) (by decide)
    have h1 := fun (i : Nat) (lf : Nat) (eb : List E → E) ↦ fits_level (H := 11) (R := 50) (Q := 223) (logN := 16) (lf := lf) (A := 6) (i := i) (eb := eb) (level := ⟨4, 4, 56⟩) (next := ⟨4, 7, 30⟩) (rest := []) (by decide) (by decide) (by decide) (h2 (i + 1) lf eb)
    have h0 := fun (i : Nat) (lf : Nat) (eb : List E → E) ↦ fits_level (H := 11) (R := 50) (Q := 223) (logN := 16) (lf := lf) (A := 0) (i := i) (eb := eb) (level := ⟨6, 1, 223⟩) (next := ⟨4, 4, 56⟩) (rest := [⟨4, 7, 30⟩]) (by decide) (by decide) (by decide) (h1 (i + 1) lf eb)
    exact Fits.mono _ (h0 0 _ _ ⟨_, [], []⟩ rfl) (by decide) (by decide)
  · exact Fits.bind (m := 0) (l := 0) (fun _ _ ↦ fits_ret trivial) (fits_samples _) (Nat.le_refl _) (Nat.le_refl _)

#guard_axioms proveFrom_size
#guard_axioms opening_fits

end ProverAsm.Witness.OpeningCut
