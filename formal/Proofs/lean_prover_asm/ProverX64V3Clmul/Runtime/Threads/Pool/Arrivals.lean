import ProverX64V3Clmul.Runtime.Threads.Pool.Joins

/-!
# A dispatch's drains, built from the workers' first arrivals (threads, step 2)

`site_feet` indexes a dispatch's drains by drain (`D`, `th`, `n`, `X`) and asks two things of them: every worker's
first arrival at `drain`'s entry after a join, in the window, is one of them (`hent`), and, at each move, the drains
entered so far lie in a finite set of at most `2^48` (the counter's room, `repl_room`). Here they are built
canonically:

- `Drains`: thread 0's drain, entered at `n0`, and for each worker `j` and moment `n < b` at which it arrives at
  `drain`'s entry for the first time after a join (`WArr`, `FirstArr`), the drain `j + n T`; `drTh`, `drN`, `drX`
  read the thread, the moment and the entry's data back;
- `drains_hent`, `drains_ge`, `drains_th`, `drains_le`: `hent`, `ha` (no worker joins before the window's start
  `a`), `hDT`, and a drain entered before `m + 1` is one of the window up to `m + 1`;
- `drainsSet`, `drains_mem`, `drainsSet_card`: the finite set; its size is at most one more than the workers' joins
  before `b - 1`, since each first arrival maps to the join before it, one to one (`firstArr_tag`: two first
  arrivals after one join are one);
- `FourJoins`, `fourJoins_of`: a worker joins at most four times in a stretch over which the entry word stays open
  (`worker_joins_le`), up to a horizon; `joins_window_le`: so at most five times before `B` when its joins there
  fall in one open stretch from `a`;
- `drains_card`: so at most `1 + 5 (T - 1) ≤ 2^48` drains for fewer than `2^32` threads.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Two first arrivals after one join are one**: the later would follow an arrival after the join. -/
theorem firstArr_tag {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 : BitVec 64} {i s n₁ n₂ : Nat}
    (h₁ : s < n₁ ∧ EntArr k r p sp cura q56 i s n₁ ∧ ∀ l, s < l → l < n₁ → ¬ EntArr k r p sp cura q56 i s l)
    (h₂ : s < n₂ ∧ EntArr k r p sp cura q56 i s n₂ ∧ ∀ l, s < l → l < n₂ → ¬ EntArr k r p sp cura q56 i s l) :
    n₁ = n₂ := by
  rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
  · exact absurd h₁.2.1 (h₂.2.2 n₁ h₁.1 h)
  · exact h
  · exact absurd h₂.2.1 (h₁.2.2 n₂ h₂.1 h)

/-- **Worker `j` arrives at `drain`'s entry at `n`**, its first arrival after a join (`FirstArr`), the loop's RSP
`sp j` and frame words `cura j`, `q56 j`. -/
def WArr (k : Nat) (r : Run (arch lib Call Spawn)) (p : BitVec 64) (sp cura q56 : Nat → BitVec 64) (j n : Nat) :
    Prop :=
  ∃ t, (r.s n).thr j = some t ∧ AtDrain k (sp j) p (view t.st ((r.s n).view (arch lib Call Spawn) j)) ∧
    FirstArr k r p (sp j) (cura j) (q56 j) j n

/-- **The dispatch's drains**: thread 0's, entered at `n0`, and each worker's first arrival at `drain`'s entry after
a join, before `b`. Drain `j + n T` is thread `j`'s, entered at `n`. -/
def Drains (k : Nat) (r : Run (arch lib Call Spawn)) (p : BitVec 64) (sp cura q56 : Nat → BitVec 64)
    (T b n0 u : Nat) : Prop :=
  u = n0 * T ∨ ∃ j n, u = j + n * T ∧ 1 ≤ j ∧ j < T ∧ n < b ∧ WArr k r p sp cura q56 j n

/-- The thread of drain `u`. -/
def drTh (T u : Nat) : Nat := u % T

/-- The moment drain `u` is entered. -/
def drN (T u : Nat) : Nat := u / T

/-- The data drain `u` is entered with: thread 0's `X0`, a worker's state on its view at its arrival. -/
noncomputable def drX (r : Run (arch lib Call Spawn)) (T : Nat) (X0 : MachineData) (u : Nat) : MachineData :=
  if drTh T u = 0 then X0 else
    ((r.s (drN T u)).thr (drTh T u)).elim X0
      fun t ↦ (view t.st ((r.s (drN T u)).view (arch lib Call Spawn) (drTh T u))).data

omit [Host] in
theorem drTh_enc {T j n : Nat} (hj : j < T) : drTh T (j + n * T) = j := by
  rw [drTh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

omit [Host] in
theorem drN_enc {T j n : Nat} (hj : j < T) : drN T (j + n * T) = n := by
  rw [drN, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

variable {k : Nat} {r : Run (arch lib Call Spawn)} {p : BitVec 64} {sp cura q56 : Nat → BitVec 64} {T b n0 : Nat}

/-- **`site_feet`'s `hent`**: a worker's first arrival at `drain`'s entry before `b` is a drain, with its data. -/
theorem drains_hent (X0 : MachineData) {j n' : Nat} {t : Thr MachineState} (hj : 1 ≤ j) (hjT : j < T) (hn : n' < b)
    (ht : (r.s n').thr j = some t) (hat : AtDrain k (sp j) p (view t.st ((r.s n').view (arch lib Call Spawn) j)))
    (har : FirstArr k r p (sp j) (cura j) (q56 j) j n') :
    ∃ u, Drains k r p sp cura q56 T b n0 u ∧ drTh T u = j ∧ drN T u = n' ∧
      drX r T X0 u = (view t.st ((r.s n').view (arch lib Call Spawn) j)).data := by
  refine ⟨j + n' * T, .inr ⟨j, n', rfl, hj, hjT, hn, t, ht, hat, har⟩, drTh_enc hjT, drN_enc hjT, ?_⟩
  have h0 : j ≠ 0 := by omega
  rw [drX, drTh_enc hjT, drN_enc hjT]
  simp only [h0, ↓reduceIte, ht, Option.elim_some]

/-- **`site_feet`'s `ha`**: a drain is entered at or after `a`, when thread 0's is and no worker joins before `a`
(before `b`). -/
theorem drains_ge {a : Nat} (hT0 : 0 < T) (ha0 : a ≤ n0)
    (hja : ∀ j s, 1 ≤ j → j < T → s < b → JoinsAt r p j s → a ≤ s) {u : Nat}
    (hu : Drains k r p sp cura q56 T b n0 u) : a ≤ drN T u := by
  rcases hu with rfl | ⟨j, n, rfl, hj, hjT, hn, -, -, -, s, hs, hjs, -⟩
  · rw [drN, Nat.mul_div_cancel _ hT0]; exact ha0
  · rw [drN_enc hjT]
    have := hja j s hj hjT (by omega) hjs
    omega

/-- **`site_feet`'s `hDT`**: a drain's thread is one of the `T`. -/
theorem drains_th (hT0 : 0 < T) {u : Nat} (hu : Drains k r p sp cura q56 T b n0 u) : drTh T u < T := by
  rcases hu with rfl | ⟨j, n, rfl, -, hjT, -⟩
  · rw [drTh, Nat.mul_mod_left]; exact hT0
  · rw [drTh_enc hjT]; exact hjT

/-- **A drain entered by `m` is one of the window up to `m + 1`.** -/
theorem drains_le {m : Nat} {u : Nat} (hu : Drains k r p sp cura q56 T b n0 u) (hm : drN T u ≤ m) :
    Drains k r p sp cura q56 T (m + 1) n0 u := by
  rcases hu with rfl | ⟨j, n, rfl, hj, hjT, -, hw⟩
  · exact .inl rfl
  · rw [drN_enc hjT] at hm
    exact .inr ⟨j, n, rfl, hj, hjT, by omega, hw⟩

open Classical in
/-- **The dispatch's drains as a finite set**. -/
noncomputable def drainsSet (k : Nat) (r : Run (arch lib Call Spawn)) (p : BitVec 64) (sp cura q56 : Nat → BitVec 64)
    (T b n0 : Nat) : Finset Nat :=
  insert (n0 * T)
    (((Finset.Ico 1 T ×ˢ Finset.range b).filter fun x ↦ WArr k r p sp cura q56 x.1 x.2).image
      fun x ↦ x.1 + x.2 * T)

open Classical in
theorem drains_mem {u : Nat} (hu : Drains k r p sp cura q56 T b n0 u) : u ∈ drainsSet k r p sp cura q56 T b n0 := by
  rcases hu with rfl | ⟨j, n, rfl, hj, hjT, hn, hw⟩
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(j, n), ?_, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    exact ⟨⟨⟨hj, hjT⟩, hn⟩, hw⟩

open Classical in
/-- **The drains are at most one more than the workers' joins before `b - 1`**: each worker's first arrival (before
`b`) maps to the join before it, and two first arrivals after one join are one (`firstArr_tag`). -/
theorem drainsSet_card {c : Nat}
    (hJ : ∀ j, 1 ≤ j → j < T → ((Finset.range (b - 1)).filter fun s ↦ JoinsAt r p j s).card ≤ c) :
    (drainsSet k r p sp cura q56 T b n0).card ≤ 1 + (T - 1) * c := by
  set A := (Finset.Ico 1 T ×ˢ Finset.range b).filter (fun x ↦ WArr k r p sp cura q56 x.1 x.2) with hA
  have hd : drainsSet k r p sp cura q56 T b n0 = insert (n0 * T) (A.image fun x ↦ x.1 + x.2 * T) := rfl
  have hmA : ∀ x ∈ A, (1 ≤ x.1 ∧ x.1 < T) ∧ x.2 < b := fun x hx ↦ by
    rw [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2⟩
  -- the join before a first arrival
  have htag : ∀ x : Nat × Nat, ∃ s, x ∈ A → s < x.2 ∧ JoinsAt r p x.1 s ∧
      EntArr k r p (sp x.1) (cura x.1) (q56 x.1) x.1 s x.2 ∧
      ∀ l, s < l → l < x.2 → ¬ EntArr k r p (sp x.1) (cura x.1) (q56 x.1) x.1 s l := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [hA, Finset.mem_filter] at hx
      obtain ⟨-, -, -, -, s, hs, h⟩ := hx
      exact ⟨s, fun _ ↦ ⟨hs, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  let tag : Nat × Nat → Nat := fun x ↦ Classical.choose (htag x)
  have tag_spec : ∀ x, x ∈ A → tag x < x.2 ∧ JoinsAt r p x.1 (tag x) ∧
      EntArr k r p (sp x.1) (cura x.1) (q56 x.1) x.1 (tag x) x.2 ∧
      ∀ l, tag x < l → l < x.2 → ¬ EntArr k r p (sp x.1) (cura x.1) (q56 x.1) x.1 (tag x) l :=
    fun x ↦ Classical.choose_spec (htag x)
  let J := (Finset.Ico 1 T).biUnion fun j ↦
    ((Finset.range (b - 1)).filter fun s ↦ JoinsAt r p j s).image fun s ↦ j + s * T
  have hAJ : A.card ≤ J.card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ x.1 + tag x * T) ?_ ?_
    · intro x hx
      have hx : x ∈ A := hx
      have hs := tag_spec x hx
      have hm := hmA x hx
      refine Finset.mem_biUnion.2 ⟨x.1, Finset.mem_Ico.2 hm.1, Finset.mem_image.2 ⟨tag x, ?_, rfl⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hs.2.1⟩
    · intro x hx y hy hxy
      have hx : x ∈ A := hx
      have hy : y ∈ A := hy
      have hxy : x.1 + tag x * T = y.1 + tag y * T := hxy
      have hmx := hmA x hx
      have hmy := hmA y hy
      have h1 : x.1 = y.1 := by
        have := congrArg (drTh T) hxy
        rwa [drTh_enc hmx.1.2, drTh_enc hmy.1.2] at this
      have h2 : tag x = tag y := by
        have := congrArg (drN T) hxy
        rwa [drN_enc hmx.1.2, drN_enc hmy.1.2] at this
      have hsx := tag_spec x hx
      have hsy := tag_spec y hy
      rw [h2, h1] at hsx
      exact Prod.ext h1 (firstArr_tag ⟨hsx.1, hsx.2.2⟩ ⟨hsy.1, hsy.2.2⟩)
  have hJc : J.card ≤ (Finset.Ico 1 T).card * c := card_biUnion_le_mul fun j hj ↦
    (Finset.card_image_le).trans (hJ j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
  rw [Nat.card_Ico] at hJc
  have hi := Finset.card_insert_le (n0 * T) (A.image fun x ↦ x.1 + x.2 * T)
  have him := Finset.card_image_le (s := A) (f := fun x ↦ x.1 + x.2 * T)
  rw [hd]
  omega

open Classical in
/-- **At most `2^48` drains**, with fewer than `2^32` threads and at most five joins of each worker before
`b - 1`. -/
theorem drains_card (hT32 : T < 2 ^ 32)
    (hJ : ∀ j, 1 ≤ j → j < T → ((Finset.range (b - 1)).filter fun s ↦ JoinsAt r p j s).card ≤ 5) :
    (drainsSet k r p sp cura q56 T b n0).card ≤ 2 ^ 48 := by
  have h := drainsSet_card (k := k) (sp := sp) (cura := cura) (q56 := q56) (n0 := n0) hJ
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have h48 : (2 : Nat) ^ 48 = 281474976710656 := by norm_num
  omega

open Classical in
/-- **Worker `j` joins at most four times in a stretch over which the entry word stays open**, for every worker and
every stretch up to the horizon `N`. -/
def FourJoins (r : Run (arch lib Call Spawn)) (p : BitVec 64) (T N : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < T → ∀ w M, M ≤ N → (∀ l, w ≤ l → l ≤ M → ¬ Closed (wordsAt (r.s l).mem p).entry) →
    ((Finset.Ico w M).filter fun s ↦ JoinsAt r p j s).card ≤ 4

/-- `FourJoins` at the horizon `0`: no stretch below it. -/
theorem fourJoins_zero : FourJoins r p T 0 := fun _ _ _ w M hM _ ↦ by
  obtain rfl : M = 0 := by omega
  rw [Finset.Ico_eq_empty (Nat.not_lt_zero w), Finset.filter_empty, Finset.card_empty]
  exact Nat.zero_le _

open Classical in
/-- **A worker joins at most five times before `B ≤ N`**, when its joins there fall in one stretch from `a` over
which the entry word stays open (`hopen`, the window's): at most four below its last join there (`FourJoins`), and
that one. -/
theorem joins_window_le {N B a j : Nat} (hF : FourJoins r p T N) (hBN : B ≤ N) (hj1 : 1 ≤ j) (hjT : j < T)
    (hopen : ∀ s, s < B → JoinsAt r p j s → a ≤ s ∧ ∀ l, a ≤ l → l ≤ s → ¬ Closed (wordsAt (r.s l).mem p).entry) :
    ((Finset.range B).filter fun s ↦ JoinsAt r p j s).card ≤ 5 := by
  set A := (Finset.range B).filter (fun s ↦ JoinsAt r p j s) with hA
  rcases A.eq_empty_or_nonempty with h | hne
  · rw [h]; exact Nat.zero_le _
  set M := A.max' hne
  have hM : M ∈ A := A.max'_mem hne
  rw [hA, Finset.mem_filter, Finset.mem_range] at hM
  obtain ⟨haM, hoM⟩ := hopen M hM.1 hM.2
  have hsub : A ⊆ insert M ((Finset.Ico a M).filter fun s ↦ JoinsAt r p j s) := fun s hs ↦ by
    have hle : s ≤ M := A.le_max' s hs
    rw [hA, Finset.mem_filter, Finset.mem_range] at hs
    rcases Nat.eq_or_lt_of_le hle with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(hopen s hs.1 hs.2).1, h⟩, hs.2⟩)
  have h4 := hF j hj1 hjT a M (by omega) hoM
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
  (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
  (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)}
  {p : BitVec 64} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8)
  (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T : Nat}
  (sp cura q56 cv : Nat → BitVec 64) {N : Nat}
  (hW : ∀ i, 1 ≤ i → i < T → WorkerHyp k r p (sp i) (cura i) (q56 i) (cv i) T i N)
  (hx0 : ∀ i, 1 ≤ i → i < T →
    Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k r p (sp i) (cura i) (q56 i) i → XAt r i (cura i) (cv i) 0)

include hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hW hx0 in
/-- **`FourJoins` up to the horizon `N`** (`worker_joins_le`), where the pool's invariant holds and no worker stands
at a stop entry up to `N`. -/
theorem fourJoins_of (hpark : ∀ i, 1 ≤ i → i < T → ParkBack k r p (sp i) (cura i) (q56 i) (cv i) T i N)
    (hgen : GenSite r p) (hpool : ∀ m' ≤ N, PoolAt r p T m') (hN : NoStopBefore r T (N + 1)) :
    FourJoins r p T N := fun j hj1 hjT _ M hMN hopen ↦
  worker_joins_le hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX sp cura q56 cv hW hx0 hpark hgen hj1 hjT hopen
    (fun m' h ↦ hpool m' (by omega)) (fun m' h ↦ hN m' (by omega) j hj1 hjT) (fun m' h ↦ hN m' (by omega)) hMN

end

end ProverAsm.Threads.Pool
