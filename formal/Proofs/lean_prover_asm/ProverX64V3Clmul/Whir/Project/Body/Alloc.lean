module

public import ProverX64V3Clmul.Whir.Project.Body.Keep

/-!
# The closure of `Terms::project`: a call of `malloc`, and the run of a fill

- `HAt.alloc`: a call of `malloc` whose result is the place of block `j`: with a refusal the claim stops, by the given run; with a new block the claim goes on, and the facts about the other blocks stay.
- `FillCode.fill`: the fill of a block from the cut before its first turn, by any of the three ways into it.
- `Els.zeros`, `Els.of_zf`: elements that are zero, from `memset`'s bytes and from a fill's words.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {A B : Cut2} {new : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- The ghosts after a call whose result is ghost `j`. -/
theorem gh_res {σ : List (Nat × Sym)} {j : Nat} {u : BitVec 64 → Pt} {E : Env} {d2 : MachineData} (hg : Gh y t o b (gOf σ E)) (hj : 18 ≤ j)
    (hu : ∀ p i, 18 ≤ i → i < 93 → G y t o (u p) i = if i = j then p else G y t o b i) : Gh y t o (u (reg d2 .rax)) (gC σ [(.rax, j)] [] E d2) := fun i h1 h2 ↦ by
  rw [hu _ i h1 h2]
  unfold gC
  by_cases h : i = j
  · subst h; simp [NativeRustcX64.reg]
  · rw [ite_eq_right h, List.find?_cons_of_neg (by simpa using Ne.symm h)]
    exact hg i h1 h2

/-- **A call of `malloc`** for block `j`, from a walk's leaf. `l`: the facts about the blocks at the call. -/
theorem HAt.alloc (T : Tk x k kf ka kd y t o) (h : HAt x k A new P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i)) (hs : S.reg .rsp = some (.ptr 0 0)) {n : Nat} (hn : (reg st1.data .rdi).toNat = n) (h0 : 0 < n) (hi : B.i = i)
    {σ : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)} (hok : callC 11984 σ [(.rax, j)] A B S lim [] = true) (hg : Gh y t o b (gOf σ (A.envAt k g st.data)))
    {u : BitVec 64 → Pt} (hj : 18 ≤ j) (hu : ∀ p i, 18 ≤ i → i < 93 → G y t o (u p) i = if i = j then p else G y t o b i) {W : List Write}
    (hB : Walk.Shape { L0 with words := W } [] [] [] B) (ha : B.aliases = jobA) {l : List ((BitVec 64 × Nat) × (DataMem → Prop))} (hF : Body.Facts new l st1.data.dmem) {N : Nat}
    (hnull : ∀ g' st', HAt x k B new (fun g _ ↦ Gh y t o (u 0) g) g' st' → reg st'.data .rax = 0 → Host.refuses → Eventually (x.c.tr (new ++ x.old)) x.c.stp st')
    (hnext : ∀ p g' st', HAt x k B ((p, n) :: new) (fun g d ↦ Gh y t o (u p) g ∧ Body.Facts ((p, n) :: new) l d.dmem) g' st' → p ≠ 0 → MallocAligned n p → x.c.Go N ((p, n) :: new ++ x.old) st') :
    AllocCall x.c.rt x.c.S x.c.tb x.c.R x.c.W x.c.mc (new ++ x.old) st1 fun bs st' ↦ x.c.Go N bs st' := by
  have hroom := T.room
  refine h.malloc T.ok hm hpc (by rw [T.F]; omega) hs hn h0 hi (by rw [T.F]; exact hok)
    (P' := fun new' g d ↦ ∃ p, Got new new' p n ∧ reg d .rax = p ∧ (p = 0 → Host.refuses) ∧ Gh y t o (u p) g ∧ Body.Facts new' l d.dmem) (fun new' ↦ T.good0 hB ha fun _ _ ⟨_, _, _, _, h, _⟩ ↦ ⟨_, h⟩) (fun d2 new' hgot hrf _ _ hl ↦ ?_)
    fun new' st2 h2 ↦ ?_
  · have hgh := gh_res (d2 := d2) hg hj hu
    refine ⟨_, hgot, rfl, (fun h ↦ hrf (by rw [h])), hgh, hF.keep (fun c hc ↦ ?_) fun q hq ↦ hl q (.inr hq) id⟩
    rcases hgot with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    exacts [hc, List.mem_cons_of_mem _ hc]
  · obtain ⟨p, hgot, hp, hrf, hg2, hf2⟩ := h2.p
    rcases hgot with ⟨rfl, rfl⟩ | ⟨h1, h3, rfl⟩
    · exact go_run ((hnull _ st2 (h2.imp fun _ ↦ hg2) hp (hrf (by rw [← hp]))).monoR fun _ h ↦ .inl h)
    · exact hnext p _ st2 (h2.imp fun _ ↦ ⟨hg2, hf2⟩) h1 h3

/-- The ways into a fill of `N` elements: eight at a time, one at a time, or none. -/
@[expose] def FillAt (x : Fx) (k : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (new : List (BitVec 64 × Nat)) (Q : DataMem → Prop) (p : BitVec 64) (N : Nat) (a8 a1 aE : Cut2)
    (st : MachineState) : Prop :=
  (9 ≤ N ∧ ∃ g, HAt x k a8 new (fun g d ↦ Gh y t o b g ∧ g 110 = p ∧ (g 111).toNat = (N - 1) / 8 * 8 ∧ (g 112).toNat = (N - 1) % 8 ∧ Q d.dmem) g st) ∨
  (2 ≤ N ∧ N ≤ 8 ∧ ∃ g, HAt x k a1 new (fun g d ↦ Gh y t o b g ∧ g 110 = p ∧ (g 112).toNat = (N - 1) % 8 ∧ Q d.dmem) g st) ∨
  (N = 1 ∧ ∃ g, HAt x k aE new (fun g d ↦ Gh y t o b g ∧ g 110 = p ∧ Q d.dmem) g st)

/-- **The run of a fill** up to its last element. -/
theorem FillCode.fill {s z : Nat} {W : List Write} {a8 a1 aE : Cut2} (F : FillCode s z W a8 a1 aE) (T : Tk x k kf ka kd y t o) {p : BitVec 64} {N : Nat} (hbl : (p, s * N) ∈ new)
    (hN : N < 2 ^ 59) {Q : DataMem → Prop} (hQ : ∀ d d', Q d → (∀ q, Live x new q → ¬ InRange p (s * N) q → d'.get? q = d.get? q) → Q d') (h : FillAt x k y t o b new Q p N a8 a1 aE st) :
    Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ ∃ g', HAt x k aE new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * (N - 1)) ∧ Zs Q s z p (N - 1) d.dmem) g' st') st := by
  obtain ⟨r8, r1⟩ := F.run T hbl hN hQ
  have p0 : ∀ {a : BitVec 64}, a = p → a = p + BitVec.ofNat 64 (s * 0) := fun h ↦ by rw [h, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  rcases h with ⟨h9, g, h⟩ | ⟨h2, h8, g, h⟩ | ⟨rfl, g, h⟩
  · exact r8 ((N - 1) / 8 - 1) 0 g st (by omega) (h.imp fun h ↦ ⟨h.1, p0 h.2.1, by rw [h.2.2.1]; omega, h.2.2.2.1, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), h.2.2.2.2⟩⟩)
  · exact r1 (N - 2) 0 g st (by omega) (h.imp fun h ↦ ⟨h.1, p0 h.2.1, by rw [h.2.2.1]; omega, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), h.2.2.2⟩⟩)
  · exact .done _ ⟨g, h.imp fun h ↦ ⟨h.1, p0 h.2.1, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), h.2.2⟩⟩⟩

end

section
variable {d : DataMem} {p : BitVec 64} {N : Nat}

theorem w8_zero {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) : W8 d a 0 := fun i hi ↦ by
  rw [h i hi]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **Zero elements**, from the words. -/
theorem Els.of_zf (h : Zf p 24 3 N d) : Els d p N fun _ ↦ 0 := fun i hi l hl ↦ by
  rw [show ChunkWalk.limb (0 : E) l = 0 from by rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl]
  exact h i hi l hl

/-- **Zero elements**, from the bytes. -/
theorem Zf.of_bytes {s z : Nat} (hz : 8 * z ≤ s) (h : ∀ i < s * N, d.get? (p + BitVec.ofNat 64 i) = some 0) : Zf p s z N d := fun j hj w hw ↦
  w8_zero fun i hi ↦ by
    have : s * j + s ≤ s * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [shift_add]; exact h _ (by omega)

end

end

end ProverX64V3Clmul.Whir.Project.Body
