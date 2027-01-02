module

public import ProverX64V3Clmul.Whir.FillStrips.SortRun

/-!
# The sparse transform's first pass: equal blocks are removed

`F` is the sorted words of `blocks`. After `q` of them, the first `r` words of the block are the distinct ones (`Lq`, the model's `dedupSorted`), and the words from `q` on are still `F`'s.

- `Lq`, `Lq_succ`, `Lq_last`: that list, and one more word. `DM`: what memory holds.
- `distinct`: **from the sorted blocks to the distinct ones**, and to the next part of the step (`AtU`): the search for the first equal pair (`e1`), then two words at a turn (`e4loop`).
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw)
open ProverAsm.Model.Whir.Induce (dedupSorted)

@[expose] public section

/-- **The distinct words among the first `q`.** -/
def Lq (F : Nat → BitVec 64) (q : Nat) : List Nat := dedupSorted ((List.range q).map fun j ↦ (F j).toNat)

/-- **What memory holds** after `q` words, `r` of them kept. -/
structure DM (A : FillAt) (D : FillData) (c : Claim) (b1 b3 : BitVec 64 × Nat) (w : Nat) (T : Array E) (F : Nat → BitVec 64) (r q : Nat) (d : DataMem) : Prop extends Mm A D c b1 w T d where
  len : (Lq F q).length = r
  ks : ∀ j < r, W3 b3 d j (BitVec.ofNat 64 ((Lq F q).getD j 0))
  rest : ∀ j, q ≤ j → j < cnt' D w → W3 b3 d j (F j)

/-- The ghosts of the loop over the other words. -/
structure E4 (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w r q p : Nat) (g : Nat → BitVec 64) : Prop extends Bk D c b1 b2 b3 w g where
  g60 : g 60 = BitVec.ofNat 64 q
  g61 : g 61 = BitVec.ofNat 64 r
  g57 : g 57 = b3.1 + BitVec.ofNat 64 (8 * (r - 1))
  g59 : g 59 = b3.1 + BitVec.ofNat 64 (8 * p)
  g66 : g 66 = BitVec.ofNat 64 (cnt' D w)

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d d' : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s i r q : Nat} {g : Nat → BitVec 64} {T : Array E}
  {F : Nat → BitVec 64}

theorem dedup_snoc (x : Nat) : ∀ (l : List Nat) (h : l ≠ []), dedupSorted (l ++ [x]) = (if l.getLast h = x then dedupSorted l else dedupSorted l ++ [x]) ∧
    (dedupSorted l).getLast? = some (l.getLast h)
  | [a], _ => by
    refine ⟨?_, rfl⟩
    show (if a = x then _ else _) = _
    by_cases e : a = x <;> simp [e, dedupSorted]
  | a :: b' :: l, _ => by
    obtain ⟨h1, h2⟩ := dedup_snoc x (b' :: l) (by simp)
    have e : (a :: b' :: l).getLast (by simp) = (b' :: l).getLast (by simp) := by simp
    have e1 : dedupSorted ((a :: b' :: l) ++ [x]) = if a = b' then dedupSorted ((b' :: l) ++ [x]) else a :: dedupSorted ((b' :: l) ++ [x]) := by
      show dedupSorted (a :: b' :: (l ++ [x])) = _; rw [dedupSorted]; rfl
    have e2 : dedupSorted (a :: b' :: l) = if a = b' then dedupSorted (b' :: l) else a :: dedupSorted (b' :: l) := by rw [dedupSorted]
    rw [e1, e2, e, h1]
    by_cases e3 : a = b'
    · simp only [e3, ite_true]; exact ⟨trivial, h2⟩
    · simp only [e3, ite_false]
      refine ⟨by split <;> simp, ?_⟩
      cases h3 : dedupSorted (b' :: l) with
      | nil => rw [h3] at h2; cases h2
      | cons y ys => rw [h3] at h2; rw [List.getLast?_cons_cons]; exact h2

/-- **One more word.** -/
theorem Lq_succ (hq : 1 ≤ q) : Lq F (q + 1) = if F (q - 1) = F q then Lq F q else Lq F q ++ [(F q).toNat] := by
  have hne : (List.range q).map (fun j ↦ (F j).toNat) ≠ [] := by simp; omega
  have hl : ((List.range q).map fun j ↦ (F j).toNat).getLast hne = (F (q - 1)).toNat := by simp [List.getLast_eq_getElem]
  unfold Lq
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, (dedup_snoc _ _ hne).1, hl]
  by_cases e : F (q - 1) = F q
  · rw [ite_eq_left e, ite_eq_left (by rw [e])]
  · rw [ite_eq_right e, ite_eq_right fun h ↦ e (BitVec.eq_of_toNat_eq h)]

/-- **The last word kept** is the last one seen. -/
theorem Lq_last (hq : 1 ≤ q) : 1 ≤ (Lq F q).length ∧ (Lq F q).getD ((Lq F q).length - 1) 0 = (F (q - 1)).toNat := by
  have hne : (List.range q).map (fun j ↦ (F j).toNat) ≠ [] := by simp; omega
  have hl : ((List.range q).map fun j ↦ (F j).toNat).getLast hne = (F (q - 1)).toNat := by simp [List.getLast_eq_getElem]
  have h := (dedup_snoc 0 _ hne).2
  rw [hl] at h
  have h1 : 1 ≤ (Lq F q).length := by
    unfold Lq
    cases h3 : dedupSorted ((List.range q).map fun j ↦ (F j).toNat) with
    | nil => rw [h3] at h; cases h
    | cons y ys => simp
  refine ⟨h1, ?_⟩
  rw [List.getLast?_eq_getElem?] at h
  rw [List.getD_eq_getElem?_getD]
  exact congrArg (·.getD 0) h

theorem Lq_le : ∀ q, (Lq F q).length ≤ q
  | 0 => Nat.le_refl _
  | 1 => Nat.le_refl _
  | q + 2 => by
    have := Lq_le (q + 1)
    rw [Lq_succ (by omega)]; split
    · omega
    · rw [List.length_append]; simp; omega

theorem DM.last (h : DM A D c b1 b3 w T F r q d) (hq : 1 ≤ q) : 1 ≤ r ∧ r ≤ q ∧ W3 b3 d (r - 1) (F (q - 1)) := by
  obtain ⟨h1, h2⟩ := Lq_last (F := F) hq
  have h3 := Lq_le (F := F) q
  have h4 := h.len
  refine ⟨by omega, by omega, ?_⟩
  have := h.ks (r - 1) (by omega)
  rw [← h4, h2, ChunkWalk.ofNat_toNat] at this
  rwa [← h4]

/-- The next word is equal to the last one. -/
theorem DM.skip (h : DM A D c b1 b3 w T F r q d) (hq : 1 ≤ q) (e : F (q - 1) = F q) : DM A D c b1 b3 w T F r (q + 1) d := by
  have hl : Lq F (q + 1) = Lq F q := by rw [Lq_succ hq, ite_eq_left e]
  exact ⟨h.toMm, by rw [hl]; exact h.len, by rw [hl]; exact h.ks, fun j h1 h2 ↦ h.rest j (by omega) h2⟩

/-- **The next word is another one**, and is stored after the words kept. -/
theorem DM.app (h : DM A D c b1 b3 w T F r q d) (hq : 1 ≤ q) (hN : q < cnt' D w) (e : ¬ F (q - 1) = F q) (hM : Mm A D c b1 w T d') (h1 : W3 b3 d' r (F q))
    (h2 : ∀ j < cnt' D w, j ≠ r → ∀ x, W3 b3 d j x → W3 b3 d' j x) : DM A D c b1 b3 w T F (r + 1) (q + 1) d' := by
  have hl : Lq F (q + 1) = Lq F q ++ [(F q).toNat] := by rw [Lq_succ hq, ite_eq_right e]
  have hr := h.last hq
  have hlen := h.len
  refine ⟨hM, by rw [hl, List.length_append, h.len]; rfl, fun j hj ↦ ?_, fun j h3 h4 ↦ h2 j h4 (by omega) _ (h.rest j (by omega) h4)⟩
  rw [hl, List.getD_eq_getElem?_getD]
  by_cases e1 : j = r
  · subst e1
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simpa [ChunkWalk.ofNat_toNat] using h1
  · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact h2 j (by omega) e1 _ (h.ks j (by omega))

/-- Words that stay. -/
theorem DM.of (h : DM A D c b1 b3 w T F r q d) (hq : q ≤ cnt' D w) (hM : Mm A D c b1 w T d') (h2 : ∀ j < cnt' D w, ∀ x, W3 b3 d j x → W3 b3 d' j x) : DM A D c b1 b3 w T F r q d' :=
  have := Lq_le (F := F) q
  have := h.len
  ⟨hM, h.len, fun j hj ↦ h2 j (by omega) _ (h.ks j hj), fun j h3 h4 ↦ h2 j h4 _ (h.rest j h3 h4)⟩

section
variable [Host] {k : Nat} {st st' : MachineState} {env : Env}

theorem DM.keep0 (h : Hd A D c m S b1 b2 b3 w d) {d0 : DataMem} (hM : DM A D c b1 b3 w T F r q d0) (hq : q ≤ cnt' D w)
    (hk : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) : DM A D c b1 b3 w T F r q d' :=
  hM.of hq (hM.toMm.keep0 h hk) fun _ hj _ hx ↦ w30 h hk hj hx

/-- A word that an edge loads from any region of `blocks`. -/
theorem ldR {X : Cut2} {R o l N : Nat} {a : BitVec 64} (hr : (X.envAt k g st.data).regions[R]? = some (a, N)) (ha : a = b3.1 + BitVec.ofNat 64 (8 * o)) {x : BitVec 64}
    (hW : W3 b3 st.data.dmem (o + l) x) : (Sym.load R (8 * l) 8).eval (X.envAt k g st.data) = x :=
  load_word (by rw [Env.base_eq hr, ha, add_ofNat_add]; congr 2; omega) hW

/-- Two words are equal as their values are. -/
theorem same_eval {s s' : Sym} {x y : BitVec 64} (h : s.eval env = x) (h' : s'.eval env = y) : (eqS s s').eval env = decide (x = y) := by rw [ev_eq, h, h']

section
variable {tr : MachineState → (MachineState → Prop) → Prop} (C0 : Ctx (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)) (Gj A D) code k tr)
  (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) (hF : Pm D w s F) (hO : Ord F (cnt' D w))
include C0 h hs

include hF hO in
/-- **All words are seen**: an edge to the test of half the window, and the step from there. -/
theorem goU0 {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + 1920))
    {lim : List (Nat × Nat × Nat)} {rS : Sym} (hck : edge (L (pd b)) [(62, rS)] X (cU0 s (pd b)) SS lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hB : Bk D c b1 b2 b3 w g) (er : rS.eval (X.envAt k g st.data) = BitVec.ofNat 64 r)
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → DM A D c b1 b3 w T F r (cnt' D w) st'.data.dmem) :
    Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st' := by
  have sU : Shape (L (pd b)) [] [] (cU0 s (pd b)) := sCut
  refine Exists.elim (C0.to (own := []) (P' := fun g d ↦ (Bk D c b1 b2 b3 w g ∧ g 62 = BitVec.ofNat 64 r) ∧ DM A D c b1 b3 w T F r (cnt' D w) d) hA sX hoX sU hm hpc hck hlim (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    fun hk ↦ ⟨⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, er⟩, mem hk⟩) fun g1 h1 ↦ ?_
  obtain ⟨⟨hB, q62⟩, hM⟩ := h1.p.p
  have eb : Lq F (cnt' D w) = bls D w s := by unfold Lq bls; rw [sorted_eq h hF hO]
  have hr : (bls D w s).length = r := by rw [← eb]; exact hM.len
  obtain ⟨c1, c2⟩ := half_window (env := (cU0 s (pd b)).envAt k g1 st'.data) hs (h.bls hs).2.2 (x := v 62) (q62.trans (by rw [hr]))
  refine C0.run sU h1 (by simp) noOwn (kU0 b s hs) trivial ⟨⟨trivial, fun ⟨a1, _⟩ SS st2 hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, _⟩ SS st2 hm hck hpc ↦ ?_⟩, trivial⟩
  · refine .done _ (.inl ⟨of_decide_eq_true (c1.symm.trans a1), C0.to (own := []) h1 sU noOwn (show Shape (L (pd b)) [] [] (cU s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hB.of fun _ _ ↦ rfl, q62.trans (by rw [hr])⟩, hM.toMm.keep0 h hk, fun j hj ↦ ?_⟩⟩)
    have := Lq_le (F := F) (cnt' D w)
    have h3 := hM.ks j (by omega)
    rw [eb] at h3 this
    exact w30 h hk (by omega) h3
  · have := of_decide_eq_false (c1.symm.trans a1)
    exact .done _ (.inr ⟨by omega, C0.to (own := []) h1 sU noOwn (show Shape (L (pd b)) [] [] (cD s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hB.of fun _ _ ↦ rfl, hM.toMm.keep0 h hk⟩⟩)

omit C0 hs in
theorem E4.regs {p : Nat} (hE : E4 D c b1 b2 b3 w r q p g) (h1 : 1 ≤ r) (h2 : r < p) (h3 : p < cnt' D w) :
    OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) [(57, 8 * 2), (59, 8)] g := by
  have z3 := h.z3
  have N3 := (h.sg.blk b3 (by simp)).1
  refine own2 (reg3 h hE.g57 (by decide) (by omega)) ?_ ?_
  · rw [hE.g59]; exact blkReg (by simp) N3 (by decide) (by omega)
  · rw [hE.g57, hE.g59]; unfold Apart; rw [toNat_off N3 (by omega), toNat_off N3 (by omega)]; omega

omit C0 h hs in
/-- The places of the loop's cuts: the word after those kept, and the next one. -/
theorem E4.al {X : Cut2} {p : Nat} {m' : MachineData} (sX : Shape (L (pd b)) [] [(57, 8 * 2), (59, 8)] X) (hE : E4 D c b1 b2 b3 w r q p g) (h1 : 1 ≤ r) {o : Int}
    (e : b3.1 + BitVec.ofNat 64 (8 * q) = b3.1 + BitVec.ofNat 64 (8 * p) + BitVec.ofInt 64 o) :
    ∀ x ∈ [(w52 (.var 61), 22, (8 : Int)), (w52 (.var 60), 23, o)], x.1.eval (X.envAt k g m') = (X.envAt k g m').base x.2.1 + BitVec.ofInt 64 x.2.2 := by
  have r22 : (X.envAt k g m').regions[22]? = some (g 57, 8 * 2) := sX.own_get (i := 0) rfl g
  have r23 : (X.envAt k g m').regions[23]? = some (g 59, 8) := sX.own_get (i := 1) rfl g
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [Env.base_eq r22, hE.g57]
    refine (word_eval (env := X.envAt k g m') (s := v 61) hE.g52 hE.g61).trans ?_
    show _ = b3.1 + BitVec.ofNat 64 (8 * (r - 1)) + BitVec.ofNat 64 8
    rw [add_ofNat_add]; congr 2; omega
  · rw [Env.base_eq r23, hE.g59]
    exact (word_eval (env := X.envAt k g m') (s := v 60) hE.g52 hE.g60).trans e

/-- **The other words, two at a turn.** -/
theorem e4loop (hF : Pm D w s F) (hO : Ord F (cnt' D w)) : ∀ n q r g st, q + 2 * (n + 1) = cnt' D w → 1 ≤ q → r < q →
    AT2 A D c m S k b b1 b2 b3 d (cE4 s (pd b)) (fun g d ↦ E4 D c b1 b2 b3 w r q q g ∧ DM A D c b1 b3 w T F r q d) g st → Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  have s4 : Shape (L (pd b)) [] [(57, 8 * 2), (59, 8)] (cE4 s (pd b)) := sCut
  intro n
  induction n with
  | zero | succ n ih =>
    intro q r g st hq hq1 hrq hA
    obtain ⟨hE, hM⟩ := hA.p.p
    obtain ⟨r1, r2, hW⟩ := hM.last hq1
    have hOw := hE.regs h r1 hrq (by omega)
    have r22 : ((cE4 s (pd b)).regions g)[22]? = some (g 57, 8 * 2) := s4.own_get (i := 0) rfl g
    have r23 : ((cE4 s (pd b)).regions g)[23]? = some (g 59, 8) := s4.own_get (i := 1) rfl g
    have l0 : ld0.eval ((cE4 s (pd b)).envAt k g st.data) = F (q - 1) := ldR (o := r - 1) (l := 0) r22 hE.g57 hW
    have l1 : (Sym.load 23 0 8).eval ((cE4 s (pd b)).envAt k g st.data) = F q := ldR (o := q) (l := 0) r23 hE.g59 (hM.rest q (Nat.le_refl _) (by omega))
    have cs : (SBool.not sameE4).eval ((cE4 s (pd b)).envAt k g st.data) = !decide (F q = F (q - 1)) := congrArg (!·) (same_eval l1 l0)
    have e59 : (pl (v 59) 8).eval ((cE4 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (q + 1)) := pl_eval (x := v 59) hE.g59
    have e57 : (pl (v 57) 8).eval ((cE4 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (r + 1 - 1)) := Eq.trans (pl_eval (x := v 57) hE.g57) (by congr 2; omega)
    have e61 : (lp (v 61) 1).eval ((cE4 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (r + 1) := add_eval (env := (cE4 s (pd b)).envAt k g st.data) (s := v 61) hE.g61 rfl
    -- the second word of the turn
    suffices ∀ e r g st, r ≤ q → 1 ≤ r → AT2 A D c m S k b b1 b2 b3 d (cE5 e s (pd b)) (fun g d ↦ E4 D c b1 b2 b3 w r q (q + 1) g ∧ DM A D c b1 b3 w T F r (q + 1) d) g st →
        Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st by
      have al5 : b3.1 + BitVec.ofNat 64 (8 * q) = b3.1 + BitVec.ofNat 64 (8 * (q + 1)) + BitVec.ofInt 64 (-8) := by
        rw [show 8 * (q + 1) = 8 * q + 8 by omega, BitVec.ofNat_add, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 from rfl]; bv_omega
      have s5 : ∀ e, Shape (L (pd b)) [] [(57, 8 * 2), (59, 8)] (cE5 e s (pd b)) := fun e ↦ sCut
      refine C0.run s4 hA (by simp) hOw (kE4 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
      · have c1 : F q = F (q - 1) := by simpa using cs.symm.trans c1
        have hE' : E4 D c b1 b2 b3 w r q (q + 1) (gOf [(59, pl (v 59) 8)] ((cE4 s (pd b)).envAt k g st.data)) :=
          ⟨hE.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, hE.g60, hE.g61, hE.g57, e59, hE.g66⟩
        exact Exists.elim (C0.to hA s4 hOw (s5 true) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (hE'.regs h r1 (by omega) (by omega)) (hE'.al (s5 true) r1 al5) (fun _ hq ↦ by cases hq)
          fun hk ↦ ⟨hE', (hM.keep0 h (by omega) hk).skip hq1 c1.symm⟩) fun g' h' ↦ this true r g' st' r2 r1 h'
      · have c1 : ¬ F q = F (q - 1) := by simpa using cs.symm.trans c1
        obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
        have hE' : E4 D c b1 b2 b3 w (r + 1) q (q + 1) (gOf [(61, lp (v 61) 1), (57, pl (v 57) 8), (59, pl (v 59) 8)] ((cE4 s (pd b)).envAt k g st.data)) :=
          ⟨hE.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, hE.g60, e61, e57, e59, hE.g66⟩
        refine Exists.elim (C0.to hA s4 hOw (s5 false) hm hpc t1 (limOk r22 (Nat.le_refl _)) (by simp) (hE'.regs h (by omega) (by omega) (by omega)) (hE'.al (s5 false) (by omega) al5) (fun _ hq ↦ by cases hq)
          fun hk ↦ ⟨hE', ?_⟩) fun g' h' ↦ this false (r + 1) g' st' (by omega) (by omega) h'
        obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h s4 hE.g57 (by omega) (a := 1) (e := 1) (Nat.le_refl _) hm t2 hk
        have w20 := w2 0 (by decide)
        rw [show r - 1 + 1 + 0 = r by omega] at w20
        exact hM.app hq1 (by omega) (fun e ↦ c1 e.symm) (w1 hM.toMm) (by rw [← l1]; exact w20) fun j hj hne x hx ↦ w3 j hj (by omega) x hx
    clear! r g st
    intro e r g st hrq r1 hA
    obtain ⟨hE, hM⟩ := hA.p.p
    obtain ⟨-, -, hW⟩ := hM.last (by omega)
    rw [Nat.add_sub_cancel] at hW
    have s5 : Shape (L (pd b)) [] [(57, 8 * 2), (59, 8)] (cE5 e s (pd b)) := sCut
    have hOw := hE.regs h r1 (by omega) (by omega)
    have r22 : ((cE5 e s (pd b)).regions g)[22]? = some (g 57, 8 * 2) := s5.own_get (i := 0) rfl g
    have r23 : ((cE5 e s (pd b)).regions g)[23]? = some (g 59, 8) := s5.own_get (i := 1) rfl g
    have l0 : ld0.eval ((cE5 e s (pd b)).envAt k g st.data) = F q := ldR (o := r - 1) (l := 0) r22 hE.g57 hW
    have l1 : (Sym.load 23 0 8).eval ((cE5 e s (pd b)).envAt k g st.data) = F (q + 1) := ldR (o := q + 1) (l := 0) r23 hE.g59 (hM.rest (q + 1) (Nat.le_refl _) (by omega))
    have cs : sameE4.eval ((cE5 e s (pd b)).envAt k g st.data) = decide (F (q + 1) = F q) := same_eval l1 l0
    have e60 : (pl (v 60) 2).eval ((cE5 e s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q + 2) := Eq.trans (add_eval (env := (cE5 e s (pd b)).envAt k g st.data) (s := .lit 2) (s' := v 60) rfl hE.g60) (by rw [Nat.add_comm])
    have cl : lastE.eval ((cE5 e s (pd b)).envAt k g st.data) = decide (cnt' D w = q + 2) := eq_eval (env := (cE5 e s (pd b)).envAt k g st.data) (s := v 66) hE.g66 e60 (by omega) (by omega)
    have e59 : (pl (v 59) 8).eval ((cE5 e s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (q + 2)) := pl_eval (x := v 59) hE.g59
    have e57 : (pl (v 57) 8).eval ((cE5 e s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (r + 1 - 1)) := Eq.trans (pl_eval (x := v 57) hE.g57) (by congr 2; omega)
    have e61 : (lp (v 61) 1).eval ((cE5 e s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (r + 1) := add_eval (env := (cE5 e s (pd b)).envAt k g st.data) (s := v 61) hE.g61 rfl
    have lo := limOk (o := 8) r22 (show 16 ≤ 8 * 2 from Nat.le_refl _)
    have app : ¬ F (q + 1) = F q → ∀ (SS : SState) (st' : MachineState), Match ((cE5 e s (pd b)).envAt k g st.data) SS st'.data → keepX SS = true →
        (∀ q, ¬ scratch m S q → ¬ InLim ((cE5 e s (pd b)).envAt k g st.data) keepE q → st'.data.dmem.get? q = st.data.dmem.get? q) → DM A D c b1 b3 w T F (r + 1) (q + 2) st'.data.dmem := fun c1 SS st' hm t2 hk ↦ by
      obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h s5 hE.g57 (by omega) (a := 1) (e := 1) (Nat.le_refl _) hm t2 hk
      have w20 := w2 0 (by decide)
      rw [show r - 1 + 1 + 0 = r by omega] at w20
      exact hM.app (by omega) (by omega) (fun e ↦ c1 e.symm) (w1 hM.toMm) (by rw [← l1]; exact w20) fun j hj hne x hx ↦ w3 j hj (by omega) x hx
    refine C0.run s5 hA (by simp) hOw (kE5 b e s hs) trivial ⟨⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩,
      ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;> have a1 := cl.symm.trans a1 <;> have a2 := cs.symm.trans a2
    · have a1 := of_decide_eq_true a1
      have a2 := of_decide_eq_true a2
      exact goU0 (r := r) C0 h hs hF hO hA s5 hOw hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hE.toBk hE.g61 fun hk ↦ by
        rw [a1]; exact (hM.keep0 h (by omega) hk).skip (by omega) a2.symm
    · have a1 := of_decide_eq_false a1
      have a2 := of_decide_eq_true a2
      first
      | (exfalso; omega)
      | have hE' : E4 D c b1 b2 b3 w r (q + 2) (q + 2) (gOf [(60, pl (v 60) 2), (59, pl (v 59) 8)] ((cE5 e s (pd b)).envAt k g st.data)) :=
          ⟨hE.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, e60, hE.g61, hE.g57, e59, hE.g66⟩
        exact Exists.elim (C0.to hA s5 hOw s4 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (hE'.regs h r1 (by omega) (by omega)) (hE'.al s4 r1 (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq)
          fun hk ↦ ⟨hE', (hM.keep0 h (by omega) hk).skip (by omega) a2.symm⟩) fun g' h' ↦ ih (q + 2) r g' st' (by omega) (by omega) (by omega) h'
    · have a1 := of_decide_eq_true a1
      have a2 := of_decide_eq_false a2
      obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
      exact goU0 (r := r + 1) C0 h hs hF hO hA s5 hOw hm hpc t1 lo hE.toBk e61 fun hk ↦ by rw [a1]; exact app a2 SS st' hm t2 hk
    · have a1 := of_decide_eq_false a1
      have a2 := of_decide_eq_false a2
      first
      | (exfalso; omega)
      | obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
        have hE' : E4 D c b1 b2 b3 w (r + 1) (q + 2) (q + 2) (gOf [(60, pl (v 60) 2), (59, pl (v 59) 8), (61, lp (v 61) 1), (57, pl (v 57) 8)] ((cE5 e s (pd b)).envAt k g st.data)) :=
          ⟨hE.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, e60, e61, e57, e59, hE.g66⟩
        exact Exists.elim (C0.to hA s5 hOw s4 hm hpc t1 lo (by simp) (hE'.regs h (by omega) (by omega) (by omega)) (hE'.al s4 (by omega) (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq)
          fun hk ↦ ⟨hE', app a2 SS st' hm t2 hk⟩) fun g' h' ↦ ih (q + 2) (r + 1) g' st' (by omega) (by omega) (by omega) h'

omit h hs in
/-- **To the loop over the other words**, `q` of them done and `r` kept. -/
theorem goE4 (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st)
    (sX : Shape (L (pd b)) rxA ownA X) (hF : Pm D w s F) (hO : Ord F (cnt' D w))
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + 1935))
    {lim : List (Nat × Nat × Nat)} {qS rS : Sym} (hck : edge (L (pd b)) (toE4 qS rS) X (cE4 s (pd b)) SS lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hB : Bk D c b1 b2 b3 w g) (g65 : g 65 = BitVec.ofNat 64 (cnt' D w - 1)) (er : rS.eval (X.envAt k g st.data) = BitVec.ofNat 64 r) (eq : qS.eval (X.envAt k g st.data) = BitVec.ofNat 64 q)
    (h1 : 1 ≤ r) (h2 : r < q) (h3 : q + 2 ≤ cnt' D w) (h4 : (cnt' D w - q) % 2 = 0)
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → DM A D c b1 b3 w T F r q st'.data.dmem) :
    Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st' := by
  have hn := h.cnt.2.2.1
  have s4 : Shape (L (pd b)) [] [(57, 8 * 2), (59, 8)] (cE4 s (pd b)) := sCut
  have hE : E4 D c b1 b2 b3 w r q q (gOf (toE4 qS rS) (X.envAt k g st.data)) :=
    ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, eq, er, word_eval (j := 52) hB.g52 (sub_eval er (y := 1) rfl (by omega) h1), word_eval (j := 52) hB.g52 eq,
      Eq.trans (add_eval (env := X.envAt k g st.data) (s := v 65) g65 (s' := .lit 1) (y := 1) rfl) (by congr 1; omega)⟩
  exact Exists.elim (C0.to hA sX hoX s4 hm hpc hck hlim (by simp) (hE.regs h h1 h2 (by omega)) (hE.al s4 h1 (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hE, mem hk⟩) fun g' h' ↦
    e4loop C0 h hs hF hO ((cnt' D w - q) / 2 - 1) q r g' st' (by omega) (by omega) h2 h'

/-- The ghosts of the search for the first equal pair, at word `i`. -/
@[expose] def E1 (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w i : Nat) (g : Nat → BitVec 64) : Prop :=
  Bk D c b1 b2 b3 w g ∧ g 65 = BitVec.ofNat 64 (cnt' D w - 1) ∧ g 60 = BitVec.ofNat 64 i ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * i)

/-- **After the first equal pair**, where an odd number of words is left. -/
theorem e3 (hF : Pm D w s F) (hO : Ord F (cnt' D w)) (hi : i + 3 ≤ cnt' D w) (hp : (cnt' D w - i) % 2 = 1)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cE3 s (pd b)) (fun g d ↦ (E1 D c b1 b2 b3 w i g ∧ g 61 = BitVec.ofNat 64 (i + 1)) ∧ DM A D c b1 b3 w T F (i + 1) (i + 2) d) g st) :
    Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  obtain ⟨⟨⟨hB, g65, g60, g57⟩, g61⟩, hM⟩ := hA.p.p
  obtain ⟨-, -, hW⟩ := hM.last (by omega)
  have s3 : Shape (L (pd b)) [] [(57, 8 * 3)] (cE3 s (pd b)) := sCut
  have hOw := own3 h (n := 3) g57 (by decide) hi
  have r22 : ((cE3 s (pd b)).regions g)[22]? = some (g 57, 8 * 3) := s3.own_get (i := 0) rfl g
  let env := (cE3 s (pd b)).envAt k g st.data
  have l0 : ld0.eval env = F (i + 1) := ldR (o := i) (l := 0) r22 g57 hW
  have l2 : (Sym.load 22 16 8).eval env = F (i + 2) := ldR (o := i) (l := 2) r22 g57 (hM.rest (i + 2) (Nat.le_refl _) (by omega))
  have cs : sameE3.eval env = decide (F (i + 2) = F (i + 1)) := same_eval l2 l0
  have cm : moreE2.eval env = !decide (cnt' D w = i + 3) := by
    have e1 : (addS (v 65) (.lit (2 ^ 64 - 2))).eval env = BitVec.ofNat 64 (cnt' D w - 3) := by
      show BinOp.apply .add .W64 (g 65) (BitVec.ofNat 64 (2 ^ 64 - 2)) = _
      rw [add64, g65, show cnt' D w - 1 = (cnt' D w - 3) + 2 by omega, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 (2 ^ 64 - 2) = 0 by decide]; exact BitVec.add_zero _
    exact congrArg (!·) ((eq_eval (env := env) e1 (s' := v 60) g60 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega)))
  have e3 : (pl (v 61) 2).eval env = BitVec.ofNat 64 (i + 3) := Eq.trans (add_eval (env := env) (s := .lit 2) (s' := v 61) rfl g61) (by rw [show 2 + (i + 1) = i + 3 by omega])
  have e2 : (lp (v 61) 1).eval env = BitVec.ofNat 64 (i + 1 + 1) := add_eval (env := env) (s := v 61) g61 rfl
  have lo := limOk (o := 8) r22 (show 16 ≤ 8 * 3 by decide)
  have app : ¬ F (i + 2) = F (i + 1) → ∀ (SS : SState) (st' : MachineState), Match env SS st'.data → stores 22 1 1 (fun _ ↦ .load 22 16 8) SS = true →
      (∀ q, ¬ scratch m S q → ¬ InLim env [(22, 8, 16)] q → st'.data.dmem.get? q = st.data.dmem.get? q) → DM A D c b1 b3 w T F (i + 1 + 1) (i + 3) st'.data.dmem := fun c1 SS st' hm t2 hk ↦ by
    obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h s3 g57 hi (a := 1) (e := 1) (by decide) hm t2 hk
    have w20 := w2 0 (by decide)
    exact hM.app (by omega) (by omega) (fun e ↦ c1 e.symm) (w1 hM.toMm) (by rw [← l2]; exact w20) fun j hj hne x hx ↦ w3 j hj (by omega) x hx
  refine C0.run s3 hA (by simp) hOw (kE3 b s hs) trivial ⟨⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩,
    ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;> have a1 := cm.symm.trans a1 <;> have a2 := cs.symm.trans a2
  · have a1 : ¬ cnt' D w = i + 3 := by simpa using a1
    have a2 := of_decide_eq_true a2
    exact goE4 (q := i + 3) (r := i + 1) C0 h hs hA s3 hF hO hOw hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hB g65 g61 e3 (by omega) (by omega) (by omega) (by omega) fun hk ↦
      (hM.keep0 h (by omega) hk).skip (by omega) a2.symm
  · have a1 : cnt' D w = i + 3 := by simpa using a1
    have a2 := of_decide_eq_true a2
    exact goU0 (r := i + 1) C0 h hs hF hO hA s3 hOw hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hB g61 fun hk ↦ by rw [a1]; exact (hM.keep0 h (by omega) hk).skip (by omega) a2.symm
  · have a1 : ¬ cnt' D w = i + 3 := by simpa using a1
    have a2 := of_decide_eq_false a2
    obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
    exact goE4 (q := i + 3) (r := i + 1 + 1) C0 h hs hA s3 hF hO hOw hm hpc t1 lo hB g65 e2 e3 (by omega) (by omega) (by omega) (by omega) fun hk ↦ app a2 SS st' hm t2 hk
  · have a1 : cnt' D w = i + 3 := by simpa using a1
    have a2 := of_decide_eq_false a2
    obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
    exact goU0 (r := i + 1 + 1) C0 h hs hF hO hA s3 hOw hm hpc t1 lo hB e2 fun hk ↦ by rw [a1]; exact app a2 SS st' hm t2 hk

omit C0 h hs in
/-- The parity of the words left. -/
theorem parE_eval {n : Nat} (g60 : env.vars 60 = BitVec.ofNat 64 i) (g65 : env.vars 65 = BitVec.ofNat 64 (n - 1)) (h1 : i + 2 ≤ n) (h2 : n < 2 ^ 64) : parE.eval env = decide ((n - i) % 2 = 0) := by
  refine Eq.trans (par (s := .bin .sub .W32 (.un .trunc .W32 (v 60)) (v 65)) rfl) (decide_eq_decide.mpr ?_)
  show (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (env.vars 60)) (env.vars 65)).toNat % 2 = 1 ↔ _
  rw [g60, g65]
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The first equal pair is found**, at the words `i` and `i + 1`. -/
theorem e2 (hF : Pm D w s F) (hO : Ord F (cnt' D w)) (hi : i + 2 ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cE2 s (pd b)) (fun g d ↦ E1 D c b1 b2 b3 w i g ∧ DM A D c b1 b3 w T F (i + 1) (i + 2) d) g st) : Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  obtain ⟨⟨hB, g65, g60, g57⟩, hM⟩ := hA.p.p
  have s2 : Shape (L (pd b)) [] [(57, 8 * 2)] (cE2 s (pd b)) := sCut
  have hOw := own3 h (n := 2) g57 (by decide) hi
  let env := (cE2 s (pd b)).envAt k g st.data
  have e1 : (lp (v 60) 1).eval env = BitVec.ofNat 64 (i + 1) := add_eval (env := env) (s := v 60) g60 rfl
  have e2 : (lp (v 60) 2).eval env = BitVec.ofNat 64 (i + 2) := add_eval (env := env) (s := v 60) g60 rfl
  have ce : endE.eval env = !decide (i + 2 < cnt' D w) := congrArg (!·) (lt_eval (env := env) e2 (s' := v 54) hB.g54 (by omega) (by omega))
  have cp : parE.eval env = decide ((cnt' D w - i) % 2 = 0) := parE_eval g60 g65 hi (by omega)
  refine C0.run s2 hA (by simp) hOw (kE2 b s hs) trivial ⟨⟨trivial, fun ⟨a1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, a3, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, a3, _⟩ ↦ ?_⟩,
    ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;> have a1 := ce.symm.trans a1
  · have a1 : ¬ i + 2 < cnt' D w := by simpa using a1
    exact goU0 (r := i + 1) C0 h hs hF hO hA s2 hOw hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hB e1 fun hk ↦ by rw [show cnt' D w = i + 2 by omega]; exact hM.keep0 h hi hk
  · have a1 : i + 2 < cnt' D w := by simpa using a1
    have a2 := of_decide_eq_true (cp.symm.trans a2)
    exact goE4 (q := i + 2) (r := i + 1) C0 h hs hA s2 hF hO hOw hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hB g65 e1 e2 (by omega) (by omega) (by omega) (by omega) fun hk ↦ hM.keep0 h hi hk
  · have a1 : i + 2 < cnt' D w := by simpa using a1
    have a2 := of_decide_eq_true (cp.symm.trans a2)
    have e4 : (addS (v 65) (.lit (2 ^ 64 - 2))).eval env = BitVec.ofNat 64 (cnt' D w - 3) := by
      show BinOp.apply .add .W64 (g 65) (BitVec.ofNat 64 (2 ^ 64 - 2)) = _
      rw [add64, g65, show cnt' D w - 1 = (cnt' D w - 3) + 2 by omega, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 (2 ^ 64 - 2) = 0 by decide]; exact BitVec.add_zero _
    have cm : moreE2.eval env = !decide (cnt' D w = i + 3) := congrArg (!·) ((eq_eval (env := env) e4 (s' := v 60) g60 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega)))
    have a3 : cnt' D w = i + 3 := by simpa using cm.symm.trans a3
    omega
  · have a1 : i + 2 < cnt' D w := by simpa using a1
    have a2 := of_decide_eq_false (cp.symm.trans a2)
    have hE : E1 D c b1 b2 b3 w i (gOf [(61, lp (v 60) 1)] env) := ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, g65, g60, g57⟩
    refine Exists.elim (C0.to hA s2 hOw (show Shape (L (pd b)) [] [(57, 8 * 3)] (cE3 s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h (n := 3) hE.2.2.2 (by decide) (by omega)) (fun q hq ↦ ?_)
      (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hE, e1⟩, hM.keep0 h hi hk⟩) fun g' h' ↦ e3 C0 h hs hF hO (by omega) (by omega) h'
    have hq : q ∈ [(w52 (.var 60), 22, (0 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    exact (word_eval (s := v 60) (by exact hE.1.g52) (by exact hE.2.2.1)).trans (hE.2.2.2.symm.trans (BitVec.add_zero _).symm)

/-- **The search for the first equal pair**, and the rest. -/
theorem e1 (hF : Pm D w s F) (hO : Ord F (cnt' D w)) : ∀ n i g st, i + n + 2 = cnt' D w →
    AT2 A D c m S k b b1 b2 b3 d (cE1 s (pd b)) (fun g d ↦ E1 D c b1 b2 b3 w i g ∧ DM A D c b1 b3 w T F (i + 1) (i + 1) d) g st → Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  have s1 : Shape (L (pd b)) [] [(57, 8 * 2)] (cE1 s (pd b)) := sCut
  intro n
  induction n with
  | zero | succ n ih =>
    intro i g st hi hA
    obtain ⟨⟨hB, g65, g60, g57⟩, hM⟩ := hA.p.p
    obtain ⟨-, -, hW⟩ := hM.last (by omega)
    have hOw := own3 h (n := 2) g57 (by decide) (by omega)
    have r22 : ((cE1 s (pd b)).regions g)[22]? = some (g 57, 8 * 2) := s1.own_get (i := 0) rfl g
    let env := (cE1 s (pd b)).envAt k g st.data
    have l0 : ld0.eval env = F i := ldR (o := i) (l := 0) r22 g57 hW
    have l1 : ld8.eval env = F (i + 1) := ldR (o := i) (l := 1) r22 g57 (hM.rest (i + 1) (Nat.le_refl _) (by omega))
    have cs : sameE.eval env = decide (F (i + 1) = F i) := same_eval l1 l0
    have e1 : (lp (v 60) 1).eval env = BitVec.ofNat 64 (i + 1) := add_eval (env := env) (s := v 60) g60 rfl
    have cm : moreE.eval env = !decide (cnt' D w = i + 2) := congrArg (!·) ((eq_eval (env := env) (s := v 65) g65 e1 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega)))
    have next : ¬ F (i + 1) = F i → ∀ st' : MachineState, (∀ q, ¬ scratch m S q → ¬ InLim env [] q → st'.data.dmem.get? q = st.data.dmem.get? q) → DM A D c b1 b3 w T F (i + 2) (i + 2) st'.data.dmem := fun c1 st' hk ↦
      hM.app (by omega) (by omega) (fun e ↦ c1 e.symm) (hM.toMm.keep0 h hk) (w30 h hk (by omega) (hM.rest (i + 1) (Nat.le_refl _) (by omega))) fun j hj _ x hx ↦ w30 h hk hj hx
    refine C0.run s1 hA (by simp) hOw (kE1 b s hs) trivial ⟨⟨trivial, fun ⟨a1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;>
      have a1 := cs.symm.trans a1
    · have a1 := of_decide_eq_true a1
      exact Exists.elim (C0.to hA s1 hOw (show Shape (L (pd b)) [] [(57, 8 * 2)] (cE2 s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) hOw (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun hk ↦ ⟨⟨hB.of fun _ _ ↦ rfl, g65, g60, g57⟩, (hM.keep0 h (by omega) hk).skip (by omega) a1.symm⟩) fun g' h' ↦ e2 C0 h hs hF hO (by omega) h'
    · have a1 := of_decide_eq_false a1
      have a2 : ¬ cnt' D w = i + 2 := by simpa using cm.symm.trans a2
      first
      | (exfalso; omega)
      | have hE : E1 D c b1 b2 b3 w (i + 1) (gOf [(60, lp (v 60) 1), (57, pl (v 57) 8)] env) := ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, g65, e1, pl_eval (x := v 57) (n := 8) g57⟩
        refine Exists.elim (C0.to hA s1 hOw s1 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h (n := 2) hE.2.2.2 (by decide) (by omega)) (fun q hq ↦ ?_)
          (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hE, next a1 st' hk⟩) fun g' h' ↦ ih (i + 1) g' st' (by omega) h'
        have hq : q ∈ [(w52 (.var 60), 22, (0 : Int))] := hq
        rw [List.mem_singleton] at hq; subst hq
        exact (word_eval (s := v 60) (by exact hE.1.g52) (by exact hE.2.2.1)).trans (hE.2.2.2.symm.trans (BitVec.add_zero _).symm)
    · have a1 := of_decide_eq_false a1
      have a2 : cnt' D w = i + 2 := by simpa using cm.symm.trans a2
      exact goU0 (r := i + 2) C0 h hs hF hO hA s1 hOw hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hB (hB.g54.trans (by rw [a2])) fun hk ↦ by rw [a2]; exact next a1 st' hk

/-- **From the sorted blocks to the distinct ones.** -/
theorem distinct (h2 : 2 ≤ cnt' D w) (hA : AtR A D c m S k b b1 b2 b3 d w s T st) : Eventually tr (AtU A D c m S k b b1 b2 b3 d w s T) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨⟨hB, g65⟩, hM⟩ := hA.p.p
  obtain ⟨F, hF, hO, hW⟩ := hM.ws
  have sR : Shape (L (pd b)) [] [] (cR s (pd b)) := sCut
  have hE : E1 D c b1 b2 b3 w 0 (gOf [(60, .lit 0), (57, v 52)] ((cR s (pd b)).envAt k g st.data)) :=
    ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, g65, rfl, hB.g52.trans (BitVec.add_zero _).symm⟩
  refine C0.run sR hA (by simp) noOwn (kR b s hs) trivial ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  refine Exists.elim (C0.to hA sR noOwn (show Shape (L (pd b)) [] [(57, 8 * 2)] (cE1 s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h (n := 2) hE.2.2.2 (by decide) (by omega)) (fun q hq ↦ ?_)
    (fun _ hq ↦ by cases hq) (P' := fun g d ↦ E1 D c b1 b2 b3 w 0 g ∧ DM A D c b1 b3 w T F 1 1 d)
    fun hk ↦ ⟨hE, hM.toMm.keep0 h hk, rfl, fun j hj ↦ ?_, fun j _ hj ↦ w30 h hk hj (hW j hj)⟩) fun g' h' ↦ e1 C0 h hs hF hO (cnt' D w - 2) 0 g' st' (by omega) h'
  · have hq : q ∈ [(w52 (.var 60), 22, (0 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    exact (word_eval (s := v 60) (by exact hE.1.g52) (by exact hE.2.2.1)).trans (hE.2.2.2.symm.trans (BitVec.add_zero _).symm)
  · obtain rfl : j = 0 := by omega
    show W3 b3 _ 0 (BitVec.ofNat 64 (F 0).toNat)
    rw [ChunkWalk.ofNat_toNat]; exact w30 h hk (by omega) (hW 0 (by omega))

end

variable {rt : Runtime} {ids : Prop} {tb : BitVec 64} {Q : Nat}

/-- **The blocks of sparse step `s`**, from its start: they are in `blocks`, in order and distinct, or they are more than half the window and the dense steps start. -/
theorem stepBlocks (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) (hq : SortUsizeIn rt Q) (hSQ : 1136 + Q ≤ S)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cT s (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtU A D c m S k b b1 b2 b3 d w s T) st :=
  Eventually.bindR (shift hp h hs hA) fun _ h1 ↦ Eventually.bindR (sorted hp h hs hq hSQ h1) fun _ h2 ↦ h2.elim (fun h2 ↦ distinct (h.ctx hp b) h hs h2.1 h2.2) fun h2 ↦ .done _ h2

#guard_axioms stepBlocks

end

end

end ProverX64V3Clmul.Whir.FillStrips
