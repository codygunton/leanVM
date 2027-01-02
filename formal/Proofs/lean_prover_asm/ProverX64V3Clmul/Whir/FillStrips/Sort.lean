module

public import ProverX64V3Clmul.Whir.FillStrips.Words3

/-!
# The sparse transform's first pass: fewer than `21` blocks are sorted by insertion

`F` is the words of `blocks`; while a word goes down, its place `p` is free in memory.

- `So`, `SoM`: the ghosts, and memory where the first `i` words are in order. `InG`, `InM`: while a word goes down.
- `insLoop`: **a word goes down to its place**. `insSort`: **the sort**, from the cut `cK` to the cut `cR`.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw)

@[expose] public section

/-- The words `F`, `N` of them, are those of the nonzeros' blocks in some order. -/
def Pm (D : FillData) (w s : Nat) (F : Nat → BitVec 64) : Prop := ((List.range (cnt' D w)).map F).Perm ((List.range (cnt' D w)).map (blW D w s))

/-- The first `i` words are in order. -/
def Ord (F : Nat → BitVec 64) (i : Nat) : Prop := ∀ a b', a < b' → b' < i → (F a).toNat ≤ (F b').toNat

/-- **The ghosts of the sort**, `i` words in order. -/
structure So (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w i : Nat) (g : Nat → BitVec 64) : Prop extends Bk D c b1 b2 b3 w g where
  g59 : g 59 = b3.1 + BitVec.ofNat 64 (8 * i)
  g65 : g 65 = BitVec.ofNat 64 (cnt' D w - 1)
  g66 : g 66 = b3.1 + BitVec.ofNat 64 (8 * cnt' D w)

/-- **What memory holds there.** -/
structure SoM (A : FillAt) (D : FillData) (c : Claim) (b1 b3 : BitVec 64 × Nat) (w s : Nat) (T : Array E) (i : Nat) (d : DataMem) : Prop extends Mm A D c b1 w T d where
  ws : ∃ F, Pm D w s F ∧ Ord F i ∧ WA b3.1 F (cnt' D w) d

/-- **While a word goes down**, the place `p` free: the ghosts, `z` where `p` is the second word. -/
structure InG (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w i p : Nat) (F : Nat → BitVec 64) (g : Nat → BitVec 64) : Prop extends So D c b1 b2 b3 w i g where
  g61 : g 61 = b3.1 + BitVec.ofNat 64 (8 * p)
  g63 : g 63 = F p
  g64 : g 64 = F (p - 1)
  g57 : g 57 = b3.1 + BitVec.ofNat 64 (8 * (p - 2))

/-- **What memory holds there**, `e` the last place of the words in order. -/
structure InM (A : FillAt) (D : FillData) (c : Claim) (b1 b3 : BitVec 64 × Nat) (w s : Nat) (T : Array E) (e p : Nat) (F : Nat → BitVec 64) (d : DataMem) : Prop extends Mm A D c b1 w T d where
  pm : Pm D w s F
  ws : ∀ j < cnt' D w, j ≠ p → W3 b3 d j (F j)
  s1 : ∀ a b', a < b' → b' ≤ e → a ≠ p → b' ≠ p → (F a).toNat ≤ (F b').toNat
  s2 : ∀ b', p < b' → b' ≤ e → (F p).toNat ≤ (F b').toNat
  lt : (F p).toNat < (F (p - 1)).toNat

/-- **The blocks are sorted.** -/
abbrev AtR [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 b2 b3 : BitVec 64 × Nat) (d : DataMem) (w s : Nat) (T : Array E) (st : MachineState) : Prop :=
  ∃ g, AT2 A D c m S k b b1 b2 b3 d (cR s (pd b)) (fun g d ↦ (Bk D c b1 b2 b3 w g ∧ g 65 = BitVec.ofNat 64 (cnt' D w - 1)) ∧ SoM A D c b1 b3 w s T (cnt' D w) d) g st

/-- Two places exchanged. -/
def sw (F : Nat → BitVec 64) (p : Nat) (j : Nat) : BitVec 64 := if j = p then F (p - 1) else if j = p - 1 then F p else F j

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s i p : Nat} {g : Nat → BitVec 64} {T : Array E}
  {F : Nat → BitVec 64}

theorem sw_perm (hp : 0 < p) {N : Nat} (hN : p < N) : ((List.range N).map (sw F p)).Perm ((List.range N).map F) := by
  let t : Nat → Nat := fun j ↦ if j = p then p - 1 else if j = p - 1 then p else j
  have e : sw F p = F ∘ t := funext fun j ↦ by
    simp only [sw, t, Function.comp]; split
    · rfl
    · split <;> rfl
  rw [e, ← List.map_map]
  refine List.Perm.map F ((List.perm_ext_iff_of_nodup ((List.nodup_range).map_on fun x _ y _ h ↦ ?_) List.nodup_range).2 fun j ↦ ?_)
  · simp only [t] at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  · simp only [List.mem_map, List.mem_range, t]
    constructor
    · rintro ⟨a, ha, rfl⟩; split
      · omega
      · split <;> omega
    · intro hj
      refine ⟨if j = p then p - 1 else if j = p - 1 then p else j, ?_, ?_⟩
      · split
        · omega
        · split <;> omega
      · by_cases h1 : j = p
        · subst h1; simp
        · by_cases h2 : j = p - 1
          · subst h2; simp [h1]
          · simp [h1, h2]

theorem Pm.sw (h : Pm D w s F) (hp : 0 < p) (hN : p < cnt' D w) : Pm D w s (sw F p) := (sw_perm hp hN).trans h

theorem So.of {g' : Nat → BitVec 64} (h : So D c b1 b2 b3 w i g) (e : ∀ j, j < 55 ∨ j = 59 ∨ j = 65 ∨ j = 66 → g' j = g j) : So D c b1 b2 b3 w i g' :=
  ⟨h.toBk.of fun j hj ↦ e j (.inl hj), (e 59 (by simp)).trans h.g59, (e 65 (by simp)).trans h.g65, (e 66 (by simp)).trans h.g66⟩

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st st' : MachineState} {env : Env} {n : Nat}

/-- A place of `blocks` a few bytes on. -/
theorem pl_eval {x : Sym} {j n : Nat} {b' : BitVec 64} (h : x.eval env = b' + BitVec.ofNat 64 j) : (pl x n).eval env = b' + BitVec.ofNat 64 (j + n) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 n) (x.eval env) = _
  rw [add64, h, BitVec.add_comm, add_ofNat_add]

/-- And a few bytes back. -/
theorem back_eval {x : Sym} {j n : Nat} {b' : BitVec 64} (h : x.eval env = b' + BitVec.ofNat 64 j) (hn : n ≤ j) (h0 : 0 < n) (h64 : n < 2 ^ 64) :
    (addS x (.lit (2 ^ 64 - n))).eval env = b' + BitVec.ofNat 64 (j - n) := by
  show BinOp.apply .add .W64 (x.eval env) (BitVec.ofNat 64 (2 ^ 64 - n)) = _
  rw [add64, h, add_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show j + (2 ^ 64 - n) = (j - n) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- Two places of `blocks` are the same. -/
theorem place_eq (h : Hd A D c m S b1 b2 b3 w d) {x y : Nat} (hx : x ≤ cnt' D w) (hy : y ≤ cnt' D w) : b3.1 + BitVec.ofNat 64 (8 * x) = b3.1 + BitVec.ofNat 64 (8 * y) ↔ x = y := by
  have := h.cnt.2.2.1
  rw [BitVec.add_right_inj]
  exact ⟨fun e ↦ by have := ofNat_inj (by omega) (by omega) e; omega, fun e ↦ by rw [e]⟩

section
variable {tr : MachineState → (MachineState → Prop) → Prop} (C0 : Ctx (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)) (Gj A D) code k tr)
  (h : Hd A D c m S b1 b2 b3 w d)
include C0 h

/-- The ghosts of an edge that takes a word down. -/
abbrev σI (z : Bool) (q wS uS : Sym) : List (Nat × Sym) := [(61, q), (63, wS), (64, uS), (57, if z then v 52 else addS q (.lit (2 ^ 64 - 16)))]

/-- **An edge to a step of a word down**, from the place `p`. -/
theorem goIns {C : Bool → Cut2} (sC : ∀ z, Shape (L (pd b)) [] [(57, 8 * if z then 2 else 3)] (C z)) (aC : ∀ z, (C z).aliases = insA z) (bC : ∀ z, (C z).bounds = [])
    {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data)
    (hpc : ∀ z, st'.pc = Host.addrOf (k + (C z).i)) {lim : List (Nat × Nat × Nat)} {qS wS uS : Sym} (hck : ∀ z, edge (L (pd b)) (σI z qS wS uS) X (C z) SS lim = true)
    (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n) (hS : So D c b1 b2 b3 w i g) (h1 : 1 ≤ p) (hN : p < cnt' D w)
    (eq : qS.eval (X.envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * p)) (ew : wS.eval (X.envAt k g st.data) = F p) (eu : uS.eval (X.envAt k g st.data) = F (p - 1)) {e : Nat}
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → InM A D c b1 b3 w s T e p F st'.data.dmem) :
    ∃ g', AT2 A D c m S k b b1 b2 b3 d (C (decide (p = 1))) (fun g d ↦ InG D c b1 b2 b3 w i p F g ∧ InM A D c b1 b3 w s T e p F d) g' st' := by
  have g57 : gOf (σI (decide (p = 1)) qS wS uS) (X.envAt k g st.data) 57 = b3.1 + BitVec.ofNat 64 (8 * (p - 2)) := by
    by_cases e : p = 1
    · subst e; exact hS.g52.trans (BitVec.add_zero _).symm
    · rw [decide_eq_false e]
      exact Eq.trans (back_eval (n := 16) eq (by omega) (by decide) (by decide)) (by congr 2; omega)
  have hG : InG D c b1 b2 b3 w i p F (gOf (σI (decide (p = 1)) qS wS uS) (X.envAt k g st.data)) := ⟨hS.of fun j hj ↦ ChunkWalk.gOf_none (by
      simp only [List.lookup]
      have a1 : (j == 61) = false := by simp; omega
      have a2 : (j == 63) = false := by simp; omega
      have a3 : (j == 64) = false := by simp; omega
      have a4 : (j == 57) = false := by simp; omega
      simp [a1, a2, a3, a4]), eq, ew, eu, g57⟩
  refine C0.to hA sX hoX (sC _) hm (hpc _) (hck _) hlim (by simp) (own3 h g57 (by split <;> omega) (by split <;> simp_all <;> omega)) ?_ (by rw [bC]; simp) fun hk ↦ ⟨hG, mem hk⟩
  rw [aC]
  have r22 : ∀ z g' m', ((C z).envAt k g' m').regions[22]? = some (g' 57, 8 * if z then 2 else 3) := fun z g' _ ↦ (sC z).own_get (i := 0) rfl g'
  intro q hq
  rw [Env.base_eq (r := q.2.1) (by
    have : q.2.1 = 22 := by revert hq; cases decide (p = 1) <;> simp [insA] <;> rintro (rfl | rfl) <;> rfl
    rw [this]; exact r22 _ _ _), hG.g57]
  by_cases e : p = 1
  · subst e
    have hq : q ∈ [(v 52, 22, (0 : Int)), (v 61, 22, 8)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hG.g52.trans (by simp)
    · exact hG.g61.trans (by simp)
  · rw [decide_eq_false e] at hq
    have hq : q ∈ [(v 61, 22, (16 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    refine hG.g61.trans ?_
    rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, add_ofNat_add]; congr 2; omega

/-- **The cuts of a word's way down**, and the cut after it. -/
structure InCuts (s : Nat) (b : Bool) (C : Bool → Cut2) (B : Cut2) (σ : List (Nat × Sym)) : Prop where
  sC : ∀ z, Shape (L (pd b)) [] [(57, 8 * if z then 2 else 3)] (C z)
  aC : ∀ z, (C z).aliases = insA z
  bC : ∀ z, (C z).bounds = []
  iC : ∀ z, (C z).i = (C true).i
  hk : ∀ z, Chk (C z) (dIns z) (eIns z (pd b) C B σ)

/-- **A word goes down to its place**, and the walk comes to the cut after it. -/
theorem insLoop {C : Bool → Cut2} {B : Cut2} {σ : List (Nat × Sym)} (hC : InCuts s b C B σ) {R : MachineState → Prop} {e : Nat} (he : e < cnt' D w)
    (fin : ∀ z g st st' SS lim (P : (Nat → BitVec 64) → DataMem → Prop), AT2 A D c m S k b b1 b2 b3 d (C z) P g st → So D c b1 b2 b3 w i g →
      OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) [(57, 8 * if z then 2 else 3)] g → Match ((C z).envAt k g st.data) SS st'.data → st'.pc = Host.addrOf (k + B.i) →
      edge (L (pd b)) σ (C z) B SS lim = true → (∀ r ∈ lim, ∀ b n, ((C z).regions g)[r.1]? = some (b, n) → r.2.2 ≤ n) →
      ((∀ q, ¬ scratch m S q → ¬ InLim ((C z).envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → SoM A D c b1 b3 w s T (e + 1) st'.data.dmem) → R st') :
    ∀ p F g st, 1 ≤ p → p ≤ e → AT2 A D c m S k b b1 b2 b3 d (C (decide (p = 1))) (fun g d ↦ InG D c b1 b2 b3 w i p F g ∧ InM A D c b1 b3 w s T e p F d) g st → Eventually tr R st := by
  have hn := h.cnt.2.2.1
  intro p
  induction p with
  | zero => intro _ _ _ h1; omega
  | succ p ih =>
    intro F g st h1 hpe hA
    obtain ⟨hG, hM⟩ := hA.p.p
    have hlt := hM.lt
    rw [Nat.add_sub_cancel] at hlt
    have g57 := hG.g57
    have g64 : g 64 = F p := hG.g64
    have nxt : ∀ a b', a < b' → b' ≤ e → a ≠ p → b' ≠ p → (sw F (p + 1) a).toNat ≤ (sw F (p + 1) b').toNat := fun a b' hab hb ha hb' ↦ by
      have e1 := hM.s1 a b' hab hb
      have e2 := hM.s1 a p
      have e3 := hM.s1 p b'
      unfold sw
      rw [Nat.add_sub_cancel]
      by_cases ha2 : a = p + 1
      · subst ha2; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right hb']; exact e3 (by omega) hb (by omega) (by omega)
      · rw [ite_eq_right ha2, ite_eq_right ha]
        by_cases hb2 : b' = p + 1
        · rw [ite_eq_left hb2]; exact e2 (by omega) (by omega) ha2 (by omega)
        · rw [ite_eq_right hb2, ite_eq_right hb']; exact e1 ha2 hb2
    have nx2 : ∀ b', p < b' → b' ≤ e → (sw F (p + 1) p).toNat ≤ (sw F (p + 1) b').toNat := fun b' hb hbe ↦ by
      unfold sw
      rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_left rfl]
      by_cases hb2 : b' = p + 1
      · rw [ite_eq_left hb2]; omega
      · rw [ite_eq_right hb2, ite_eq_right (by omega)]; exact hM.s2 b' (by omega) hbe
    have fn : (p = 0 ∨ (F (p - 1)).toNat ≤ (F (p + 1)).toNat) → Ord (sw F (p + 1)) (e + 1) := fun hc a b' hab hb ↦ by
      by_cases ha : a = p
      · subst ha; exact nx2 b' hab (by omega)
      · by_cases hb' : b' = p
        · subst hb'
          have e1 : sw F (b' + 1) b' = F (b' + 1) := by unfold sw; rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_left rfl]
          have e2 : sw F (b' + 1) a = F a := by unfold sw; rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_right ha]
          rw [e1, e2]
          refine Nat.le_trans ?_ (hc.resolve_left (by omega))
          by_cases h3 : a = b' - 1
          · rw [h3]
          · exact hM.s1 a (b' - 1) (by omega) (by omega) (by omega) (by omega)
        · exact nxt a b' hab (by omega) ha hb'
    have wsF : ∀ {d' : DataMem}, W3 b3 d' p (F (p + 1)) → W3 b3 d' (p + 1) (F p) → (∀ j < cnt' D w, ¬ (p ≤ j ∧ j < p + 2) → ∀ x, W3 b3 st.data.dmem j x → W3 b3 d' j x) → WA b3.1 (sw F (p + 1)) (cnt' D w) d' :=
        fun h3 h4 h5 j hj ↦ by
      unfold sw; rw [Nat.add_sub_cancel]
      by_cases e1 : j = p + 1
      · subst e1; rw [ite_eq_left rfl]; exact h4
      · rw [ite_eq_right e1]
        by_cases e2 : j = p
        · subst e2; rw [ite_eq_left rfl]; exact h3
        · rw [ite_eq_right e2]; exact h5 j hj (by omega) _ (hM.ws j hj e1)
    have top : atTop.eval ((C (decide (p + 1 = 1))).envAt k g st.data) = decide (p = 0) := by
      have hb : backS.eval ((C (decide (p + 1 = 1))).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * p) := Eq.trans (back_eval (x := v 61) (n := 8) hG.g61 (by omega) (by decide) (by decide)) (by congr 2)
      show (eqS backS (v 52)).eval _ = _
      rw [ev_eq, hb]
      refine decide_eq_decide.mpr ?_
      show _ = g 52 ↔ _
      rw [hG.g52]
      exact Iff.trans (by rw [Nat.mul_zero, show b3.1 + BitVec.ofNat 64 0 = b3.1 from BitVec.add_zero _]) (place_eq h (x := p) (y := 0) (by omega) (by omega))
    by_cases p0 : p = 0
    · subst p0
      have hA : AT2 A D c m S k b b1 b2 b3 d (C true) (fun g d ↦ InG D c b1 b2 b3 w i 1 F g ∧ InM A D c b1 b3 w s T e 1 F d) g st := hA
      have sT : Shape (L (pd b)) [] [(57, 8 * 2)] (C true) := hC.sC true
      have hO := own3 h (n := 2) g57 (by decide) (by omega)
      have r22 : ((C true).regions g)[22]? = some (g 57, 8 * 2) := sT.own_get (i := 0) rfl g
      refine C0.run sT hA (by simp) hO (hC.hk true) ⟨top, trivial⟩ ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
      obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
      refine .done _ (fin true g st st' SS _ _ hA hG.toSo hO hm hpc h3 (limOk r22 (Nat.le_refl _)) fun hk ↦ ?_)
      obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h sT g57 (by omega) (a := 0) (e := 2) (Nat.le_refl _) hm h4 hk
      have w20 := w2 0 (by decide)
      have w21 := w2 1 (by decide)
      exact ⟨w1 hM.toMm, _, hM.pm.sw (by decide) (by omega), fn (.inl rfl), wsF (by rw [← hG.g63]; exact w20) (by rw [← g64]; exact w21) w3⟩
    · rw [decide_eq_false (show ¬ p + 1 = 1 by omega)] at hA top
      have g57 : g 57 = b3.1 + BitVec.ofNat 64 (8 * (p - 1)) := g57
      have sF : Shape (L (pd b)) [] [(57, 8 * 3)] (C false) := hC.sC false
      have hO := own3 h (n := 3) g57 (by decide) (by omega)
      have r22 : ((C false).regions g)[22]? = some (g 57, 8 * 3) := sF.own_get (i := 0) rfl g
      have l0 : ld0.eval ((C false).envAt k g st.data) = F (p - 1) := ld3 sF g57 (l := 0) (hM.ws _ (by omega) (by omega))
      have cl : (ltS (v 63) ld0).eval ((C false).envAt k g st.data) = decide ((F (p + 1)).toNat < (F (p - 1)).toNat) := by rw [ev_ult, l0, ← hG.g63]; rfl
      refine C0.run sF hA (by simp) hO (hC.hk false) ⟨top.trans (decide_eq_false p0), trivial⟩ ⟨⟨trivial, fun ⟨_, c2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨_, c2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
      · have c2 := of_decide_eq_true (cl.symm.trans c2)
        obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
        obtain ⟨t1, t3⟩ := (Bool.and_eq_true _ _).mp t1
        have t2 := ((Bool.and_eq_true _ _).mp t2).1
        have v1 : sw F (p + 1) p = F (p + 1) := by unfold sw; rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_left rfl]
        have v2 : sw F (p + 1) (p - 1) = F (p - 1) := by unfold sw; rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_right (by omega)]
        refine Exists.elim (goIns (qS := backS) (wS := v 63) (uS := ld0) C0 h hC.sC hC.aC hC.bC hA sF hO hm (fun z ↦ hpc.trans (by rw [hC.iC z])) (fun z ↦ by cases z; exacts [t2, t1]) (limOk r22 (Nat.le_refl _)) hG.toSo (p := p) (F := sw F (p + 1)) (e := e) (by omega) (by omega)
          (Eq.trans (back_eval (x := v 61) (n := 8) hG.g61 (by omega) (by decide) (by decide)) (by congr 2)) (Eq.trans hG.g63 v1.symm) (l0.trans v2.symm) fun hk ↦ ?_) fun g' h' ↦ ih _ g' st' (by omega) (by omega) h'
        obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h sF g57 (by omega) (a := 2) (e := 1) (Nat.le_refl _) hm t3 hk
        have w20 := w2 0 (by decide)
        refine ⟨w1 hM.toMm, hM.pm.sw (by omega) (by omega), fun j hj hne ↦ ?_, nxt, nx2, by rw [v1, v2]; exact c2⟩
        unfold sw; rw [Nat.add_sub_cancel, ite_eq_right hne]
        by_cases e1 : j = p + 1
        · subst e1; rw [ite_eq_left rfl, ← g64, show p + 1 = p - 1 + 2 + 0 by omega]; exact w20
        · rw [ite_eq_right e1]; exact w3 j hj (by omega) _ (hM.ws j hj e1)
      · have c2 := of_decide_eq_false (cl.symm.trans c2)
        obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
        refine .done _ (fin false g st st' SS _ _ hA hG.toSo hO hm hpc h3 (limOk r22 (Nat.le_refl _)) fun hk ↦ ?_)
        obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h sF g57 (by omega) (a := 1) (e := 2) (Nat.le_refl _) hm h4 hk
        have w20 := w2 0 (by decide)
        have w21 := w2 1 (by decide)
        rw [show p - 1 + 1 + 0 = p by omega] at w20
        rw [show p - 1 + 1 + 1 = p + 1 by omega] at w21
        exact ⟨w1 hM.toMm, _, hM.pm.sw (by omega) (by omega), fn (.inr (by omega)), wsF (by rw [← hG.g63]; exact w20) (by rw [← g64]; exact w21) fun j hj hne ↦ w3 j hj (by omega)⟩

omit [Host] C0 h in
theorem cuts2 (hs : s < 10) : InCuts s b (fun z ↦ cQ2 z s (pd b)) (cQ3 s (pd b)) [(57, v 59)] :=
  ⟨fun z ↦ by cases z <;> exact sCut, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun z ↦ kQ2 b z s hs⟩

omit [Host] C0 h in
theorem cuts4 (hs : s < 10) : InCuts s b (fun z ↦ cQ4 z s (pd b)) (cQ5 s (pd b)) [] :=
  ⟨fun z ↦ by cases z <;> exact sCut, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun z ↦ kQ4 b z s hs⟩

/-- **The second word of a turn**, and the test of the end. -/
theorem q3 (hs : s < 10) (hi : i + 2 ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cQ3 s (pd b)) (fun g d ↦ (So D c b1 b2 b3 w i g ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * i)) ∧ SoM A D c b1 b3 w s T (i + 1) d) g st) :
    Eventually tr (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cQ5 s (pd b)) (fun g d ↦ So D c b1 b2 b3 w i g ∧ SoM A D c b1 b3 w s T (i + 2) d) g st) st := by
  obtain ⟨⟨hS, g57⟩, hM⟩ := hA.p.p
  obtain ⟨F, f1, f2, f3⟩ := hM.ws
  have s3 : Shape (L (pd b)) [] [(57, 8 * 2)] (cQ3 s (pd b)) := sCut
  have hO := own3 h (n := 2) g57 (by decide) hi
  have l0 : ld0.eval ((cQ3 s (pd b)).envAt k g st.data) = F i := ld3 s3 g57 (l := 0) (f3 _ (by omega))
  have l8 : ld8.eval ((cQ3 s (pd b)).envAt k g st.data) = F (i + 1) := ld3 s3 g57 (l := 1) (f3 _ (by omega))
  have cl : (SBool.not lt10).eval ((cQ3 s (pd b)).envAt k g st.data) = !decide ((F (i + 1)).toNat < (F i).toNat) := by
    show (!lt10.eval _) = _
    rw [lt10, ev_ult, l0, l8]
  refine C0.run s3 hA (by simp) hO (kQ3 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have c1 : ¬ (F (i + 1)).toNat < (F i).toNat := by simpa using cl.symm.trans c1
    refine .done _ (C0.to (own := []) hA s3 hO (show Shape (L (pd b)) [] [] (cQ5 s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨hS.of fun _ _ ↦ rfl, hM.toMm.keep0 h hk, F, f1, fun a b' hab hb ↦ ?_, blk0 h (Nat.le_refl _) f3 hk⟩)
    by_cases e : b' = i + 1
    · subst e
      by_cases e2 : a = i
      · subst e2; omega
      · have := f2 a i (by omega) (by omega); omega
    · exact f2 a b' hab (by omega)
  · have c1 : (F (i + 1)).toNat < (F i).toNat := by simpa using cl.symm.trans c1
    obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
    have t1 := ((Bool.and_eq_true _ _).mp t1).1
    have t2 := ((Bool.and_eq_true _ _).mp t2).1
    have H := cuts4 (b := b) hs
    refine Exists.elim (goIns (qS := pl (v 59) 8) (wS := ld8) (uS := ld0) (p := i + 1) (F := F) (e := i + 1) C0 h H.sC H.aC H.bC hA s3 hO hm (fun _ ↦ hpc) (fun z ↦ by cases z; exacts [t2, t1]) (by simp) hS (by omega) (by omega)
      (pl_eval (x := v 59) (n := 8) hS.g59) l8 l0 fun hk ↦ ⟨hM.toMm.keep0 h hk, f1, fun j hj _ ↦ blk0 h (Nat.le_refl _) f3 hk j hj, fun a b' h1 h2 _ h4 ↦ f2 a b' h1 (by omega), fun b' h1 h2 ↦ by omega, c1⟩) fun g' h' ↦
        insLoop C0 h H (i := i) (e := i + 1) (by omega) (fun z g st st' SS lim P hA hS hO hm hpc hck hl hM ↦ ?_) _ F g' st' (by omega) (Nat.le_refl _) h'
    exact C0.to (own := []) hA (H.sC z) hO (show Shape (L (pd b)) [] [] (cQ5 s (pd b)) from sCut) hm hpc hck hl (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hS.of fun _ _ ↦ rfl, hM hk⟩

/-- **A turn of the sort**: two words more. -/
theorem q1 (hs : s < 10) (h1 : 1 ≤ i) (hi : i + 2 ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cQ1 s (pd b)) (fun g d ↦ (So D c b1 b2 b3 w i g ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * (i - 1))) ∧ SoM A D c b1 b3 w s T i d) g st) :
    Eventually tr (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cQ5 s (pd b)) (fun g d ↦ So D c b1 b2 b3 w i g ∧ SoM A D c b1 b3 w s T (i + 2) d) g st) st := by
  obtain ⟨⟨hS, g57⟩, hM⟩ := hA.p.p
  obtain ⟨F, f1, f2, f3⟩ := hM.ws
  have s1 : Shape (L (pd b)) [] [(57, 8 * 3)] (cQ1 s (pd b)) := sCut
  have s3 : Shape (L (pd b)) [] [(57, 8 * 2)] (cQ3 s (pd b)) := sCut
  have hO := own3 h (n := 3) g57 (by decide) (by omega)
  have l0 : ld0.eval ((cQ1 s (pd b)).envAt k g st.data) = F (i - 1) := ld3 s1 g57 (l := 0) (f3 _ (by omega))
  have l8 : ld8.eval ((cQ1 s (pd b)).envAt k g st.data) = F i := ld3 s1 g57 (l := 1) (by rw [show i - 1 + 1 = i by omega]; exact f3 _ (by omega))
  have cl : (SBool.not lt10).eval ((cQ1 s (pd b)).envAt k g st.data) = !decide ((F i).toNat < (F (i - 1)).toNat) := by
    show (!lt10.eval _) = _
    rw [lt10, ev_ult, l0, l8]
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cQ3 s (pd b)) (fun g d ↦ (So D c b1 b2 b3 w i g ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * i)) ∧ SoM A D c b1 b3 w s T (i + 1) d) g st)
    ?_ fun st1 ⟨g1, h1⟩ ↦ q3 C0 h hs hi h1
  have al3 : ∀ {g' : Nat → BitVec 64} {m' : MachineData}, g' 57 = g' 59 → ∀ q ∈ (cQ3 s (pd b)).aliases, q.1.eval ((cQ3 s (pd b)).envAt k g' m') = ((cQ3 s (pd b)).envAt k g' m').base q.2.1 + BitVec.ofInt 64 q.2.2 := fun {g' m'} e q hq ↦ by
    have hq : q ∈ [(v 59, 22, (0 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    exact e.symm.trans (BitVec.add_zero _).symm
  refine C0.run s1 hA (by simp) hO (kQ1 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have c1 : ¬ (F i).toNat < (F (i - 1)).toNat := by simpa using cl.symm.trans c1
    refine .done _ (C0.to hA s1 hO s3 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h (o := i) hS.g59 (by decide) hi) (al3 rfl) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨⟨hS.of fun j hj ↦ ChunkWalk.gOf_none (by simp [List.lookup, show (j == 57) = false by simp; omega]), hS.g59⟩, hM.toMm.keep0 h hk, F, f1, fun a b' hab hb ↦ ?_, blk0 h (Nat.le_refl _) f3 hk⟩)
    by_cases e : b' = i
    · subst e
      by_cases e2 : a = b' - 1
      · subst e2; omega
      · have := f2 a (b' - 1) (by omega) (by omega); omega
    · exact f2 a b' hab (by omega)
  · have c1 : (F i).toNat < (F (i - 1)).toNat := by simpa using cl.symm.trans c1
    obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
    have t1 := ((Bool.and_eq_true _ _).mp t1).1
    have t2 := ((Bool.and_eq_true _ _).mp t2).1
    have H := cuts2 (b := b) hs
    refine Exists.elim (goIns (qS := v 59) (wS := ld8) (uS := ld0) (p := i) (F := F) (e := i) C0 h H.sC H.aC H.bC hA s1 hO hm (fun _ ↦ hpc) (fun z ↦ by cases z; exacts [t2, t1]) (by simp) hS h1 (by omega)
      hS.g59 l8 l0 fun hk ↦ ⟨hM.toMm.keep0 h hk, f1, fun j hj _ ↦ blk0 h (Nat.le_refl _) f3 hk j hj, fun a b' h1 h2 _ h4 ↦ f2 a b' h1 (by omega), fun b' h1 h2 ↦ by omega, c1⟩) fun g' h' ↦
        insLoop C0 h H (i := i) (e := i) (by omega) (fun z g st st' SS lim P hA hS hO hm hpc hck hl hM ↦ ?_) _ F g' st' h1 (Nat.le_refl _) h'
    exact C0.to hA (H.sC z) hO s3 hm hpc hck hl (by simp) (own3 h (o := i) hS.g59 (by decide) hi) (al3 rfl) (fun _ hq ↦ by cases hq) fun hk ↦
      ⟨⟨hS.of fun j hj ↦ ChunkWalk.gOf_none (by simp [List.lookup, show (j == 57) = false by simp; omega]), hS.g59⟩, hM hk⟩

/-- **The turns of the sort.** -/
theorem qLoop (hs : s < 10) : ∀ r i g st, 1 ≤ i → i + 2 * (r + 1) = cnt' D w →
    AT2 A D c m S k b b1 b2 b3 d (cQ1 s (pd b)) (fun g d ↦ (So D c b1 b2 b3 w i g ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * (i - 1))) ∧ SoM A D c b1 b3 w s T i d) g st →
    Eventually tr (AtR A D c m S k b b1 b2 b3 d w s T) st := by
  intro r
  induction r with
  | zero | succ r ih =>
    intro i g st h1 hr hA
    refine Eventually.bindR (q1 C0 h hs h1 (by omega) hA) fun st1 ⟨g1, hA⟩ ↦ ?_
    obtain ⟨hS, hM⟩ := hA.p.p
    have s5 : Shape (L (pd b)) [] [] (cQ5 s (pd b)) := sCut
    have s1 : Shape (L (pd b)) [] [(57, 8 * 3)] (cQ1 s (pd b)) := sCut
    have e59 : ∀ n, (pl (v 59) n).eval ((cQ5 s (pd b)).envAt k g1 st1.data) = b3.1 + BitVec.ofNat 64 (8 * i + n) := fun n ↦ pl_eval (x := v 59) hS.g59
    have cl : lastQ.eval ((cQ5 s (pd b)).envAt k g1 st1.data) = decide (i + 2 = cnt' D w) := by
      show (eqS (pl (v 59) 16) (v 66)).eval _ = _
      rw [ev_eq, e59]
      refine decide_eq_decide.mpr ?_
      show _ = g1 66 ↔ _
      rw [hS.g66]
      exact place_eq h (x := i + 2) (by omega) (Nat.le_refl _)
    refine C0.run s5 hA (by simp) noOwn (kQ5 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
    · have c1 := of_decide_eq_true (cl.symm.trans c1)
      refine .done _ (C0.to (own := []) hA s5 noOwn (show Shape (L (pd b)) [] [] (cR s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun hk ↦ ⟨⟨hS.toBk.of fun _ _ ↦ rfl, hS.g65⟩, hM.toMm.keep0 h hk, ?_⟩)
      obtain ⟨F, f1, f2, f3⟩ := hM.ws
      exact ⟨F, f1, c1 ▸ f2, blk0 h (Nat.le_refl _) f3 hk⟩
    · have c1 := of_decide_eq_false (cl.symm.trans c1)
      first
      | (exfalso; omega)
      | refine Exists.elim (C0.to hA s5 noOwn s1 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h (o := i + 1) (e59 8) (by decide) (by omega)) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq)
          (P' := fun g d ↦ (So D c b1 b2 b3 w (i + 2) g ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * (i + 2 - 1))) ∧ SoM A D c b1 b3 w s T (i + 2) d)
          fun hk ↦ ⟨⟨⟨hS.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, e59 16, hS.g65, hS.g66⟩, e59 8⟩, hM.toMm.keep0 h hk, ?_⟩) fun g' h' ↦ ih (i + 2) g' st' (by omega) (by omega) h'
        · have hq : q ∈ [(v 59, 22, (8 : Int))] := hq
          rw [List.mem_singleton] at hq; subst hq
          refine (e59 16).trans (Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 8) (e59 8).symm))
          show _ = b3.1 + BitVec.ofNat 64 (8 * i + 8) + BitVec.ofNat 64 8
          rw [add_ofNat_add]
        · obtain ⟨F, f1, f2, f3⟩ := hM.ws
          exact ⟨F, f1, f2, blk0 h (Nat.le_refl _) f3 hk⟩

/-- **Two blocks or more, fewer than `21`.** -/
theorem q0 (hs : s < 10) (h2 : 2 ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cQ0 s (pd b)) (fun g d ↦ ((Bk D c b1 b2 b3 w g ∧ g 65 = BitVec.ofNat 64 (cnt' D w - 1)) ∧ g 57 = b3.1) ∧ SoM A D c b1 b3 w s T 1 d) g st) :
    Eventually tr (AtR A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  obtain ⟨⟨⟨hB, g65⟩, g57⟩, hM⟩ := hA.p.p
  have g57 : g 57 = b3.1 + BitVec.ofNat 64 (8 * 0) := g57.trans (BitVec.add_zero _).symm
  obtain ⟨F, f1, f2, f3⟩ := hM.ws
  have sQ : Shape (L (pd b)) [] [(57, 8 * 2)] (cQ0 s (pd b)) := sCut
  have s1 : Shape (L (pd b)) [] [(57, 8 * 3)] (cQ1 s (pd b)) := sCut
  have hO := own3 h (n := 2) g57 (by decide) (by omega)
  have l0 : ld0.eval ((cQ0 s (pd b)).envAt k g st.data) = F 0 := ld3 sQ g57 (l := 0) (f3 _ (by omega))
  have l8 : ld8.eval ((cQ0 s (pd b)).envAt k g st.data) = F 1 := ld3 sQ g57 (l := 1) (f3 _ (by omega))
  have cl : (SBool.not lt10).eval ((cQ0 s (pd b)).envAt k g st.data) = !decide ((F 1).toNat < (F 0).toNat) := by
    show (!lt10.eval _) = _
    rw [lt10, ev_ult, l0, l8]
  have co : odd.eval ((cQ0 s (pd b)).envAt k g st.data) = decide (cnt' D w % 2 = 1) := by
    exact Eq.trans (par (s := v 54) hB.g54) (by rw [toNat_ofNat_of (by omega)])
  have c2 : is2.eval ((cQ0 s (pd b)).envAt k g st.data) = !decide (cnt' D w = 2) := congrArg (!·) (eq_eval (env := (cQ0 s (pd b)).envAt k g st.data) (s := v 54) hB.g54 (y := 2) rfl (by omega) (by decide))
  have r22 : ((cQ0 s (pd b)).regions g)[22]? = some (g 57, 8 * 2) := sQ.own_get (i := 0) rfl g
  -- to the first turn, at word `i`
  have go1 : ∀ i lim SS st', (i = 1 ∨ i = 2) → (cnt' D w - i) % 2 = 0 → i < cnt' D w → Match ((cQ0 s (pd b)).envAt k g st.data) SS st'.data → st'.pc = Host.addrOf (k + 1865) →
      edge (L (pd b)) (σQ i) (cQ0 s (pd b)) (cQ1 s (pd b)) SS lim = true → (∀ r ∈ lim, ∀ b' n, ((cQ0 s (pd b)).regions g)[r.1]? = some (b', n) → r.2.2 ≤ n) →
      ((∀ q, ¬ scratch m S q → ¬ InLim ((cQ0 s (pd b)).envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → SoM A D c b1 b3 w s T i st'.data.dmem) →
      Eventually tr (AtR A D c m S k b b1 b2 b3 d w s T) st' := by
    intro i lim SS st' hi hp hlt hm hpc hck hl hM'
    have e1 : ∀ n, (addS (v 52) (.lit n)).eval ((cQ0 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 n := fun n ↦ by
      show BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 n) = _
      rw [add64, hB.g52]
    have e2 : gOf (σQ i) ((cQ0 s (pd b)).envAt k g st.data) 57 = b3.1 + BitVec.ofNat 64 (8 * (i - 1)) := Eq.trans (e1 (8 * i - 8)) (by congr 2; omega)
    have e3 : gOf (σQ i) ((cQ0 s (pd b)).envAt k g st.data) 66 = b3.1 + BitVec.ofNat 64 (8 * cnt' D w) := word_eval (j := 52) (s := v 54) hB.g52 hB.g54
    refine Exists.elim (C0.to hA sQ hO s1 hm hpc hck hl (by simp) (own3 h (o := i - 1) e2 (by decide) (by omega)) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq)
      (P' := fun g d ↦ (So D c b1 b2 b3 w i g ∧ g 57 = b3.1 + BitVec.ofNat 64 (8 * (i - 1))) ∧ SoM A D c b1 b3 w s T i d)
      fun hk ↦ ⟨⟨⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, e1 (8 * i), g65, e3⟩, e2⟩, hM' hk⟩) fun g' h' ↦ qLoop C0 h hs ((cnt' D w - i) / 2 - 1) i g' st' (by omega) (by omega) h'
    have hq : q ∈ [(v 59, 22, (8 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    refine (e1 (8 * i)).trans (Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 8) e2.symm))
    show _ = b3.1 + BitVec.ofNat 64 (8 * (i - 1)) + BitVec.ofNat 64 8
    rw [add_ofNat_add]; congr 2; omega
  -- to the end
  have goR : ∀ lim SS st', cnt' D w = 2 → Match ((cQ0 s (pd b)).envAt k g st.data) SS st'.data → st'.pc = Host.addrOf (k + 1819) →
      edge (L (pd b)) [] (cQ0 s (pd b)) (cR s (pd b)) SS lim = true → (∀ r ∈ lim, ∀ b' n, ((cQ0 s (pd b)).regions g)[r.1]? = some (b', n) → r.2.2 ≤ n) →
      ((∀ q, ¬ scratch m S q → ¬ InLim ((cQ0 s (pd b)).envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → SoM A D c b1 b3 w s T 2 st'.data.dmem) →
      Eventually tr (AtR A D c m S k b b1 b2 b3 d w s T) st' := fun lim SS st' e hm hpc hck hl hM' ↦
    .done _ (C0.to (own := []) hA sQ hO (show Shape (L (pd b)) [] [] (cR s (pd b)) from sCut) hm hpc hck hl (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨⟨hB.of fun _ _ ↦ rfl, g65⟩, by have := hM' hk; rw [e]; exact this⟩)
  -- the first two words, as they are or exchanged
  have keep2 : ¬ (F 1).toNat < (F 0).toNat → ∀ st' : MachineState, (∀ q, ¬ scratch m S q → ¬ InLim ((cQ0 s (pd b)).envAt k g st.data) [] q → st'.data.dmem.get? q = st.data.dmem.get? q) → SoM A D c b1 b3 w s T 2 st'.data.dmem :=
    fun c1 st' hk ↦ ⟨hM.toMm.keep0 h hk, F, f1, fun a b' hab hb ↦ by
      obtain rfl : a = 0 := by omega
      obtain rfl : b' = 1 := by omega
      omega, blk0 h (Nat.le_refl _) f3 hk⟩
  have swap2 : (F 1).toNat < (F 0).toNat → ∀ (SS : SState) (st' : MachineState), Match ((cQ0 s (pd b)).envAt k g st.data) SS st'.data → stores 22 0 2 (fun j ↦ if j = 0 then ld8 else ld0) SS = true →
      (∀ q, ¬ scratch m S q → ¬ InLim ((cQ0 s (pd b)).envAt k g st.data) [(22, 0, 16)] q → st'.data.dmem.get? q = st.data.dmem.get? q) → SoM A D c b1 b3 w s T 2 st'.data.dmem := fun c1 SS st' hm hst hk ↦ by
    obtain ⟨w1, w2, w3⟩ := wr3 (T := T) h sQ g57 (by omega) (a := 0) (e := 2) (Nat.le_refl _) hm hst hk
    have w20 := w2 0 (by decide)
    have w21 := w2 1 (by decide)
    refine ⟨w1 hM.toMm, _, f1.sw (p := 1) (by decide) (by omega), fun a b' hab hb ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl : a = 0 := by omega
      obtain rfl : b' = 1 := by omega
      show (F 1).toNat ≤ (F 0).toNat; omega
    · by_cases e0 : j = 0
      · subst e0; show W3 b3 _ 0 (F 1); rw [← l8]; exact w20
      · by_cases e1 : j = 1
        · subst e1; show W3 b3 _ 1 (F 0); rw [← l0]; exact w21
        · have : sw F 1 j = F j := by unfold sw; rw [ite_eq_right e1, ite_eq_right e0]
          rw [this]; exact w3 j hj (by omega) _ (f3 j hj)
  have lo := limOk (o := 0) r22 (Nat.le_refl _)
  refine C0.run sQ hA (by simp) hO (kQ0 b s hs) trivial ⟨⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, a3, _⟩ SS st' hm hck hpc ↦ ?_⟩,
    ⟨trivial, fun ⟨a1, a2, a3, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, a3, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, a3, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have a1 := of_decide_eq_true (co.symm.trans a1)
    exact go1 1 _ SS st' (.inl rfl) (by omega) (by omega) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) fun hk ↦ ⟨hM.toMm.keep0 h hk, F, f1, f2, blk0 h (Nat.le_refl _) f3 hk⟩
  · have a1 := of_decide_eq_true (co.symm.trans a1)
    have a2 : cnt' D w = 2 := by simpa using c2.symm.trans a2
    omega
  · have a1 := of_decide_eq_false (co.symm.trans a1)
    have a2 : ¬ (F 1).toNat < (F 0).toNat := by simpa using cl.symm.trans a2
    have a3 : ¬ cnt' D w = 2 := by simpa using c2.symm.trans a3
    exact go1 2 _ SS st' (.inr rfl) (by omega) (by omega) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (keep2 a2 st')
  · have a2 : ¬ (F 1).toNat < (F 0).toNat := by simpa using cl.symm.trans a2
    have a3 : cnt' D w = 2 := by simpa using c2.symm.trans a3
    exact goR _ SS st' a3 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (keep2 a2 st')
  · have a1 := of_decide_eq_false (co.symm.trans a1)
    have a2 : (F 1).toNat < (F 0).toNat := by simpa using cl.symm.trans a2
    have a3 : ¬ cnt' D w = 2 := by simpa using c2.symm.trans a3
    obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
    exact go1 2 _ SS st' (.inr rfl) (by omega) (by omega) hm hpc t1 lo (swap2 a2 SS st' hm t2)
  · have a2 : (F 1).toNat < (F 0).toNat := by simpa using cl.symm.trans a2
    have a3 : cnt' D w = 2 := by simpa using c2.symm.trans a3
    obtain ⟨t1, t2⟩ := (Bool.and_eq_true _ _).mp hck
    exact goR _ SS st' a3 hm hpc t1 lo (swap2 a2 SS st' hm t2)

end

end

end

end ProverX64V3Clmul.Whir.FillStrips
