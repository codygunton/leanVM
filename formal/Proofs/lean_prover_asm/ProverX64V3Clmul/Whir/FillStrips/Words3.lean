module

public import ProverX64V3Clmul.Whir.FillStrips.Shift

/-!
# The sparse transform's first pass: the words of `blocks`

The sort and the removal of equal blocks work on a few words of the block `blocks`, which are a cut's first own region.

- `own3`, `ld3`: that region, and the words that an edge loads. `wr3`: **what an edge that stores some of them leaves in memory**.
- `par`: the parity test. `bls`: **the blocks of a sparse step**, as the model has them. `AtU`: the walk has them in `blocks`, or the dense steps start.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut)

@[expose] public section

/-- Word `j` of `blocks` is `x`. -/
abbrev W3 (b3 : BitVec 64 × Nat) (d : DataMem) (j : Nat) (x : BitVec 64) : Prop := WordAt d (b3.1 + BitVec.ofNat 64 (8 * j)) 8 x.toNat

/-- The positions of the window's nonzeros. -/
def locL (D : FillData) (w : Nat) : List Nat := (D.own w).map fun pv ↦ pv.1 - w <<< 10
/-- **The blocks of step `s`** that hold one. -/
def bls (D : FillData) (w s : Nat) : List Nat := ProverAsm.Model.Whir.Induce.dedupSorted ((locL D w).map (· >>> (s + 1))).mergeSort

/-- **The end of the sort and the removal**: the blocks are in `blocks`, or they are more than half the window and the dense steps start. -/
def AtU [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 b2 b3 : BitVec 64 × Nat) (d : DataMem) (w s : Nat) (T : Array E) (st : MachineState) : Prop :=
  (2 * ((bls D w s).length <<< (s + 1)) ≤ 1024 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cU s (pd b)) (fun g d ↦ (Bk D c b1 b2 b3 w g ∧ g 62 = BitVec.ofNat 64 (bls D w s).length) ∧
      Mm A D c b1 w T d ∧ WA b3.1 (fun i ↦ BitVec.ofNat 64 ((bls D w s).getD i 0)) (bls D w s).length d) g st) ∨
    (1024 < 2 * ((bls D w s).length <<< (s + 1)) ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cD s (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st)

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w : Nat} {g : Nat → BitVec 64} {T : Array E}

section
variable [Host] {k : Nat} {st st' : MachineState} {env : Env} {X : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} {n o : Nat} {own : List (Nat × Nat)}

theorem reg3 (h : Hd A D c m S b1 b2 b3 w d) (hg : g 57 = b3.1 + BitVec.ofNat 64 (8 * o)) (hn : 0 < n) (ho : o + n ≤ cnt' D w) :
    Reg (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own (g 57) (8 * n) := by
  have := h.z3
  rw [hg]; exact blkReg (by simp) (h.sg.blk b3 (by simp)).1 (by omega) (by omega)

/-- **The region of `n` words of `blocks` from word `o` on.** -/
theorem own3 (h : Hd A D c m S b1 b2 b3 w d) (hg : g 57 = b3.1 + BitVec.ofNat 64 (8 * o)) (hn : 0 < n) (ho : o + n ≤ cnt' D w) :
    OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) [(57, 8 * n)] g := own1 (reg3 h hg hn ho)

/-- **The words that an edge loads.** -/
theorem ld3 {N : Nat} (sX : Shape (L (pd b)) [] ((57, N) :: own) X) (hg : g 57 = b3.1 + BitVec.ofNat 64 (8 * o)) {l : Nat} {x : BitVec 64}
    (hW : W3 b3 st.data.dmem (o + l) x) : (Sym.load 22 (8 * l) 8).eval (X.envAt k g st.data) = x := by
  have r22 : (X.envAt k g st.data).regions[22]? = some (g 57, N) := sX.own_get (i := 0) rfl g
  exact load_word (by rw [Env.base_eq r22, hg, add_ofNat_add]; congr 2; omega) hW

/-- **What an edge leaves that stores the words `a` to `a + e`** of the region. -/
theorem wr3 (h : Hd A D c m S b1 b2 b3 w d) (sX : Shape (L (pd b)) [] ((57, 8 * n) :: own) X) (hg : g 57 = b3.1 + BitVec.ofNat 64 (8 * o)) (ho : o + n ≤ cnt' D w) {a e : Nat} (ha : a + e ≤ n)
    {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) {f : Nat → Sym} (hst : stores 22 a e f SS = true)
    (hk : ∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) [(22, 8 * a, 8 * (a + e))] q → st'.data.dmem.get? q = st.data.dmem.get? q) :
    (Mm A D c b1 w T st.data.dmem → Mm A D c b1 w T st'.data.dmem) ∧ (∀ l < e, W3 b3 st'.data.dmem (o + a + l) ((f l).eval (X.envAt k g st.data))) ∧
      ∀ j < cnt' D w, ¬ (o + a ≤ j ∧ j < o + a + e) → ∀ x, W3 b3 st.data.dmem j x → W3 b3 st'.data.dmem j x := by
  have z3 := h.z3
  have N3 := (h.sg.blk b3 (by simp)).1
  have r22 : (X.envAt k g st.data).regions[22]? = some (g 57, 8 * n) := sX.own_get (i := 0) rfl g
  have hl : ∀ p, InLim (X.envAt k g st.data) [(22, 8 * a, 8 * (a + e))] p → b3.1.toNat + 8 * (o + a) ≤ p.toNat ∧ p.toNat < b3.1.toNat + 8 * (o + a + e) := fun p hp ↦ by
    have := inLim1 r22 hp
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · omega
    · rw [hg, toNat_off N3 (by omega)] at this; omega
  refine ⟨fun hM ↦ hM.keep h (fun p hp ↦ by have := hl p hp; exact (inRange_iff N3).2 (by omega)) hk, fun l hl ↦ ?_, fun j hj hne x hx ↦ ?_⟩
  · have := word_new hm r22 hst (by omega) hl
    rwa [hg, add_ofNat_add, show 8 * o + 8 * (a + l) = 8 * (o + a + l) by omega] at this
  · refine word_keep ((h.cl2 (ids := True) (tb := 0) b).ok h.sg2) hk (fun i hi ↦ .inr (.inr ⟨b3, by simp, (in_blk N3 (by omega) hi).1⟩)) (fun i hi hq ↦ ?_) hx
    have h1 := (in_blk (i := j) N3 (by omega) hi).2
    have := hl _ hq; omega

/-- A word past an edge that writes the frame only. -/
theorem w30 (h : Hd A D c m S b1 b2 b3 w d) {d0 d' : DataMem} (hk : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) {j : Nat} (hj : j < cnt' D w) {x : BitVec 64}
    (hW : W3 b3 d0 j x) : W3 b3 d' j x :=
  hW.of_agree fun o ho ↦ keep0 h hk _ (.inr ⟨b3, by simp, (in_blk (h.sg.blk b3 (by simp)).1 (by have := h.z3; omega) ho).1⟩)

/-- The parity test. -/
theorem par {s : Sym} {x : BitVec 64} (h : s.eval env = x) : (SBool.not (.cmp .eq .W8 (.bin .and .W8 s (.lit 1)) (.lit 0))).eval env = decide (x.toNat % 2 = 1) := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (s.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [h]
  have h8 : ∀ y : BitVec 8, (!CmpOp.apply .eq .W8 ((y &&& 1#8).setWidth 64) 0#64) = decide (y.toNat % 2 = 1) := by decide
  refine (h8 (x.setWidth 8)).trans (decide_eq_decide.mpr ?_)
  rw [BitVec.toNat_setWidth]; omega

/-! ## The blocks of a step -/

theorem Hd.own_len (h : Hd A D c m S b1 b2 b3 w d) : (D.own w).length = cnt' D w := by
  have := h.cnt
  unfold FillData.own cnt'; rw [List.length_take, List.length_drop]; omega

/-- **The nonzeros' blocks**, by their numbers. -/
theorem Hd.loc_eq (h : Hd A D c m S b1 b2 b3 w d) (s : Nat) : (locL D w).map (· >>> (s + 1)) = (List.range (cnt' D w)).map fun i ↦ lp' D w i / 2 ^ (s + 1) := by
  have hl := h.own_len
  refine List.ext_getElem (by simp [locL, hl]) fun i h1 h2 ↦ ?_
  have hi : i < cnt' D w := by simpa using h2
  have := (own_at h.clm.inv.fit (w := w) (i := i) (by unfold cnt' at hi; omega)).1
  rw [List.getElem?_eq_getElem (by omega)] at this
  simp only [locL, List.getElem_map, List.getElem_range, Option.some.inj this, Nat.shiftRight_eq_div_pow]; rfl

omit [Host] in
theorem incr_len : ∀ (l : List Nat) (a K : Nat), l.Pairwise (· < ·) → (∀ x ∈ l, a ≤ x ∧ x < a + K) → l.length ≤ K
  | [], _, _, _, _ => Nat.zero_le _
  | x :: l, a, 0, _, h => by have := h x List.mem_cons_self; omega
  | x :: l, a, K + 1, hp, h => by
    have h0 := h x List.mem_cons_self
    have h1 := (List.pairwise_cons.1 hp)
    exact Nat.succ_le_succ (incr_len l (a + 1) K h1.2 fun y hy ↦ by have := h1.1 y hy; have := h y (List.mem_cons_of_mem _ hy); omega)

omit [Host] in
theorem le_sorted (l : List Nat) : l.mergeSort.Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : Nat ↦ decide (a ≤ b)) (fun a b c h1 h2 ↦ by simp at *; omega) (fun a b ↦ by simp; omega) l
  simpa using this

/-- **The blocks are in order**, each of the window, and no more than it has. -/
theorem Hd.bls (h : Hd A D c m S b1 b2 b3 w d) {s : Nat} (hs : s < 10) : (bls D w s).Pairwise (· < ·) ∧ (∀ x ∈ FillStrips.bls D w s, x < 2 ^ (9 - s)) ∧
    (FillStrips.bls D w s).length ≤ 2 ^ (9 - s) := by
  have h1 := ProverAsm.Model.Whir.Induce.pairwise_dedupSorted _ (le_sorted ((locL D w).map (· >>> (s + 1))))
  have h2 : ∀ x ∈ FillStrips.bls D w s, x < 2 ^ (9 - s) := fun x hx ↦ by
    have := (ProverAsm.Model.Whir.Induce.mem_dedupSorted_mergeSort _ x).1 hx
    rw [h.loc_eq] at this
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 this
    have := (own_at h.clm.inv.fit (w := w) (i := i) (by have := List.mem_range.1 hi; unfold cnt' at this; omega)).2.2
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 9 - s + (s + 1) = 10 by omega]; exact this
  exact ⟨h1, h2, incr_len _ 0 _ h1 fun x hx ↦ ⟨Nat.zero_le _, by have := h2 x hx; omega⟩⟩

theorem shl_eval {s : Sym} {x n : Nat} (h : s.eval env = BitVec.ofNat 64 x) (hn : n < 64) (hx : x * 2 ^ n < 2 ^ 64) : (shlS s n).eval env = BitVec.ofNat 64 (x * 2 ^ n) := by
  show BinOp.apply .shl .W64 (s.eval env) (BitVec.ofNat 64 n) = _
  have : x ≤ x * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [ChunkWalk.shl64 _ hn, h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_of (by omega), toNat_ofNat_of hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx]

/-- **The test of half the window.** -/
theorem half_window {s n : Nat} (hs : s < 10) (hn : n ≤ 2 ^ (9 - s)) {x : Sym} (hx : x.eval env = BitVec.ofNat 64 n) :
    (fewS x s).eval env = decide (2 * (n <<< (s + 1)) ≤ 1024) ∧ (half54 x s).eval env = decide (1024 < 2 * (n <<< (s + 1))) := by
  have hb : n * 2 ^ (s + 1) ≤ 1024 := (Nat.mul_le_mul_right _ hn).trans (by rw [← Nat.pow_add, show 9 - s + (s + 1) = 10 by omega])
  have h1 := shl_eval hx (n := s + 1) (by omega) (by omega)
  have h2 := add_eval h1 h1
  rw [Nat.shiftLeft_eq]
  exact ⟨(le_eval h2 (y := 1024) rfl (by omega) (by decide)).trans (decide_eq_decide.mpr (by omega)), (gt_eval h2 (y := 1024) rfl (by omega) (by decide)).trans (decide_eq_decide.mpr (by omega))⟩

end

end

end ProverX64V3Clmul.Whir.FillStrips
