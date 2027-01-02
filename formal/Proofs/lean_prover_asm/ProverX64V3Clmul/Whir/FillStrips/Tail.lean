module

public import ProverX64V3Clmul.Whir.FillStrips.Loops
public import ProverX64V3Clmul.Whir.FnWalk.Copy2

/-!
# The sparse transform's first pass: the last words of a half

A half has `3 · 2^s` words: at the steps `0` and `1` the last `3` or `2` are fewer than a vector's four. The code copies them to the frame, computes there, and copies them back, by
four calls of `memcpy`.

- `Fr`: the words of the frame's buffer. `tails`: **from the upper half's last words in the buffer to the block's end**. `toTail`: the way there, by the first copy. `tail1`: the product at step `1`.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off toNat_sub ev_eq ev_ult and64 add64 sub64 mul64 xor64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw bw bw_next bw_next0 bw_rest bw_off)
open ProverAsm.Field.Lanes (rp)

@[expose] public section

/-- **The words in the frame's buffer.** -/
abbrev Fr (g : Nat → BitVec 64) (f : Nat → BitVec 64) (n : Nat) (d : DataMem) : Prop := WA (g 17 + BitVec.ofNat 64 328) f n d

/-- **The facts of a cut of the last words**, `mid s` words of each half done: the places of the two halves' last words. -/
structure TP (b1 : BitVec 64 × Nat) (s B : Nat) (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) : Prop where
  q : Q g
  g85 : g 85 = b1.1 + BitVec.ofNat 64 (8 * (B + mid s))

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b z : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s B : Nat} {g : Nat → BitVec 64}
  {t : BitVec 64} {Q : (Nat → BitVec 64) → Prop} {R0 : DataMem → Prop} {w0 : Nat → BitVec 64}

/-- Copied words. -/
theorem wa_copy {a a' : BitVec 64} {f : Nat → BitVec 64} {n : Nat} {d d' : DataMem} (h : WA a f n d) (hc : ∀ i < 8 * n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WA a' f n d' :=
  fun i hi ↦ ChunkWalk.wordAt_of_bytes fun o ho ↦ by
    rw [add_ofNat_add, hc _ (by omega), ← add_ofNat_add]; exact ChunkWalk.byte_of_word (h i hi) rfl ho

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st st' : MachineState} {env : Env} {X : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- The frame of a cut: its buffer lies in it, above its lowest bytes. -/
theorem frameOk (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b) (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) :
    (g 17).toNat % 16 = 8 ∧ NoWrap (g 17) ((L (pd b)).F + 8) ∧ 1112 ≤ (L (pd b)).F ∧
      ∀ i < 32, FrB (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)).F g (g 17 + BitVec.ofNat 64 328 + BitVec.ofNat 64 i) ∧
        (g 17 + BitVec.ofNat 64 328 + BitVec.ofNat 64 i).toNat = (g 17).toNat + 328 + i := by
  have hok := (h.cl2 (ids := True) (tb := 0) b).ok h.sg2
  obtain ⟨p1, p2, p3⟩ := base32 h.clm hb hok rfl hA.fixed
  have hF : (L (pd b)).F = 1112 + pd b := rfl
  have h1 := hok.fb hA.fixed
  have h2 := hok.rsp
  have hN : NoWrap (g 17) ((L (pd b)).F + 8) := by unfold NoWrap; omega
  refine ⟨by omega, hN, by omega, fun i hi ↦ ?_⟩
  have e : (g 17 + BitVec.ofNat 64 328 + BitVec.ofNat 64 i).toNat = (g 17).toNat + 328 + i := by rw [add_ofNat_add, toNat_off hN (by omega)]; omega
  exact ⟨⟨by rw [e]; omega, by rw [e]; omega, h1⟩, e⟩

/-- A word of the buffer that the walk loads. -/
theorem frLoad {rx own : List (Nat × Nat)} (sX : Shape (L (pd b)) rx own X) {f : Nat → BitVec 64} {n : Nat} (hW : Fr g f n st.data.dmem) {j : Nat} (hj : j < n) :
    (Sym.load 0 (328 + 8 * j) 8).eval (X.envAt k g st.data) = f j := by
  have b0 : (X.envAt k g st.data).regions[0]? = some (g 17, (L (pd b)).F + 8) := by
    show (X.regions g)[0]? = _; rw [Cut.regions_get, sX.rs]; rfl
  exact load_word (by rw [Env.base_eq b0, add_ofNat_add]) (hW j hj)

/-- And those that it stores. -/
theorem frStore {rx own : List (Nat × Nat)} (sX : Shape (L (pd b)) rx own X) (hF : 1112 ≤ (L (pd b)).F) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) {f : Nat → Sym} (hst : stores 0 41 4 f SS = true)
    {v : Nat → BitVec 64} {n : Nat} (hn : n ≤ 4) (hv : ∀ j < n, (f j).eval (X.envAt k g st.data) = v j) : Fr g v n st'.data.dmem := fun j hj ↦ by
  have b0 : (X.envAt k g st.data).regions[0]? = some (g 17, (L (pd b)).F + 8) := by
    show (X.regions g)[0]? = _; rw [Cut.regions_get, sX.rs]; rfl
  have := word_new hm b0 hst (by omega) (s := j) (by omega)
  rw [hv j hj] at this
  rw [add_ofNat_add, show 328 + 8 * j = 8 * (41 + j) by omega]; exact this

theorem pT_eval {l : Nat} (hl : l < 4) {x y : BitVec 64} (hx : ∀ j < 4, j = l → env.vars (114 + j) = x) (hy : env.vars (118 + l) = y) (ht : env.vars 78 = t) : (pT l).eval env = rp x t ^^^ y := by
  have h1 : (loT l).eval env = ProverAsm.Field.Lanes.pl x t := by
    show BinOp.apply .clmul .W64 (env.vars (114 + l)) (env.vars 78) = _
    rw [ChunkWalk.clmul64, hx l hl rfl, ht]
  have h2 : (hiT l).eval env = ProverAsm.Field.Lanes.ph x t := by
    show BinOp.apply .clmulhi .W64 (env.vars (114 + l)) (env.vars 78) = _
    rw [ChunkWalk.clmulhi64, hx l hl rfl, ht]
  refine Eq.trans ?_ (prod_eval (lo := loT) (hi := hiT) hl (y := y) h1 h2)
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((loT l).eval env) ((shM hiT l).eval env)) (BinOp.apply .shl .W64
    (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((hiT l).eval env) ((hiT l).eval env)) ((hiT l).eval env)) (BitVec.ofNat 64 3)))
    (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((hiT l).eval env) ((hiT l).eval env)) ((hiT l).eval env)) (env.vars (118 + l))) = _
  simp only [xor64, add64, ChunkWalk.shl64 _ (show 3 < 64 by decide), hy]
  rw [BitVec.xor_comm y]

variable (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b) (hS : 1136 + rt.budget ≤ S) (hB : BC A D c b1 b3 z s B t Q R0)
include hp h hb hS hB

/-- **From the upper half's last words in the buffer to the block's end.** -/
theorem tails (h2 : s < 2)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cT1 z s (pd b)) (fun g d ↦ TP b1 s B Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (mid s) d ∧ Fr g (fun j ↦ w0 (B + mid s + j)) (3 * 2 ^ s - mid s) d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have hcl := h.cl2 (ids := ids) (tb := tb) b
  have hok := hcl.ok h.sg2
  have hle := hB.le
  have z1 := h.z1
  have N1 := (h.sg.blk b1 (by simp)).1
  have hF2 : (L (pd b)).F + rt.budget ≤ S := by have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
                                                omega
  have hmid : mid s = 3 * 2 ^ s / 4 * 4 := rfl
  have hrem : rem s = 8 * (3 * 2 ^ s - mid s) := by unfold rem; omega
  have hr0 : 0 < 3 * 2 ^ s - mid s ∧ 3 * 2 ^ s - mid s ≤ 3 ∧ mid s ≤ 3 * 2 ^ s := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> decide
  generalize hr : 3 * 2 ^ s - mid s = r at hr0 hrem hA
  obtain ⟨r0, r3, rm⟩ := hr0
  have s1 : Shape (L (pd b)) [] [] (cT1 z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have s2 : Shape (L (pd b)) [] [] (cT2 z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have s3 : Shape (L (pd b)) [] [] (cT3 z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have s4 : Shape (L (pd b)) [] [] (cT4 z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have alias0 : ∀ {Y : Cut2}, Y.aliases = [] → ∀ {σ : List (Nat × Sym)} {env : Env} d', ∀ q ∈ Y.aliases, q.1.eval (Y.envAt k (gOf σ env) d') = (Y.envAt k (gOf σ env) d').base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun e _ _ _ q hq ↦ by rw [e] at hq; cases hq
  -- the places in `data`
  have inD : ∀ {o i : Nat}, o + r ≤ 3072 → i < 8 * r → InRange b1.1 b1.2 (b1.1 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i) ∧
      (b1.1 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i).toNat = b1.1.toNat + 8 * o + i := fun {o i} ho hi ↦ by
    have e : (b1.1 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i).toNat = b1.1.toNat + 8 * o + i := by rw [add_ofNat_add, toNat_off N1 (by omega)]; omega
    exact ⟨by rw [inRange_iff N1, e]; omega, e⟩
  have own1 : ∀ q, InRange b1.1 b1.2 q → (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q := fun q hq ↦ .inr ⟨b1, by simp, hq⟩
  have nw1 : ∀ {o : Nat}, o + r ≤ 3072 → NoWrap (b1.1 + BitVec.ofNat 64 (8 * o)) (8 * r) := fun {o} ho ↦ by unfold NoWrap at N1 ⊢; rw [toNat_off N1 (by omega)]; omega
  have offF : ∀ {g' : Nat → BitVec 64} {q : BitVec 64}, FrB (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)).F g' q → ¬ InRange b1.1 b1.2 q := fun {g' q} hf hq ↦ by
    unfold FrB at hf
    have := hok.room
    exact (hok.off q ((hok.scrR q).2 (by omega))).2 (own1 q hq)
  have apF : ∀ {g' : Nat → BitVec 64} {o : Nat}, NoWrap (g' 17 + BitVec.ofNat 64 328) (8 * r) → (∀ i < 32, FrB (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)).F g' (g' 17 + BitVec.ofNat 64 328 + BitVec.ofNat 64 i)) →
      o + r ≤ 3072 → Apart (b1.1 + BitVec.ofNat 64 (8 * o)) (8 * r) (g' 17 + BitVec.ofNat 64 328) (8 * r) := fun {g' o} hN hf ho ↦
    ChunkWalk.apart_of (by omega) (by omega) fun i hi j hj e ↦ offF (hf j (by omega)) (e ▸ (inD ho hi).1)
  -- what a copy to the buffer keeps of `data` and of the rest
  have keepD : ∀ {g' : Nat → BitVec 64} {d0 d' : DataMem} {f : Nat → BitVec 64}, (∀ i < 32, FrB (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)).F g' (g' 17 + BitVec.ofNat 64 328 + BitVec.ofNat 64 i)) →
      (∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → d'.get? q = d0.get? q) → R0 d0 → DW b1 f d0 → R0 d' ∧ DW b1 f d' := fun hf hk hR hT ↦
    ⟨hB.mem _ _ (fun q hq ↦ hk q (hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩)) hR, wa_keep hT N1 (by omega) fun q hq ↦ hk q (own1 q hq)⟩
  have lowO : ∀ {g' : Nat → BitVec 64} q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → (g' 17).toNat + (L (pd b)).F = (rspOf m).toNat → ¬ ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (g' 17).toNat) := fun q hq hg hl ↦
    (hok.off q ((hok.scrR q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega))).2 hq
  have n0 : ∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → ¬ scratch m S q := fun q hq hs ↦ (hok.off q (LibcWitness.scratch_scratchRet hs)).2 hq
  have no : ∀ {env : Env} q, ¬ InLim env [] q := fun q ⟨_, h, _⟩ ↦ by cases h
  have stQ : ∀ {σ : List (Nat × Sym)} {X : Cut2} {g' : Nat → BitVec 64} {m' : MachineData}, (σ.all fun q ↦ q.1 == 84 || Nat.ble 110 q.1) = true → TP b1 s B Q g' → TP b1 s B Q (gOf σ (X.envAt k g' m')) := fun {σ X g' m'} hσ hT ↦ by
    have e : ∀ i < 110, i ≠ 84 → gOf σ (X.envAt k g' m') i = g' i := fun i h1 h2 ↦ ChunkWalk.gOf_none (by
      induction σ with
      | nil => rfl
      | cons q σ ih =>
        rw [List.all_cons, Bool.and_eq_true] at hσ
        have h3 : (i == q.1) = false := by
          have := hσ.1
          simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at this
          simp; omega
        rw [List.lookup_cons, h3]; exact ih hσ.2)
    exact ⟨hB.st _ _ (fun i h1 _ _ _ _ h5 _ ↦ e i h1 h5) hT.q, (e 85 (by decide) (by decide)).trans hT.g85⟩
  have lowE : ∀ {X : Cut2} {g' : Nat → BitVec 64} {m' : MachineData}, Q g' → (lowS z s).eval (X.envAt k g' m') = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + mid s)) := fun {X g' m'} hQ ↦ by
    have pe : ∀ (j o x : Nat), g' j = b1.1 + BitVec.ofNat 64 x → (pa (v j) o).eval (X.envAt k g' m') = b1.1 + BitVec.ofNat 64 (x + o) := fun j o x e ↦ by
      unfold pa; split
      · rename_i h; subst h; exact e
      · exact addP e rfl
    unfold lowS
    cases z
    · exact Eq.trans (pe 58 (8 * mid s) _ (hB.q58 _ hQ)) (by congr 2; omega)
    · exact Eq.trans (pe 56 (24 * 2 ^ s + 8 * mid s) _ (hB.q56 _ hQ)) (by congr 2; omega)
  have le84 : B + 3 * 2 ^ s + mid s + r ≤ 3072 := by omega
  have le85 : B + mid s + r ≤ 3072 := by omega
  have rd : ∀ {SS : SState} {X : Cut2} {g' : Nat → BitVec 64} {m0 : MachineData} {st1 : MachineState}, Match (X.envAt k g' m0) SS st1.data → SS.reg .rdx = some (.lit (rem s)) → (reg st1.data .rdx).toNat = 8 * r := fun hm c8 ↦ by
    rw [show reg _ .rdx = _ from hm.regs .rdx _ c8]; show (BitVec.ofNat 64 (rem s)).toNat = _; rw [toNat_ofNat_of (by omega)]; exact hrem
  -- `r` words from the buffer to `data`
  have put : ∀ {g' : Nat → BitVec 64} {d0 d1 d' : DataMem} {f u : Nat → BitVec 64} {o : Nat}, o + r ≤ 3072 → (∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → d1.get? q = d0.get? q) →
      (g' 17).toNat + (L (pd b)).F = (rspOf m).toNat → (∀ i < 8 * r, d'.get? (b1.1 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i) = d1.get? (g' 17 + BitVec.ofNat 64 328 + BitVec.ofNat 64 i)) →
      (∀ q, ¬ InRange (b1.1 + BitVec.ofNat 64 (8 * o)) (8 * r) q → ¬ ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (g' 17).toNat) → d'.get? q = d1.get? q) → R0 d0 → DW b1 f d0 → Fr g' u r d1 →
      R0 d' ∧ DW b1 (fun i ↦ if o ≤ i ∧ i < o + r then u (i - o) else f i) d' := fun {g' d0 d1 d' f u o} ho kO hg k2 k3 hR hT hF ↦ by
    have nr : ∀ q, InRange (b1.1 + BitVec.ofNat 64 (8 * o)) (8 * r) q → InRange b1.1 b1.2 q ∧ b1.1.toNat + 8 * o ≤ q.toNat ∧ q.toNat < b1.1.toNat + 8 * o + 8 * r := fun q hq ↦ by
      have := (inRange_iff (nw1 ho)).1 hq
      rw [toNat_off N1 (by omega)] at this
      exact ⟨(inRange_iff N1).2 (by omega), this⟩
    have N3 := (h.sg.blk b3 (by simp)).1
    refine ⟨hB.mem _ _ (fun q hq ↦ ?_) hR, fun i hi ↦ ?_⟩
    · have hq' : (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q := hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩
      refine (k3 q (fun hr ↦ ?_) (lowO q hq' hg)).trans (kO q hq')
      have h1 := (nr q hr).1
      rcases hq with hq | hq
      · exact ((h.sg.blk b1 (by simp)).2 q h1).2.2.1 hq
      · have e1 := (inRange_iff N1).1 h1
        have e2 := (inRange_iff N3).1 hq
        have := (List.pairwise_cons.1 h.sg2.apart).1 b1 (by simp)
        unfold Apart at this; omega
    · by_cases c1 : o ≤ i ∧ i < o + r
      · show WordAt _ _ 8 (if _ then _ else _ : BitVec 64).toNat
        rw [ite_eq_left c1]
        have := wa_copy hF k2 (i - o) (by omega)
        rwa [add_ofNat_add, show 8 * o + 8 * (i - o) = 8 * i by omega] at this
      · show WordAt _ _ 8 (if _ then _ else _ : BitVec 64).toNat
        rw [ite_eq_right c1]
        refine (hT i hi).of_agree fun j hj ↦ ?_
        obtain ⟨i1, i2⟩ := in_blk (i := i) N1 (by omega) hj
        exact (k3 _ (fun hr ↦ by have := (nr _ hr).2; omega) (lowO _ (own1 _ i1) hg)).trans (kO _ (own1 _ i1))
  -- the lower half's last words, to the buffer
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cT2 z s (pd b)) (fun g d ↦ (TP b1 s B Q g ∧ g 84 = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + mid s)) ∧
      ∀ j < r, g (110 + j) = w0 (B + mid s + j)) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (mid s) d ∧ Fr g (fun j ↦ w0 (B + 3 * 2 ^ s + mid s + j)) r d) g st) ?_ fun st1 ⟨g1, h1⟩ ↦ ?_
  · obtain ⟨f16, fN, fF, fB'⟩ := frameOk h hb hA
    obtain ⟨hT, ⟨hR, hW⟩, hFr⟩ := hA.p.p
    have hfb := hok.fb hA.fixed
    have nwF : NoWrap (g 17 + BitVec.ofNat 64 328) (8 * r) := by have := (fB' 0 (by decide)).2; unfold NoWrap at fN ⊢; rw [BitVec.add_zero] at this; omega
    refine C0.run s1 hA (by simp) noOwn (kT1 b z s h2) trivial ⟨⟨by cases z <;> rfl, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩
    simp only [cpE, Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, -⟩ := hck
    have r1 := rsp_base hA s1 hm c5
    have hQ' : TP b1 s B Q (gOf ((84, lowS z s) :: ldB 110) ((cT1 z s (pd b)).envAt k g st.data)) := stQ (by rfl) hT
    have e6 : reg st1.data .rdi = g 17 + BitVec.ofNat 64 328 := (hm.regs .rdi _ c6).trans (by
      show ((cT1 z s (pd b)).envAt k g st.data).base 0 + BitVec.ofNat 64 328 = _
      rw [Env.base_eq (b := g 17) (n := (L (pd b)).F + 8) (by show ((cT1 z s (pd b)).regions g)[0]? = _; rw [Cut.regions_get, s1.rs]; rfl)])
    refine Eventually.monoR (copyG hok hcl.con hcl.callLift hF2 f16 hA s1 (by simp) noOwn hm hpc c1 c2 c3 (by simp) c4 r1 e6 ((hm.regs .rsi _ c7).trans (lowE hT.q)) (rd hm c8) (by omega)
      (.inr ⟨328, 360, rfl, by decide, by omega, by omega, rfl⟩) (fun i hi ↦ .inr (.inl (own1 _ (inD le84 hi).1))) nwF (nw1 le84) (apart_symm (apF nwF (fun i hi ↦ (fB' i hi).1) le84)) (alias0 (by cases z <;> rfl))
      (fun d' ↦ by
        rw [show (cT2 z s (pd b)).bounds = fB by cases z <;> rfl]
        exact fBd h hb s2 (fun j h1 h2 ↦ (ChunkWalk.gOf_low c4 _ h2).trans (hA.p.con j h1 h2)) (hA.fixed.of_low fun j hj ↦ ChunkWalk.gOf_low c4 _ (show j < 50 by omega)))
      (M := fun g d ↦ (TP b1 s B Q g ∧ g 84 = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + mid s)) ∧
        ∀ j < r, g (110 + j) = w0 (B + mid s + j)) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (mid s) d ∧ Fr g (fun j ↦ w0 (B + 3 * 2 ^ s + mid s + j)) r d)
      fun d' k1 k2 k3 ↦ ?_) fun _ h ↦ ⟨_, h⟩
    have kO : ∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ k1 q (n0 q hq) (no q)
    have kO2 : ∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → d'.get? q = st.data.dmem.get? q := fun q hq ↦ (k3 q (fun hr ↦ by
      have := (inRange_iff nwF).1 hr
      obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
      have hf := (fB' i (by omega)).1
      unfold FrB at hf
      have := hok.room
      exact (hok.off _ ((hok.scrR _).2 (by omega))).2 hq) (lowO q hq hfb)).trans (kO q hq)
    refine ⟨⟨hQ', lowE hT.q, fun j hj ↦ ?_⟩, keepD (fun i hi ↦ (fB' i hi).1) kO2 hR hW, ?_⟩
    · have : gOf ((84, lowS z s) :: ldB 110) ((cT1 z s (pd b)).envAt k g st.data) (110 + j) = (Sym.load 0 (328 + 8 * j) 8).eval ((cT1 z s (pd b)).envAt k g st.data) := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
      exact this.trans (frLoad s1 hFr hj)
    · have h17 : gOf ((84, lowS z s) :: ldB 110) ((cT1 z s (pd b)).envAt k g st.data) 17 = g 17 := rfl
      show WA (_ + _) _ _ _
      rw [h17]
      refine wa_copy (a := b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + mid s))) (d := st1.data.dmem) (fun j hj ↦ ?_) k2
      have hj' := hW (B + 3 * 2 ^ s + mid s + j) (by omega)
      rw [show B + 3 * 2 ^ s + mid s + j = B + 3 * 2 ^ s + (mid s + j) by omega, (bw_rest (by omega) (by omega)).2] at hj'
      rw [add_ofNat_add, show 8 * (B + 3 * 2 ^ s + mid s) + 8 * j = 8 * (B + 3 * 2 ^ s + (mid s + j)) by omega, show B + 3 * 2 ^ s + mid s + j = B + 3 * 2 ^ s + (mid s + j) by omega]
      exact hj'.of_agree fun o ho ↦ kO _ (own1 _ (in_blk N1 (by omega) ho).1)
  -- the sums, to the upper half
  clear hA
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cT3 z s (pd b)) (fun g d ↦ (TP b1 s B Q g ∧ g 84 = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + mid s)) ∧
      ∀ j < r, g (114 + j) = w0 (B + 3 * 2 ^ s + mid s + j) ^^^ w0 (B + mid s + j) ∧ g (118 + j) = w0 (B + 3 * 2 ^ s + mid s + j)) ∧
      R0 d ∧ DW b1 (fun i ↦ if B + mid s ≤ i ∧ i < B + mid s + r then w0 (B + 3 * 2 ^ s + mid s + (i - (B + mid s))) ^^^ w0 (B + mid s + (i - (B + mid s))) else bw w0 t B (3 * 2 ^ s) (mid s) i) d) g st) ?_ fun st2 ⟨g2, h2'⟩ ↦ ?_
  · obtain ⟨f16, fN, fF, fB'⟩ := frameOk h hb h1
    obtain ⟨⟨hT, g84, g110⟩, ⟨hR, hW⟩, hFr⟩ := h1.p.p
    have hfb := hok.fb h1.fixed
    have nwF : NoWrap (g1 17 + BitVec.ofNat 64 328) (8 * r) := by have := (fB' 0 (by decide)).2; unfold NoWrap at fN ⊢; rw [BitVec.add_zero] at this; omega
    refine C0.run s2 h1 (by simp) noOwn (kT2 b z s h2) trivial ⟨⟨by cases z <;> rfl, fun _ SS st3 hm hck hpc ↦ ?_⟩, trivial⟩
    simp only [cpE, Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hck
    have r1 := rsp_base h1 s2 hm c5
    let env := (cT2 z s (pd b)).envAt k g1 st1.data
    let σ : List (Nat × Sym) := ldB 118 ++ (List.range 4).map fun j ↦ (114 + j, .bin .xor .W64 (.load 0 (328 + 8 * j) 8) (v (110 + j)))
    have hQ' : TP b1 s B Q (gOf σ env) := stQ (by rfl) hT
    have e7 : reg st3.data .rsi = g1 17 + BitVec.ofNat 64 328 := (hm.regs .rsi _ c7).trans (by
      show env.base 0 + BitVec.ofNat 64 328 = _
      rw [Env.base_eq (b := g1 17) (n := (L (pd b)).F + 8) (by show ((cT2 z s (pd b)).regions g1)[0]? = _; rw [Cut.regions_get, s2.rs]; rfl)])
    have sums : ∀ j < r, (Sym.bin .xor .W64 (.load 0 (328 + 8 * j) 8) (v (110 + j))).eval env = w0 (B + 3 * 2 ^ s + mid s + j) ^^^ w0 (B + mid s + j) := fun j hj ↦ by
      show BinOp.apply .xor .W64 _ (g1 (110 + j)) = _
      rw [xor64, frLoad s2 hFr hj, g110 j hj]
    have hF3 := frStore s2 fF hm c9 (n := r) (by omega) sums
    refine Eventually.monoR (copyG hok hcl.con hcl.callLift hF2 f16 h1 s2 (by simp) noOwn hm hpc c1 c2 c3 (by simp) c4 r1 ((hm.regs .rdi _ c6).trans hT.g85) e7 (rd hm c8) (by omega)
      (.inl ⟨rfl, rfl, fun i hi ↦ own1 _ (inD le85 hi).1⟩) (fun i hi ↦ .inr (.inr (fB' i (by omega)).1)) (nw1 le85) nwF (apF nwF (fun i hi ↦ (fB' i hi).1) le85) (alias0 (by cases z <;> rfl))
      (fun d' ↦ by
        rw [show (cT3 z s (pd b)).bounds = fB by cases z <;> rfl]
        exact fBd h hb s3 (fun j h1' h2 ↦ (ChunkWalk.gOf_low c4 _ h2).trans (h1.p.con j h1' h2)) (h1.fixed.of_low fun j hj ↦ ChunkWalk.gOf_low c4 _ (show j < 50 by omega)))
      (M := fun g d ↦ (TP b1 s B Q g ∧ g 84 = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + mid s)) ∧
        ∀ j < r, g (114 + j) = w0 (B + 3 * 2 ^ s + mid s + j) ^^^ w0 (B + mid s + j) ∧ g (118 + j) = w0 (B + 3 * 2 ^ s + mid s + j)) ∧
        R0 d ∧ DW b1 (fun i ↦ if B + mid s ≤ i ∧ i < B + mid s + r then w0 (B + 3 * 2 ^ s + mid s + (i - (B + mid s))) ^^^ w0 (B + mid s + (i - (B + mid s))) else bw w0 t B (3 * 2 ^ s) (mid s) i) d)
      fun d' k1 k2 k3 ↦ ⟨⟨hQ', g84, fun j hj ↦ ?_⟩, put (g' := g1) le85 (fun q hq ↦ k1 q (n0 q hq) (no q)) hfb k2 k3 hR hW hF3⟩) fun _ h ↦ ⟨_, h⟩
    have e1 : gOf σ env (114 + j) = (Sym.bin .xor .W64 (.load 0 (328 + 8 * j) 8) (v (110 + j))).eval env ∧ gOf σ env (118 + j) = (Sym.load 0 (328 + 8 * j) 8).eval env := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    exact ⟨e1.1.trans (sums j hj), e1.2.trans (frLoad s2 hFr hj)⟩
  -- the products, to the lower half
  clear h1
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cT4 z s (pd b)) (fun g d ↦ Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (3 * 2 ^ s) d) g st) ?_ fun st3 ⟨g3, h3⟩ ↦ ?_
  · obtain ⟨f16, fN, fF, fB'⟩ := frameOk h hb h2'
    obtain ⟨⟨hT, g84, g114⟩, hR, hW⟩ := h2'.p.p
    have hfb := hok.fb h2'.fixed
    have nwF : NoWrap (g2 17 + BitVec.ofNat 64 328) (8 * r) := by have := (fB' 0 (by decide)).2; unfold NoWrap at fN ⊢; rw [BitVec.add_zero] at this; omega
    refine C0.run s3 h2' (by simp) noOwn (kT3 b z s h2) trivial ⟨⟨by cases z <;> rfl, fun _ SS st3 hm hck hpc ↦ ?_⟩, trivial⟩
    simp only [cpE, Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hck
    have r1 := rsp_base h2' s3 hm c5
    have e7 : reg st3.data .rsi = g2 17 + BitVec.ofNat 64 328 := (hm.regs .rsi _ c7).trans (by
      show ((cT3 z s (pd b)).envAt k g2 st2.data).base 0 + BitVec.ofNat 64 328 = _
      rw [Env.base_eq (b := g2 17) (n := (L (pd b)).F + 8) (by show ((cT3 z s (pd b)).regions g2)[0]? = _; rw [Cut.regions_get, s3.rs]; rfl)])
    have hF3 := frStore s3 fF hm c9 (n := r) (by omega) (v := fun j ↦ rp (w0 (B + 3 * 2 ^ s + mid s + j) ^^^ w0 (B + mid s + j)) t ^^^ w0 (B + 3 * 2 ^ s + mid s + j)) fun j hj ↦
      pT_eval (env := (cT3 z s (pd b)).envAt k g2 st2.data) (by omega) (fun i _ e ↦ by subst e; exact (g114 i hj).1) (g114 j hj).2 (hB.q78 _ hT.q)
    refine Eventually.monoR (copyG hok hcl.con hcl.callLift hF2 f16 h2' s3 (by simp) noOwn hm hpc c1 c2 c3 (by simp) c4 r1 ((hm.regs .rdi _ c6).trans g84) e7 (rd hm c8) (by omega)
      (.inl ⟨rfl, rfl, fun i hi ↦ own1 _ (inD le84 hi).1⟩) (fun i hi ↦ .inr (.inr (fB' i (by omega)).1)) (nw1 le84) nwF (apF nwF (fun i hi ↦ (fB' i hi).1) le84) (alias0 (by cases z <;> rfl))
      (fun d' ↦ by rw [show (cT4 z s (pd b)).bounds = [] by cases z <;> rfl]; simp)
      (M := fun g d ↦ Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (3 * 2 ^ s) d)
      fun d' k1 k2 k3 ↦ ?_) fun _ h ↦ ⟨_, h⟩
    obtain ⟨p1, p2⟩ := put (g' := g2) le84 (fun q hq ↦ k1 q (n0 q hq) (no q)) hfb k2 k3 hR hW hF3
    refine ⟨hB.st _ _ (fun _ _ _ _ _ _ _ _ ↦ rfl) hT.q, p1, fun i hi ↦ ?_⟩
    have e : bw w0 t B (3 * 2 ^ s) (3 * 2 ^ s) i = if B + 3 * 2 ^ s + mid s ≤ i ∧ i < B + 3 * 2 ^ s + mid s + r then
        rp (w0 (B + 3 * 2 ^ s + mid s + (i - (B + 3 * 2 ^ s + mid s))) ^^^ w0 (B + mid s + (i - (B + 3 * 2 ^ s + mid s)))) t ^^^ w0 (B + 3 * 2 ^ s + mid s + (i - (B + 3 * 2 ^ s + mid s)))
        else if B + mid s ≤ i ∧ i < B + mid s + r then w0 (B + 3 * 2 ^ s + mid s + (i - (B + mid s))) ^^^ w0 (B + mid s + (i - (B + mid s))) else bw w0 t B (3 * 2 ^ s) (mid s) i := by
      unfold bw
      by_cases c1 : B + 3 * 2 ^ s + mid s ≤ i ∧ i < B + 3 * 2 ^ s + mid s + r
      · rw [ite_eq_left c1, ite_eq_right (by omega), ite_eq_left (by omega), show B + 3 * 2 ^ s + mid s + (i - (B + 3 * 2 ^ s + mid s)) = i by omega,
          show B + mid s + (i - (B + 3 * 2 ^ s + mid s)) = i - 3 * 2 ^ s by omega, BitVec.xor_comm (w0 i) (w0 (i - 3 * 2 ^ s))]
      · rw [ite_eq_right c1]
        by_cases c2 : B + mid s ≤ i ∧ i < B + mid s + r
        · rw [ite_eq_left c2, ite_eq_left (by omega), show B + 3 * 2 ^ s + mid s + (i - (B + mid s)) = i + 3 * 2 ^ s by omega, show B + mid s + (i - (B + mid s)) = i by omega, BitVec.xor_comm]
        · rw [ite_eq_right c2]
          by_cases c3 : B ≤ i ∧ i < B + 3 * 2 ^ s
          · rw [ite_eq_left c3, ite_eq_left (by omega)]
          · by_cases c4 : B + 3 * 2 ^ s ≤ i ∧ i < B + 3 * 2 ^ s + 3 * 2 ^ s
            · rw [ite_eq_right c3, ite_eq_left c4, ite_eq_right (by omega), ite_eq_left (by omega)]
            · rw [ite_eq_right c3, ite_eq_right c4, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]; exact p2 i hi
  obtain ⟨hQ, hM⟩ := h3.p.p
  refine C0.run s4 h3 (by simp) noOwn (kT4 b z s h2) trivial ⟨⟨trivial, fun _ SS st4 hm hck hpc ↦ ?_⟩, trivial⟩
  refine .done _ (goZ C0 hB h3 s4 noOwn hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hQ fun hk ↦ ?_)
  have ks := keep0 h hk
  exact ⟨hB.mem _ _ (fun q hq ↦ ks q (hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩)) hM.1, wa_keep hM.2 N1 (by omega) fun q hq ↦ ks q (.inr ⟨b1, by simp, hq⟩)⟩

/-- **The upper half's last words, to the buffer**, and the rest of the block: from a cut whose walk left `mid s` words of each half done. -/
theorem toTail (h2 : s < 2) {ownX : List (Nat × Nat)} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) [] ownX X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownX g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data)
    (hpc : Stop.Ok (X.envAt k g st.data) k st' (.call "memcpy" (cT1 z s (pd b)).i)) {cs : List (SBool × Bool)} {lim : List (Nat × Nat × Nat)} {y : SState → Bool}
    (hck : (cpE (pd b) X (cT1 z s (pd b)) (σT s) buf (.ptr 0 328) (pa (v 56) (8 * mid s)) (rem s) cs lim y).chk SS = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n) (hQ : Q g)
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → R0 st'.data.dmem ∧ DW b1 (bw w0 t B (3 * 2 ^ s) (mid s)) st'.data.dmem) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st' := by
  have hcl := h.cl2 (ids := ids) (tb := tb) b
  have hok := hcl.ok h.sg2
  have hle := hB.le
  have z1 := h.z1
  have N1 := (h.sg.blk b1 (by simp)).1
  have hF2 : (L (pd b)).F + rt.budget ≤ S := by have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
                                                omega
  obtain ⟨f16, fN, fF, fB'⟩ := frameOk h hb hA
  have hmid : mid s = 3 * 2 ^ s / 4 * 4 := rfl
  have hrem : rem s = 8 * (3 * 2 ^ s - mid s) := by unfold rem; omega
  have hr0 : 0 < 3 * 2 ^ s - mid s ∧ 3 * 2 ^ s - mid s ≤ 3 ∧ mid s ≤ 3 * 2 ^ s := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> decide
  have s1 : Shape (L (pd b)) [] [] (cT1 z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have e85 : gOf (σT s) (X.envAt k g st.data) 85 = b1.1 + BitVec.ofNat 64 (8 * (B + mid s)) := by
    show (pa (v 56) (8 * mid s)).eval _ = _
    unfold pa; split
    · rename_i h0; exact Eq.trans (hB.q56 _ hQ) (by congr 2; omega)
    · exact Eq.trans (addP (hB.q56 _ hQ) rfl) (by congr 2; omega)
  have hQ' : Q (gOf (σT s) (X.envAt k g st.data)) := hB.st _ _ (fun i _ _ _ _ _ _ h5 ↦ ChunkWalk.gOf_none (by simp [σT, List.lookup, beq_eq_false_iff_ne.mpr h5])) hQ
  simp only [cpE, Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, -⟩ := hck
  have r1 := rsp_base hA sX hm c5
  have hfb := hok.fb hA.fixed
  obtain ⟨r, hr⟩ : ∃ r, 3 * 2 ^ s - mid s = r := ⟨_, rfl⟩
  rw [hr] at hr0 hrem
  have nwF : NoWrap (g 17 + BitVec.ofNat 64 328) (8 * r) := by have := (fB' 0 (by decide)).2; unfold NoWrap at fN ⊢; rw [BitVec.add_zero] at this; omega
  have nw1 : NoWrap (b1.1 + BitVec.ofNat 64 (8 * (B + mid s))) (8 * r) := by unfold NoWrap at N1 ⊢; rw [toNat_off N1 (by omega)]; omega
  have inD : ∀ i < 8 * r, InRange b1.1 b1.2 (b1.1 + BitVec.ofNat 64 (8 * (B + mid s)) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [add_ofNat_add, inRange_iff N1, toNat_off N1 (by omega)]; omega
  have e6 : reg st'.data .rdi = g 17 + BitVec.ofNat 64 328 := (hm.regs .rdi _ c6).trans (by
    show (X.envAt k g st.data).base 0 + BitVec.ofNat 64 328 = _
    rw [Env.base_eq (b := g 17) (n := (L (pd b)).F + 8) (by show (X.regions g)[0]? = _; rw [Cut.regions_get, sX.rs]; rfl)])
  have hFO : ∀ {q : BitVec 64}, FrB (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)).F g q → ¬ (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q := fun hf hq ↦ by
    unfold FrB at hf
    have := hok.room
    exact (hok.off _ ((hok.scrR _).2 (by omega))).2 hq
  refine Eventually.bindR (copyG hok hcl.con hcl.callLift hF2 f16 hA sX (by simp) hoX hm hpc c1 c2 c3 hlim c4 r1 e6 ((hm.regs .rsi _ c7).trans e85) (n := 8 * r)
    (by rw [show reg st'.data .rdx = _ from hm.regs .rdx _ c8]; show (BitVec.ofNat 64 (rem s)).toNat = _; rw [toNat_ofNat_of (by omega)]; exact hrem) (by omega)
    (.inr ⟨328, 360, rfl, by decide, by omega, by omega, rfl⟩) (fun i hi ↦ .inr (.inl (.inr ⟨b1, by simp, inD i hi⟩))) nwF nw1
    (ChunkWalk.apart_of (by omega) (by omega) fun i hi j hj e ↦ hFO (fB' i (by omega)).1 (e ▸ .inr ⟨b1, by simp, inD j hj⟩)) (fun d' q hq ↦ by rw [show (cT1 z s (pd b)).aliases = [] by cases z <;> rfl] at hq; cases hq)
    (fun d' ↦ by
      rw [show (cT1 z s (pd b)).bounds = fB by cases z <;> rfl]
      exact fBd h hb s1 (fun j h1 h2 ↦ (ChunkWalk.gOf_low c4 _ h2).trans (hA.p.con j h1 h2)) (hA.fixed.of_low fun j hj ↦ ChunkWalk.gOf_low c4 _ (show j < 50 by omega)))
    (M := fun g d ↦ TP b1 s B Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (mid s) d ∧ Fr g (fun j ↦ w0 (B + mid s + j)) (3 * 2 ^ s - mid s) d)
    fun d' k1 k2 k3 ↦ ?_) fun _ h1 ↦ tails hp h hb hS hB h2 h1
  obtain ⟨hR, hT⟩ := mem k1
  have kO : ∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → d'.get? q = st'.data.dmem.get? q := fun q hq ↦ k3 q (fun hr ↦ by
    have := (inRange_iff nwF).1 hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
    exact hFO (fB' i (by omega)).1 hq) fun hl ↦ (hok.off q ((hok.scrR q).2 (by omega))).2 hq
  refine ⟨⟨hQ', e85⟩, ⟨hB.mem _ _ (fun q hq ↦ kO q (hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩)) hR, wa_keep hT N1 (by omega) fun q hq ↦ kO q (.inr ⟨b1, by simp, hq⟩)⟩, ?_⟩
  show WA (gOf (σT s) (X.envAt k g st.data) 17 + _) _ _ _
  rw [show gOf (σT s) (X.envAt k g st.data) 17 = g 17 from rfl, hr]
  refine wa_copy (a := b1.1 + BitVec.ofNat 64 (8 * (B + mid s))) (fun j hj ↦ ?_) k2
  have := hT (B + (mid s + j)) (by omega)
  rw [(bw_rest (by omega) (by omega)).1] at this
  rw [add_ofNat_add, show 8 * (B + mid s) + 8 * j = 8 * (B + (mid s + j)) by omega, show B + mid s + j = B + (mid s + j) by omega]; exact this

/-- **The product at step `1`**: one turn, and the last two words. -/
theorem tail1 (h1 : s = 1) (hA : AT2 A D c m S k b b1 b2 b3 d (cM z s (pd b)) (fun g d ↦ (Q g ∧ Pl2 b1 B (3 * 2 ^ s) 0 g ∧ g 60 = BitVec.ofNat 64 0 ∧ g 61 = BitVec.ofNat 64 0) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) 0 d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have hle := hB.le
  have hM : Shape (L (pd b)) [] [(57, 8 * 4), (59, 8 * 4)] (cM z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨hQ, hP, g60, g61⟩, hR, hT⟩ := hA.p.p
  have h6 : 3 * 2 ^ s = 6 := by rw [h1]; rfl
  have hO := pl2Own h hP (n := 4) (by decide) (by omega) hle
  have hload := fun l hl ↦ loadB (k := k) (st := st) hM hP (n := 4) (by omega) hle hT (l := l) hl
  have e60 : (lp (v 60) 1).eval ((cM z s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (0 + 1) := add_eval (env := (cM z s (pd b)).envAt k g st.data) (s := v 60) g60 rfl
  have cm : (moreM s).eval ((cM z s (pd b)).envAt k g st.data) = !decide (3 * 2 ^ s / 4 = 1) := congrArg (!·) (eq_eval (env := (cM z s (pd b)).envAt k g st.data) (s := .lit (3 * 2 ^ s / 4)) rfl e60 (by omega) (by omega))
  refine C0.run hM hA (by simp) hO (kM b z s hB.hs (by omega)) ⟨?_, ?_, trivial⟩ ⟨⟨trivial, fun ⟨c1, _⟩ ↦ ?_⟩, ?_, trivial⟩
  · exact (eq_eval (env := (cM z s (pd b)).envAt k g st.data) (s := .lit (3 * 2 ^ s / 4 + 1)) rfl (s' := v 60) g60 (by omega) (by omega)).trans (decide_eq_false (by omega))
  · exact (eq_eval (env := (cM z s (pd b)).envAt k g st.data) (s := .lit (3 * 2 ^ s / 4)) rfl (s' := v 60) g60 (by omega) (by omega)).trans (decide_eq_false (by omega))
  · have c1 := cm.symm.trans c1
    rw [show 3 * 2 ^ s / 4 = 1 by omega] at c1; simp at c1
  · rw [ite_eq_left (show s < 2 by omega)]
    refine ⟨by cases z <;> rfl, fun _ SS st' hm hck hpc ↦ toTail hp h hb hS hB (by omega) hA hM hO hm hpc hck (limB hM) hQ fun hk ↦ ?_⟩
    have h4 : xM SS = true := by simp only [cpE, Bool.and_eq_true] at hck; exact hck.2
    have := turnB (lim := l2 32) h hM hP (n := 4) (by decide) (by omega) hle hT hm ((Bool.and_eq_true _ _).mp h4).1
      (fun l hl ↦ by
        obtain ⟨l1, l2⟩ := hload l hl
        show BinOp.apply .xor .W64 _ _ = _
        rw [xor64, l1, l2, BitVec.xor_comm]
        exact (bw_next (by omega) (by omega)).1.symm)
      (.inl ⟨rfl, ((Bool.and_eq_true _ _).mp h4).2, fun l hl ↦ by
        obtain ⟨l1, l2⟩ := hload l hl
        rw [pM_eval hl l1 l2 (hB.q78 g hQ)]
        exact (bw_next (by omega) (by omega)).2.symm⟩) hk
    rw [show mid s = 0 + 4 by rw [h1]; rfl]
    exact ⟨hB.mem _ _ this.2 hR, this.1⟩

#guard_axioms tail1

end

end

end ProverX64V3Clmul.Whir.FillStrips
