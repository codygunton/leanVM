module

public import ProverX64V3Clmul.Whir.InducePacked.Store

/-!
# `induce_basis`' packed weights: a chunk

`packs`: the packs of a chunk. `turn`: one chunk.
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure0Closure0Closure02
open ProverAsm.Model.Whir.Induce (scaledWeight)
open ProverAsm.Field.Lanes (tab0 tab1 tabV rp)

public section

variable {A : InducePackedAt} {weights : List E} {high : Array K} {m lo t p q : Nat}

section
variable [Host] {c : Claim} {m0 : MachineData} {S k : Nat} {g : Nat → BitVec 64} {st : MachineState} {dT : DataMem} {a b : Nat}
  {tr : MachineState → (MachineState → Prop) → Prop}

section
variable (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A weights high m lo c m0 S).Rd (Cx A weights high m lo c m0 S).Wr Host.exe s P → tr s P)
  (h : Ok L.F (Cx A weights high m lo c m0 S)) (hN : Nums A weights high m lo) (hC : ConOk (Cx A weights high m lo c m0 S) L (Gj A weights high m lo))
include hp hl h hN hC

/-- **The blocks of a pack**, from weight `q` on. -/
theorem blocks (ht : t < 2 ^ (m - lo)) (hpG : p < Gr weights) (hst : c.start ≤ t) (hsp : t < c.stop) : ∀ r q g st, q + r = 7 →
    At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH (bC q)
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a b (Bk A weights high m lo t p q)) g st →
    Eventually tr (fun st' ↦ ∃ g', At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cS
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a b (Sk A weights high m lo t p)) g' st') st := by
  intro r
  induction r with
  | zero =>
    intro q g st hq hA
    refine (block hp hl h hN hC ht hpG hst hsp (by omega) hA).monoR fun st' ⟨g', h'⟩ ↦ ?_
    rcases h' with ⟨h1, -⟩ | h'
    · omega
    · exact ⟨g', h'⟩
  | succ r ih =>
    intro q g st hq hA
    refine Eventually.bindR (block hp hl h hN hC ht hpG hst hsp (by omega) hA) fun st' ⟨g', h'⟩ ↦ ?_
    rcases h' with ⟨-, h'⟩ | h'
    · exact ih (q + 1) g' st' (by omega) h'
    · exact .done _ ⟨g', h'⟩

/-- **The packs of a chunk**, from pack `p` on. -/
theorem packs (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64) : ∀ r p g st, p + r + 1 = Gr weights →
    At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cG
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + p) (Pk A weights t p)) g st →
    Eventually tr (fun st' ↦ ∃ g',
      (t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cH
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + Gr weights) fun g ↦ g 50 = BitVec.ofNat 64 (t + 1)) g' st') ∨
      (t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cX
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + Gr weights) fun _ ↦ True) g' st')) st := by
  -- one pack
  have one : ∀ p g st, p < Gr weights → At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cG
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + p) (Pk A weights t p)) g st →
      Eventually tr (fun st' ↦ ∃ g', At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cS
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + p) (Sk A weights high m lo t p)) g' st') st := by
    intro p g st hpG hA
    have hP := hA.p.q
    have hc := hA.p.con
    have hlen := hN.len
    have hlv : 8 * p + 0 < weights.length := by unfold Gr at hpG; omega
    refine walkAt hp hl h hC sG hA (by simp) (by simp) wG (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · unfold okG at hk; split at hk
      · rename_i i hs; exact .inl ⟨i, hs⟩
      · cases hk
    unfold okG at hk
    split at hk
    · rename_i i hs
      have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with hk | ⟨rfl, hk⟩
      · have h0 : (liveS 0).eval (cG.envAt k g st.data) = false := isDead_eval hcs hk
        rw [live_eval (by decide) hP.g54 (hc 29 (by decide) (by decide)) (by omega) (by omega)] at h0
        exact absurd hlv (of_decide_eq_false h0)
      · obtain ⟨g1, g2, g3⟩ := places (env := cG.envAt k g st.data) hN ht hc hP (by decide) hlv (σ := placeS 0) rfl rfl rfl
        have hB : Bk A weights high m lo t p 0 (gOf (placeS 0) (cG.envAt k g st.data)) :=
          ⟨pk_keep place_keep hP, hlv, g1, g2, g3, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
        refine blocks hp hl h hN hC ht hpG hst hsp 7 0 _ st' rfl (step h hC hA sG (sB 0) hm hpc hk (blockRd hN ht hlv g1 g2) (by simp)
          (blockAl hN ht hlv (by decide) (fun j h1 h2 ↦ ?_) hB) (fun _ hq ↦ by cases hq) hB)
        refine (gOf_low ?_ _ h2).trans (hc j h1 h2)
        simp only [edgeB, Bool.and_eq_true] at hk
        exact hk.1.2
    · cases hk
  intro r
  induction r with
  | zero =>
    intro p g st hr hA
    refine Eventually.bindR (one p g st (by omega) hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine (store hp hl h hN hC ht (by omega) hst hsp hsl h1).monoR fun st2 ⟨g2, h2⟩ ↦ ⟨g2, ?_⟩
    rcases h2 with ⟨e, -⟩ | ⟨e, e', h2⟩ | ⟨e, e', h2⟩
    · omega
    · rw [e] at h2; exact .inl ⟨e', h2⟩
    · rw [e] at h2; exact .inr ⟨e', h2⟩
  | succ r ih =>
    intro p g st hr hA
    refine Eventually.bindR (one p g st (by omega) hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine Eventually.bindR (store hp hl h hN hC ht (by omega) hst hsp hsl h1) fun st2 ⟨g2, h2⟩ ↦ ?_
    rcases h2 with ⟨-, h2⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact ih (p + 1) g2 st2 (by omega) h2
    · omega
    · omega

/-- **One chunk.** -/
theorem turn (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64)
    (hA : At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cH
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t) fun g ↦ g 50 = BitVec.ofNat 64 t) g st) :
    Eventually tr (fun st' ↦ ∃ g',
      (t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cH
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + Gr weights) fun g ↦ g 50 = BitVec.ofNat 64 (t + 1)) g' st') ∨
      (t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cX
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + Gr weights) fun _ ↦ True) g' st')) st := by
  obtain ⟨hch, hG0, hfit⟩ := hN.chunk ht
  have hfits := hN.fits
  have hGn : Gr weights ≤ Gr weights * 2 ^ (m - lo) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hcnt : (Gr weights * 2 ^ (m - lo) + Gr weights - 1) / Gr weights = 2 ^ (m - lo) := by
    rw [ceil_eq hG0, Nat.mul_div_cancel_left _ hG0, Nat.mul_mod_right]; rfl
  refine Eventually.bindR (boundsCode.bounds (Q := fun g ↦ g 50 = BitVec.ofNat 64 t) hp hl h hC hG0 (show Gr weights < 2 ^ 64 by omega)
    (show Gr weights * 2 ^ (m - lo) < 2 ^ 64 by omega) rfl rfl (fun g j v hj hg ↦ (setG_ne (by omega)).trans hg) (t := t) ?_ (fun _ h ↦ h) hA)
    fun st1 ⟨g1, h1⟩ ↦ ?_
  · show t < (Gr weights * 2 ^ (m - lo) + Gr weights - 1) / Gr weights
    rw [hcnt]; exact ht
  have h1 : At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cC
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t) fun g ↦ g 50 = BitVec.ofNat 64 t) g1 st1 := h1
  have hc := h1.p.con
  have g50 : g1 50 = _ := h1.p.q
  have g23 : g1 23 = A.base := hc 23 (by decide) (by decide)
  have g24 : g1 24 = BitVec.ofNat 64 (Gr weights) := hc 24 (by decide) (by decide)
  have g25 : g1 25 = BitVec.ofNat 64 (Gr weights * 2 ^ (m - lo)) := hc 25 (by decide) (by decide)
  let env := cC.envAt k g1 st1.data
  have ewt : wtS.eval env = BitVec.ofNat 64 (Gr weights * t) := by
    show BinOp.apply .mul .W64 (g1 24) (g1 50) = _
    rw [mul64, g24, g50, ← BitVec.ofNat_mul]
  have hrest : Gr weights * 2 ^ (m - lo) - Gr weights * t < 2 ^ 64 := by omega
  have er : restS.eval env = BitVec.ofNat 64 (Gr weights * 2 ^ (m - lo) - Gr weights * t) := by
    show BinOp.apply .sub .W64 (g1 25) (wtS.eval env) = _
    rw [sub64, g25, ewt]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub (by rw [toNat_ofNat_of (by omega)]; omega), toNat_ofNat_of (by omega), toNat_ofNat_of hrest]
  have el : lenS.eval env = BitVec.ofNat 64 (Gr weights) := by
    have e1 : (SBool.cmp .ult .W64 restS (.var 24)).eval env = false := by
      rw [ev_ult, er, show (Sym.var 24).eval env = _ from g24, toNat_ofNat_of hrest, toNat_ofNat_of (by omega)]
      exact decide_eq_false (by omega)
    show (if (!(SBool.cmp .ult .W64 restS (.var 24)).eval env) = true then g1 24 else restS.eval env) = _
    rw [e1]; exact g24
  have epk : ∀ (i : Sym) (v : Nat), i.eval env = BitVec.ofNat 64 v → (packsS i).eval env = BitVec.ofNat 64 (192 * v) := fun i v hv ↦ by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (i.eval env) (BinOp.apply .mul .W64 (i.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6) = _
    rw [shl64 _ (by decide), add64, mul64, hv, BitVec.shiftLeft_eq_mul_twoPow, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
      show BitVec.twoPow 64 6 = BitVec.ofNat 64 64 by decide, ← BitVec.ofNat_mul]
    congr 1; omega
  have e51 : firstS.eval env = A.base + BitVec.ofNat 64 (192 * (Gr weights * t)) := by
    show BinOp.apply .add .W64 (g1 23) ((packsS wtS).eval env) = _
    rw [add64, g23, epk _ _ ewt]
  refine walkAt hp hl h hC sC h1 (by simp) (by simp) wC (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · unfold okC at hk; split at hk
    · rename_i i hs; exact .inl ⟨i, hs⟩
    · cases hk
  unfold okC at hk
  split at hk
  · rename_i i hs
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with hk | ⟨rfl, hk⟩
    · exfalso
      have e : fullS.eval env = false := conds_mem hcs hk
      rw [fullS, SBool.eval, ev_eq] at e
      have e : (!decide (BinOp.apply .and .W64 (lenS.eval env) (lenS.eval env) = BitVec.ofNat 64 0)) = false := e
      rw [and64, BitVec.and_self, el, Bool.not_eq_false', decide_eq_true_eq] at e
      have := ofNat_inj (by omega) (by decide) e
      omega
    · refine packs hp hl h hN hC ht hst hsp hsl (Gr weights - 1) 0 _ st' (by omega) (step h hC h1 sC sG hm hpc hk (by simp) (by simp) (fun _ hq ↦ by cases hq)
        (fun _ hq ↦ by cases hq) ⟨g50, e51, ?_, rfl, rfl⟩)
      show BinOp.apply .add .W64 (firstS.eval env) ((packsS lenS).eval env) = _
      rw [add64, e51, epk _ _ el, add_ofNat_add, ← Nat.mul_add]
  · cases hk

end

end

end

end ProverX64V3Clmul.Whir.InducePacked
