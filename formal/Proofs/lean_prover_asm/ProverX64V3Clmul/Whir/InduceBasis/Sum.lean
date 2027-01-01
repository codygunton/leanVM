module

public import ProverX64V3Clmul.Whir.InduceBasis.Blocks

/-!
# `induce_basis`' outputs: one output

- `outStart`: from an output's start to its first group. `accs`: a group's eight products go into the accumulators. `limbs`: after the last group the
  stored words are the limbs of the dot.
- `group`, `output`: one group; all groups of an output, up to the next output, the claim's next chunk or the epilogue.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure1Closure0Closure02
open ProverAsm.Model.Whir.Induce (Weights8 dotBase)
open ProverAsm.Field.Lanes (red pl ph)

public section

variable {A : InduceBasisAt} {packed : Array Weights8} {low : Array K} {G m lo t d n : Nat}

/-! ## The products of a group -/

theorem xs_eight (f : Nat → BitVec 64) (i : Nat) :
    xs f (8 * (i + 1)) = xs f (8 * i) ^^^ f (8 * i) ^^^ f (8 * i + 1) ^^^ f (8 * i + 2) ^^^ f (8 * i + 3) ^^^ f (8 * i + 4) ^^^ f (8 * i + 5) ^^^ f (8 * i + 6) ^^^
      f (8 * i + 7) := rfl

theorem σI_acc : ∀ l < 3, ∀ j < 4, σI.lookup (70 + 4 * l + j) = some (accN l j) := by decide +kernel
theorem σI_keep : ∀ j ∈ [50, 51, 53, 54, 55, 58, 59, 62, 63], σI.lookup j = none := by decide +kernel
theorem σO_acc : ∀ l < 3, ∀ j < 4, σO.lookup (70 + 4 * l + j) = some (.lit 0) := by decide +kernel

section eval
variable [Kraken.Labels] {env : Env}

/-- **The two halves of an accumulator after a group**, together: the eight products are added. -/
theorem acc_step {l k : Nat} (hl : l < 3) (hk : k < 2) {f : Nat → BitVec 64}
    (hf : ∀ q < 8, (prS (if k = 0 then .clmul else .clmulhi) q l).eval env = f (8 * n + q))
    (ha : env.vars (70 + 4 * l + (2 + k)) ^^^ env.vars (70 + 4 * l + k) = xs f (8 * n)) :
    (accN l (2 + k)).eval env ^^^ (accN l k).eval env = xs f (8 * (n + 1)) := by
  rw [xs_eight, ← ha]
  have h1 : (2 + k) % 2 = k := by omega
  have h2 : 2 * ((2 + k) / 2) = 2 := by omega
  have h3 : k % 2 = k := by omega
  have h4 : 2 * (k / 2) = 0 := by omega
  have e : ∀ q < 8, (prS (if k = 0 then .clmul else .clmulhi) q l).eval env = f (8 * n + q) := hf
  rcases (by omega : l = 2 ∨ l < 2) with rfl | hl2
  · simp only [accN, h1, h2, h3, h4, ite_true, xo, Sym.eval, aS, xor64] at e ⊢
    rw [e 0 (by decide), e (0 + 2) (by decide), e (4 + 2) (by decide), e (1 + 2) (by decide), e (5 + 2) (by decide), e (4 + 0) (by decide), e (1 + 0) (by decide),
      e (5 + 0) (by decide)]
    simp only [Nat.add_zero, Nat.reduceAdd]
    ac_rfl
  · have hl2 : l ≠ 2 := by omega
    simp only [accN, h1, h2, h3, h4, hl2, ite_false, xo, Sym.eval, aS, xor64] at e ⊢
    rw [e 0 (by decide), e (0 + 2) (by decide), e (4 + 2) (by decide), e (1 + 2) (by decide), e (5 + 2) (by decide), e (4 + 0) (by decide), e (1 + 0) (by decide),
      e (5 + 0) (by decide)]
    simp only [Nat.add_zero, Nat.reduceAdd]
    ac_rfl

/-- **The stored limb** is the reduction of the two halves' sums. -/
theorem limb_eval {l : Nat} (hl : l < 3) {lo hi : BitVec 64} (h0 : (accN l (2 + 0)).eval env ^^^ (accN l 0).eval env = lo)
    (h1 : (accN l (2 + 1)).eval env ^^^ (accN l 1).eval env = hi) : (limbS l).eval env = red lo hi := by
  have e0 : (sumS l 0).eval env = lo := by rw [← h0]; exact xor64 _ _
  have e1 : (sumS l 1).eval env = hi := by rw [← h1]; exact xor64 _ _
  rcases (by omega : l = 2 ∨ l < 2) with rfl | hl2
  · refine (redG_eval (shN_eval _)).trans ?_
    rw [e0, e1]
  · unfold limbS
    rw [ite_eq_right (by omega)]
    refine (redV_eval ((sh2_eval hl2).trans ?_)).trans ?_
    · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
    · rw [e0, e1]

/-- **A product of the group**, from the pack and the entries of `low`. -/
theorem pr_eval (hN : Nums A packed low G m lo) (ht : t < 2 ^ (m - lo)) (hd : d < 2 ^ lo) (hn : n < G) {dm : DataMem}
    (hi : (induceBasisJob A packed low G m lo).ChunkInv dm) (e0 : env.mem0 = dm) (b11 : env.base 11 = A.qp + BitVec.ofNat 64 (192 * (t * G + n)))
    (b12 : env.base 12 = A.lp + BitVec.ofNat 64 (8 * (d * (8 * G) + 8 * n))) {l k q : Nat} (hl : l < 3) (hk : k < 2) (hq : q < 8) :
    (prS (if k = 0 then .clmul else .clmulhi) q l).eval env = term packed low G t d l k (8 * n + q) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, -⟩, -⟩ := hi.src
  obtain ⟨p1, -⟩ := hN.prow ht
  obtain ⟨l1, -⟩ := hN.lrow hd
  have hx : env.load 11 (8 * wd q l) 8 = limb (wE' packed G t (8 * n + q)) l := by
    refine load_word rfl ?_
    rw [b11, add_ofNat_add, e0, wE', show 8 * (t * G) + (8 * n + q) = 8 * (t * G + n) + q by omega]
    exact packs_word h15 (by omega) hq hl
  have hy : env.load 12 (8 * q) 8 = (lE low G d (8 * n + q)).lane.toBitVec := by
    refine load_word rfl ?_
    rw [b12, add_ofNat_add, e0, lE, ← ProverAsm.Model.Whir.Induce.array_getD_toList, show 8 * (d * (8 * G) + 8 * n) + 8 * q = 8 * (d * (8 * G) + (8 * n + q)) by omega]
    exact ks_word h14 (by rw [Array.length_toList]; omega)
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · show BinOp.apply .clmul .W64 (env.load 11 (8 * wd q l) 8) (env.load 12 (8 * q) 8) = _
    rw [hx, hy, clmul64]; rfl
  · show BinOp.apply .clmulhi .W64 (env.load 11 (8 * wd q l) 8) (env.load 12 (8 * q) 8) = _
    rw [hx, hy, clmulhi64]; rfl

end eval

/-- **The limbs of an output**, from its sums. -/
theorem out_limb (hN : Nums A packed low G m lo) (ht : t < 2 ^ (m - lo)) (hd : d < 2 ^ lo) {l : Nat} (hl : l < 3) :
    red (xs (term packed low G t d l 0) (8 * G)) (xs (term packed low G t d l 1) (8 * G)) =
      limb (dotBase (packed.extract (t * G) (t * G + G)) (low.extract (d * (8 * G)) (d * (8 * G) + 8 * G))) l := by
  rw [dot_limb packed low (hN.prow ht).1 (hN.lrow hd).1 hl]
  rfl

/-- **The new element** `d` of chunk `t`. -/
theorem new_eq [Kraken.Labels] (hd : d < 2 ^ lo) (dm : DataMem) {i : Nat} (hi : i < 24) :
    (induceBasisJob A packed low G m lo).new dm (2 ^ lo * t + d + i / 24) (i % 24) =
      byteOf (limb (dotBase (packed.extract (t * G) (t * G + G)) (low.extract (d * (8 * G)) (d * (8 * G) + 8 * G))) (i / 8)) (i % 8) := by
  have hj1 : (2 ^ lo * t + d) % 2 ^ lo = d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  have hj2 : (2 ^ lo * t + d) / 2 ^ lo = t := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, Nat.add_zero]
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero, ← byte_toBytes _ hi]
  show (dotBase (packed.extract ((2 ^ lo * t + d) / 2 ^ lo * G) ((2 ^ lo * t + d) / 2 ^ lo * G + G))
    (low.extract ((2 ^ lo * t + d) % 2 ^ lo * (8 * G)) ((2 ^ lo * t + d) % 2 ^ lo * (8 * G) + 8 * G))).toBytes.getD i 0 = _
  rw [hj1, hj2]

/-! ## The walk -/

section
variable [Host] {c : Claim} {m0 : MachineData} {S k : Nat} {g : Nat → BitVec 64} {st : MachineState} {dT : DataMem} {a b : Nat}
  {tr : MachineState → (MachineState → Prop) → Prop}

/-- The places of a group's data are what its loads and the store use. -/
theorem groupAl {m1 : MachineData} {g : Nat → BitVec 64} (hI : Ik A packed low G lo t d n g) :
    ∀ r ∈ cI.aliases, r.1.eval (cI.envAt k g m1) = (cI.envAt k g m1).base r.2.1 + BitVec.ofInt 64 r.2.2 := by
  intro r hr
  have hr : r ∈ [(Sym.var 57, 11, (160 : Int)), (.var 56, 12, 32), (outS (.var 54), 13, 0)] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · show g 57 = g 65 + BitVec.ofNat 64 160
    rw [hI.g57, hI.g65, add_ofNat_add]
  · show g 56 = g 66 + BitVec.ofNat 64 32
    rw [hI.g56, hI.g66, add_ofNat_add]
  · show BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 54) (BinOp.apply .mul .W64 (g 54) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      g 58 + 0#64
    rw [add64, add64, mul64, mul64, hI.g51, hI.g54, hI.g58, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, add_ofNat_add, BitVec.add_zero]
    congr 2; omega

/-- The regions of a group are bytes that the claim reads. -/
theorem groupRd (hN : Nums A packed low G m lo) (ht : t < 2 ^ (m - lo)) (hd : d < 2 ^ lo) (hn : n < G) {g : Nat → BitVec 64}
    (hI : Ik A packed low G lo t d n g) : ∀ r ∈ [(65, 192), (66, 64)], RdReg (Cx A packed low G m lo c m0 S) (g r.1) r.2 := by
  obtain ⟨p1, -⟩ := hN.prow ht
  obtain ⟨l1, -⟩ := hN.lrow hd
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show RdReg _ (g 65) 192
    rw [hI.g65]
    exact rdReg_sub hN.qN (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
  · show RdReg _ (g 66) 64
    rw [hI.g66]
    exact rdReg_sub hN.lN (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))

/-- The output is one of the claim's elements. -/
theorem outW (hN : Nums A packed low G m lo) (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hd : d < 2 ^ lo) {p : BitVec 64}
    (g58 : p = A.base + BitVec.ofNat 64 (24 * (2 ^ lo * t + d))) : WrReg (Cx A packed low G m lo c m0 S) p 24 := by
  obtain ⟨hch, -, hfit⟩ := hN.chunk ht
  have h1 : (Cx A packed low G m lo c m0 S).J.lo c.start ≤ 2 ^ lo * t := Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ hst)
  have h2 : 2 ^ lo * t + 2 ^ lo ≤ (Cx A packed low G m lo c m0 S).J.lo c.stop := by
    refine Nat.le_min.mpr ⟨hch, ?_⟩
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hsp
  refine ⟨?_, by decide, fun i hi ↦ ?_⟩
  · rw [g58]; unfold NoWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · show 24 * (Cx A packed low G m lo c m0 S).J.lo c.start ≤ (p + BitVec.ofNat 64 i - A.base).toNat ∧
      (p + BitVec.ofNat 64 i - A.base).toNat < 24 * (Cx A packed low G m lo c m0 S).J.lo c.stop
    rw [g58, add_ofNat_add, toNat_add_ofNat_sub _ (by omega)]; omega

section
variable (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A packed low G m lo c m0 S).Rd (Cx A packed low G m lo c m0 S).Wr Host.exe s P → tr s P)
  (h : Ok L.F (Cx A packed low G m lo c m0 S)) (hN : Nums A packed low G m lo) (hC : ConOk (Cx A packed low G m lo c m0 S) L (Gj A packed low G m lo))
include hp hl h hN hC

/-- **From an output's start to its first group.** -/
theorem outStart (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hd : d < 2 ^ lo)
    (hA : At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cO
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Rk A G lo t d)) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cI
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Ik A packed low G lo t d 0)) g' st') st := by
  have hR := hA.p.q
  let env := cO.envAt k g st.data
  have hI : Ik A packed low G lo t d 0 (gOf σO env) := by
    refine ⟨⟨⟨hR.g50, hR.g59⟩, hR.g51, hR.g53, hR.g54, hR.g55, hR.g62, hR.g63⟩, hR.g53, hR.g55, ?_, hR.g62, ?_, ?_, fun l hl' k' hk' ↦ ?_⟩
    · show BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 54) (BinOp.apply .mul .W64 (g 54) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [add64, add64, mul64, mul64, hR.g51, hR.g54, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, add_ofNat_add]
      congr 2; omega
    · show BinOp.apply .sub .W64 (g 55) (BitVec.ofNat 64 160) = _
      rw [sub64, hR.g55, ← add_ofNat_add, BitVec.add_sub_cancel]; rfl
    · show BinOp.apply .sub .W64 (g 53) (BitVec.ofNat 64 32) = _
      rw [sub64, hR.g53, ← add_ofNat_add, BitVec.add_sub_cancel]; rfl
    · rw [gOf_some (σO_acc l hl' (2 + k') (by omega)), gOf_some (σO_acc l hl' k' (by omega))]
      exact BitVec.xor_self
  refine walkAt hp hl h hC sO hA (by simp) (by simp) wO (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; exact .inl ⟨i, hs⟩
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  rw [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨rfl, hk⟩ := hk
  exact .done _ ⟨_, step h hC hA sO sI hm hpc hk (groupRd hN ht hd hN.G0 hI) (fun r hr ↦ by cases hr; exact outW hN ht hst hsp hd hI.g58) (groupAl hI)
    (fun _ hq ↦ by cases hq) hI⟩

/-- **One group**: to the next one, or after the last one the output is stored and the walk goes to the chunk's next output, to the claim's next chunk, or to
the epilogue. -/
theorem group (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64) (hd : d < 2 ^ lo) (hn : n < G)
    (hA : At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cI
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + d) (Ik A packed low G lo t d n)) g st) :
    Eventually tr (fun st' ↦ ∃ g',
      (n + 1 < G ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cI
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + d) (Ik A packed low G lo t d (n + 1))) g' st') ∨
      (d + 1 < 2 ^ lo ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cO
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + (d + 1)) (Rk A G lo t (d + 1))) g' st') ∨
      (d + 1 = 2 ^ lo ∧ t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + (d + 1)) (Hk (t + 1))) g' st') ∨
      (d + 1 = 2 ^ lo ∧ t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cX
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + (d + 1)) fun _ ↦ True) g' st')) st := by
  have hI := hA.p.q
  have hc := hA.p.con
  obtain ⟨hch, hD0, hfit⟩ := hN.chunk ht
  obtain ⟨s1, s2, s3, s4⟩ := hN.small
  let env := cI.envAt k g st.data
  have hW := outW (A := A) (c := c) (m0 := m0) (S := S) hN ht hst hsp hd hI.g58
  have g34 : g 34 = BitVec.ofNat 64 (8 * G) := hc 34 (by decide) (by decide)
  -- the accumulators after the group
  have hacc : ∀ l < 3, ∀ k' < 2, (accN l (2 + k')).eval env ^^^ (accN l k').eval env = xs (term packed low G t d l k') (8 * (n + 1)) := fun l hl' k' hk' ↦
    acc_step (env := env) hl' hk' (fun q hq ↦ pr_eval (env := env) hN ht hd hn hA.p.inv rfl hI.g65 hI.g66 hl' hk' hq) (hI.acc l hl' k' hk')
  have hmG : moreG.eval env = decide (n + 1 < G) := by
    show (!(SBool.cmp .eq .W64 (.bin .sub .W64 (.var 64) (.lit 1)) (.lit 0)).eval env) = _
    rw [ev_eq]
    have e : (Sym.bin .sub .W64 (.var 64) (.lit 1)).eval env = BitVec.ofNat 64 (G - (n + 1)) := by
      show BinOp.apply .sub .W64 (g 64) (BitVec.ofNat 64 1) = _
      rw [sub64, hI.g64]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_sub (by rw [toNat_ofNat_of (by omega)]; omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
      omega
    rw [e]
    by_cases h1 : n + 1 < G
    · rw [decide_eq_true h1]
      refine (Bool.not_eq_true' _).mpr (decide_eq_false fun e' ↦ ?_)
      have := ofNat_inj (by omega) (by decide) (show BitVec.ofNat 64 (G - (n + 1)) = BitVec.ofNat 64 0 from e')
      omega
    · rw [decide_eq_false h1, show G - (n + 1) = 0 by omega]; rfl
  have hmO : moreO.eval env = decide (d + 1 < 2 ^ lo) := by
    rw [moreO, ev_ult, show (ad (.var 54) (.lit 1)).eval env = BitVec.ofNat 64 (d + 1) from by
      show BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) = _
      rw [add64, hI.g54, ← BitVec.ofNat_add], show (Sym.var 63).eval env = _ from hI.g63, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
  have hlT : lastT.eval env = decide (t + 1 = c.stop) := by
    rw [lastT, ev_eq]
    refine decide_eq_decide.mpr ?_
    have g3 : g 3 = BitVec.ofNat 64 c.stop := (hA.fixed.regs .rdx).trans (by rw [← h.rdx, ofNat_toNat])
    show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = g 3 ↔ _
    rw [add64, hI.g50, g3, ← BitVec.ofNat_add]
    exact ⟨fun e ↦ ofNat_inj (by omega) hsl e, fun e ↦ by rw [e]⟩
  refine walkAt hp hl h hC sI hA (groupRd hN ht hd hn hI) (fun r hr ↦ by cases hr; exact hW) wI (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; exact .inl ⟨i, hs⟩
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨hk1, rfl⟩, hk⟩ | ⟨⟨hk1, hmem⟩, hk⟩
  · -- the next group
    have h1 : moreG.eval env = true := conds_mem hcs hk1
    rw [hmG] at h1
    have h1 := of_decide_eq_true h1
    have keep : ∀ j ∈ [50, 51, 53, 54, 55, 58, 59, 62, 63], gOf σI env j = g j := fun j hj ↦ gOf_none (σI_keep j hj)
    have hI' : Ik A packed low G lo t d (n + 1) (gOf σI env) := by
      refine ⟨⟨⟨(keep 50 (by decide)).trans hI.g50, (keep 59 (by decide)).trans hI.g59⟩, (keep 51 (by decide)).trans hI.g51, (keep 53 (by decide)).trans hI.g53,
        (keep 54 (by decide)).trans hI.g54, (keep 55 (by decide)).trans hI.g55, (keep 62 (by decide)).trans hI.g62, (keep 63 (by decide)).trans hI.g63⟩,
        ?_, ?_, (keep 58 (by decide)).trans hI.g58, ?_, ?_, ?_, fun l hl' k' hk' ↦ ?_⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 56) = _
        rw [add64, hI.g56, BitVec.add_comm, add_ofNat_add]; congr 2
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 57) = _
        rw [add64, hI.g57, BitVec.add_comm, add_ofNat_add]; congr 2
      · show BinOp.apply .sub .W64 (g 64) (BitVec.ofNat 64 1) = _
        rw [sub64, hI.g64]
        apply BitVec.eq_of_toNat_eq
        rw [toNat_sub (by rw [toNat_ofNat_of (by omega)]; omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
        omega
      · show BinOp.apply .add .W64 (g 65) (BitVec.ofNat 64 192) = _
        rw [add64, hI.g65, add_ofNat_add]; congr 2
      · show BinOp.apply .add .W64 (g 66) (BitVec.ofNat 64 64) = _
        rw [add64, hI.g66, add_ofNat_add]; congr 2
      · rw [gOf_some (σI_acc l hl' (2 + k') (by omega)), gOf_some (σI_acc l hl' k' (by omega))]
        exact hacc l hl' k' hk'
    exact .done _ ⟨_, .inl ⟨h1, step h hC hA sI sI hm hpc hk (groupRd hN ht hd h1 hI') (fun r hr ↦ by cases hr; exact outW hN ht hst hsp hd hI'.g58) (groupAl hI')
      (fun _ hq ↦ by cases hq) hI'⟩⟩
  · -- the last group: the store
    have h1 : moreG.eval env = false := conds_mem hcs hk1
    rw [hmG] at h1
    obtain rfl : G = n + 1 := by have := of_decide_eq_false h1; omega
    have hnew : ∀ i < 24, st'.data.dmem.get? (g 58 + BitVec.ofNat 64 i) =
        some ((Cx A packed low (n + 1) m lo c m0 S).J.new st.data.dmem (2 ^ lo * t + d + i / 24) (i % 24)) := fun i hi ↦ by
      have h3 := stores_get hm hmem (b := g 58) (N := 24) rfl (by decide) (s := i / 8) (o := i % 8) (by omega) (by omega)
      rw [Nat.div_add_mod, limb_eval (env := env) (by omega) (hacc _ (by omega) 0 (by decide)) (hacc _ (by omega) 1 (by decide)),
        out_limb hN ht hd (by omega)] at h3
      rw [h3]
      exact congrArg some (new_eq hd st.data.dmem hi).symm
    have up : ∀ {B : Cut2} {σ : List (Nat × Sym)} {Q' : (Nat → BitVec 64) → Prop}, Shape L [] none B → B.aliases = [] → B.bounds = [] →
        st'.pc = Host.addrOf (k + B.i) → edgeW L σ cI B lf.S 13 24 = true → Q' (gOf σ env) →
        At2 k m0 L.F ((Cx A packed low (n + 1) m lo c m0 S).Out L.F) noH B
          (PB (Cx A packed low (n + 1) m lo c m0 S) L.N (Gj A packed low (n + 1) m lo) dT a (2 ^ lo * t + (d + 1)) Q') (gOf σ env) st' :=
      fun hB ha hb hpc hk hQ ↦ stepW h hC hA sI rfl hB hm hpc hk (by omega) (Nat.le_trans (by omega) hch) hI.g58
        (by rw [Nat.add_sub_add_left, Nat.add_sub_cancel_left]; rfl) hW.2.2 hnew (by simp) (by simp)
        (fun _ hq ↦ by rw [ha] at hq; cases hq) (fun _ hq ↦ by rw [hb] at hq; cases hq) hQ
    rcases hk with (⟨⟨hk2, rfl⟩, hk⟩ | ⟨⟨⟨hk2, hk3⟩, rfl⟩, hk⟩) | ⟨⟨⟨hk2, hk3⟩, rfl⟩, hk⟩
    · have h2 : moreO.eval env = true := conds_mem hcs hk2
      rw [hmO] at h2
      refine .done _ ⟨_, .inr (.inl ⟨of_decide_eq_true h2, up sO rfl rfl hpc hk ⟨⟨hI.g50, hI.g59⟩, hI.g51, ?_, ?_, hI.g55, hI.g62, hI.g63⟩⟩)⟩
      · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 34) (BitVec.ofNat 64 3)) (g 53) = _
        rw [shl64 _ (by decide), add64, g34, hI.g53, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_mul,
          BitVec.add_comm, add_ofNat_add, Nat.succ_mul d]
        congr 2; omega
      · show BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) = _
        rw [add64, hI.g54, ← BitVec.ofNat_add]
    · have h2 : moreO.eval env = false := conds_mem hcs hk2
      have h3 : lastT.eval env = false := conds_mem hcs hk3
      rw [hmO] at h2
      rw [hlT] at h3
      have h2 := of_decide_eq_false h2
      have h3 := of_decide_eq_false h3
      refine .done _ ⟨_, .inr (.inr (.inl ⟨by omega, by omega, up sH rfl rfl hpc hk ⟨?_, ?_⟩⟩))⟩
      · show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
        rw [add64, hI.g50, ← BitVec.ofNat_add]
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 59) = _
        rw [add64, hI.g59, ← BitVec.ofNat_add]; congr 1; omega
    · have h2 : moreO.eval env = false := conds_mem hcs hk2
      have h3 : lastT.eval env = true := conds_mem hcs hk3
      rw [hmO] at h2
      rw [hlT] at h3
      have h2 := of_decide_eq_false h2
      exact .done _ ⟨_, .inr (.inr (.inr ⟨by omega, of_decide_eq_true h3, up sX rfl rfl hpc hk trivial⟩))⟩

/-- **One output**, from group `n` on. -/
theorem output (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64) (hd : d < 2 ^ lo) : ∀ r n g st, n + r + 1 = G →
    At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cI
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + d) (Ik A packed low G lo t d n)) g st →
    Eventually tr (fun st' ↦ ∃ g',
      (d + 1 < 2 ^ lo ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cO
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + (d + 1)) (Rk A G lo t (d + 1))) g' st') ∨
      (d + 1 = 2 ^ lo ∧ t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + (d + 1)) (Hk (t + 1))) g' st') ∨
      (d + 1 = 2 ^ lo ∧ t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cX
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + (d + 1)) fun _ ↦ True) g' st')) st := by
  intro r
  induction r with
  | zero =>
    intro n g st hr hA
    refine (group hp hl h hN hC ht hst hsp hsl hd (by omega) hA).monoR fun st' ⟨g', h'⟩ ↦ ⟨g', ?_⟩
    rcases h' with ⟨h1, -⟩ | h'
    · omega
    · exact h'
  | succ r ih =>
    intro n g st hr hA
    refine Eventually.bindR (group hp hl h hN hC ht hst hsp hsl hd (by omega) hA) fun st' ⟨g', h'⟩ ↦ ?_
    rcases h' with ⟨-, h'⟩ | h'
    · exact ih (n + 1) g' st' (by omega) h'
    · exact .done _ ⟨g', h'⟩

end

end

end

end ProverX64V3Clmul.Whir.InduceBasis
