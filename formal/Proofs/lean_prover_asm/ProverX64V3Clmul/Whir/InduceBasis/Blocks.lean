module

public import ProverX64V3Clmul.Whir.InduceBasis.Checks
public import ProverX64V3Clmul.Whir.InduceBasis.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Table

/-!
# `induce_basis`' outputs: the entry, and a chunk up to its first output

- `Nums`, `Gj`: the numbers of the job's invariant, the constant ghosts. `Hk`, `Ek`, `Ok'`, `Ik`: what is known at a chunk's start, before the division of
  `low`'s length, at an output, and at a group of its sum.
- `enterAt`: the claim's entry. `row`: from a chunk's bounds to its first output, past the code's five checks.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure1Closure0Closure02
open ProverAsm.Model.Whir.Induce (Weights8 dotBase)
open ProverAsm.Field.Lanes (tab0 tab1 tabV red pl ph)

@[expose] public section

/-- **The numbers of the job's invariant.** -/
structure Nums (A : InduceBasisAt) (packed : Array Weights8) (low : Array K) (G m lo : Nat) : Prop where
  G0 : 0 < G
  hl : low.size = 8 * G * 2 ^ lo
  hp : packed.size = G * 2 ^ (m - lo)
  lm : lo ≤ m
  fits : A.base.toNat + 24 * 2 ^ m < 2 ^ 64
  lN : NoWrap A.lp (8 * low.size)
  qN : NoWrap A.qp (192 * packed.size)

/-- **The job's words**: the constant ghosts. -/
def Gj [Kraken.Labels] (A : InduceBasisAt) (packed : Array Weights8) (low : Array K) (G m lo : Nat) : Nat → BitVec 64
  | 18 => addrOf ".LCPI687_0"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 (2 ^ lo)
  | 25 => BitVec.ofNat 64 (2 ^ m)
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.lv
  | 29 => A.pp
  | 30 => A.qv
  | 31 => A.gp
  | 32 => A.lp
  | 33 => BitVec.ofNat 64 low.size
  | 34 => BitVec.ofNat 64 (8 * G)
  | 35 => A.qp
  | 36 => BitVec.ofNat 64 packed.size
  | 37 => BitVec.ofNat 64 G
  | _ => 0

/-- **At the start of chunk `t`.** -/
structure Hk (t : Nat) (g : Nat → BitVec 64) : Prop where
  g50 : g 50 = BitVec.ofNat 64 t
  g59 : g 59 = BitVec.ofNat 64 (192 * t)

/-- **Around the division of `low`'s length.** -/
structure Ek (A : InduceBasisAt) (lo t : Nat) (g : Nat → BitVec 64) : Prop extends Hk t g where
  g51 : g 51 = A.base + BitVec.ofNat 64 (24 * (2 ^ lo * t))
  g52 : g 52 = BitVec.ofNat 64 (2 ^ lo)

/-- **At output `d` of chunk `t`.** -/
structure Rk (A : InduceBasisAt) (G lo t d : Nat) (g : Nat → BitVec 64) : Prop extends Hk t g where
  g51 : g 51 = A.base + BitVec.ofNat 64 (24 * (2 ^ lo * t))
  g53 : g 53 = A.lp + BitVec.ofNat 64 (8 * (d * (8 * G)) + 32)
  g54 : g 54 = BitVec.ofNat 64 d
  g55 : g 55 = A.qp + BitVec.ofNat 64 (192 * (t * G) + 160)
  g62 : g 62 = BitVec.ofNat 64 G
  g63 : g 63 = BitVec.ofNat 64 (2 ^ lo)

/-- Weight `i` of row `t`, and entry `i` of row `d` of `low`. -/
def wE' (packed : Array Weights8) (G t i : Nat) : E := ent packed (8 * (t * G) + i)
def lE (low : Array K) (G d i : Nat) : K := low.getD (d * (8 * G) + i) 0

/-- The low (`k = 0`) or the high half of the product of limb `l`. -/
def half (k : Nat) (x y : BitVec 64) : BitVec 64 := if k = 0 then pl x y else ph x y
def term (packed : Array Weights8) (low : Array K) (G t d l k i : Nat) : BitVec 64 := half k (limb (wE' packed G t i) l) (lE low G d i).lane.toBitVec

/-- **At group `n` of the sum of output `d`.** -/
structure Ik (A : InduceBasisAt) (packed : Array Weights8) (low : Array K) (G lo t d n : Nat) (g : Nat → BitVec 64) : Prop extends Rk A G lo t d g where
  g56 : g 56 = A.lp + BitVec.ofNat 64 (8 * (d * (8 * G) + 8 * n) + 32)
  g57 : g 57 = A.qp + BitVec.ofNat 64 (192 * (t * G + n) + 160)
  g58 : g 58 = A.base + BitVec.ofNat 64 (24 * (2 ^ lo * t + d))
  g64 : g 64 = BitVec.ofNat 64 (G - n)
  g65 : g 65 = A.qp + BitVec.ofNat 64 (192 * (t * G + n))
  g66 : g 66 = A.lp + BitVec.ofNat 64 (8 * (d * (8 * G) + 8 * n))
  acc : ∀ l < 3, ∀ k < 2, g (70 + 4 * l + (2 + k)) ^^^ g (70 + 4 * l + k) = xs (term packed low G t d l k) (8 * n)

/-- A claim of the job. -/
abbrev Cx [Kraken.Labels] (A : InduceBasisAt) (packed : Array Weights8) (low : Array K) (G m lo : Nat) (c : Claim) (m0 : MachineData) (S : Nat) : Ctx :=
  ⟨induceBasisJob A packed low G m lo, c, m0, S⟩

end

public section

variable {A : InduceBasisAt} {packed : Array Weights8} {low : Array K} {G m lo t d n : Nat}

theorem nums [Kraken.Labels] {dm : DataMem} (h : (induceBasisJob A packed low G m lo).ChunkInv dm) : Nums A packed low G m lo := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, -⟩, -, c1, c2, c3, c4⟩ := h.src
  exact ⟨c1, c2, c3, c4, h.fits, h14.1, h15.1⟩

/-! ## The limits of the numbers -/

theorem Nums.pow (h : Nums A packed low G m lo) : 2 ^ m = 2 ^ lo * 2 ^ (m - lo) := by rw [← Nat.pow_add, Nat.add_sub_cancel' h.lm]

/-- Row `t` of `packed`. -/
theorem Nums.prow (h : Nums A packed low G m lo) (ht : t < 2 ^ (m - lo)) : t * G + G ≤ packed.size ∧ A.qp.toNat + 192 * packed.size ≤ 2 ^ 64 := by
  have h1 := h.qN
  unfold NoWrap at h1
  exact ⟨by rw [h.hp, ← Nat.succ_mul, Nat.mul_comm G]; exact Nat.mul_le_mul_right _ ht, h1⟩

/-- Row `d` of `low`. -/
theorem Nums.lrow (h : Nums A packed low G m lo) (hd : d < 2 ^ lo) : d * (8 * G) + 8 * G ≤ low.size ∧ A.lp.toNat + 8 * low.size ≤ 2 ^ 64 := by
  have h1 := h.lN
  unfold NoWrap at h1
  exact ⟨by rw [h.hl, ← Nat.succ_mul, Nat.mul_comm (8 * G)]; exact Nat.mul_le_mul_right _ hd, h1⟩

/-- Chunk `t` of the buffer. -/
theorem Nums.chunk (h : Nums A packed low G m lo) (ht : t < 2 ^ (m - lo)) :
    2 ^ lo * t + 2 ^ lo ≤ 2 ^ m ∧ 0 < 2 ^ lo ∧ A.base.toNat + 24 * (2 ^ lo * t + 2 ^ lo) < 2 ^ 64 := by
  have h1 : 2 ^ lo * t + 2 ^ lo ≤ 2 ^ m := by rw [h.pow, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  have := h.fits
  exact ⟨h1, Nat.two_pow_pos _, by omega⟩

/-- The sizes are words. -/
theorem Nums.small (h : Nums A packed low G m lo) : 8 * (8 * G) ≤ 2 ^ 64 ∧ 8 * low.size ≤ 2 ^ 64 ∧ 192 * packed.size ≤ 2 ^ 64 ∧ 24 * 2 ^ m < 2 ^ 64 := by
  have h1 := (h.lrow (d := 0) (Nat.two_pow_pos _))
  have h2 := (h.prow (t := 0) (Nat.two_pow_pos _))
  have := h.fits
  exact ⟨by omega, by omega, by omega, by omega⟩

section
variable [Host] {c : Claim} {m0 : MachineData} {S k : Nat} {g : Nat → BitVec 64} {st : MachineState} {dT : DataMem} {a b : Nat}
  {tr : MachineState → (MachineState → Prop) → Prop}

omit [Host] in
/-- **The bases of the cuts' regions are bytes that a claim reads.** -/
theorem conOk [Kraken.Labels] {dm : DataMem} (h : (induceBasisJob A packed low G m lo).ChunkInv dm) :
    ConOk (Cx A packed low G m lo c m0 S) L (Gj A packed low G m lo) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, t⟩, ⟨n1, n2, n3, n4, n5, n6⟩, -⟩ := h.src
  have hl : NoWrap (addrOf ".LCPI687_0") 16 := by
    have := t.2
    have e : shuffle.length = 16 := rfl
    rw [e] at this
    have := (addrOf ".LCPI687_0").isLt
    unfold NoWrap; omega
  intro r hr
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, rdReg_of h.noWrap.1 (by decide) fun q hq ↦ .inl (.inl hq)⟩
  · exact ⟨by decide, by decide, rdReg_of h.noWrap.2.1 (by decide) fun q hq ↦ .inl (.inr (.inl hq))⟩
  · exact ⟨by decide, by decide, rdReg_of h.noWrap.2.2 (by decide) fun q hq ↦ .inl (.inr (.inr hq))⟩
  · exact ⟨by decide, by decide, rdReg_of n1 (by decide) fun q hq ↦ .inr (.inl hq)⟩
  · exact ⟨by decide, by decide, rdReg_of n2 (by decide) fun q hq ↦ .inr (.inr (.inl hq))⟩
  · exact ⟨by decide, by decide, rdReg_of n3 (by decide) fun q hq ↦ .inr (.inr (.inr (.inl hq)))⟩
  · exact ⟨by decide, by decide, rdReg_of n4 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))⟩
  · exact ⟨by decide, by decide, rdReg_of n5 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))⟩
  · exact ⟨by decide, by decide, rdReg_of n6 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))⟩
  · exact ⟨by decide, by decide, rdReg_of hl (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))⟩

omit [Host] in
theorem sE : Shape L [] none cE := Lay.cut_shape ..
omit [Host] in
theorem sH : Shape L [] none cH := Lay.cut_shape ..
omit [Host] in
theorem sC : Shape L [] none cC := Lay.cut_shape ..
omit [Host] in
theorem sE64 : Shape L [] none cE64 := Lay.cut_shape ..
omit [Host] in
theorem sE32 : Shape L [] none cE32 := Lay.cut_shape ..
omit [Host] in
theorem sR (i : Nat) : Shape L [] none (cR i) := Lay.cut_shape ..
omit [Host] in
theorem sO : Shape L [] none cO := Lay.cut_shape ..
omit [Host] in
theorem sI : Shape L [(65, 192), (66, 64)] (some (58, 24)) cI := Lay.cut_shape ..
omit [Host] in
theorem sX : Shape L [] none cX := Lay.cut_shape ..

omit [Host] in
/-- Where a leaf's check lets only cuts pass. -/
theorem at_of {p : Nat → Bool} {lf : Leaf} (h : (match lf.stop with | .at i => p i | _ => false) = true) : ∃ i, lf.stop = .at i ∧ p i = true := by
  split at h
  · rename_i i hs; exact ⟨i, hs, h⟩
  · cases h

/-- **The claim's entry**, up to its first chunk. -/
theorem enterAt (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A packed low G m lo c m0 S).Rd (Cx A packed low G m lo c m0 S).Wr Host.exe s P → tr s P)
    (h : Ok L.F (Cx A packed low G m lo c m0 S)) (hC : ConOk (Cx A packed low G m lo c m0 S) L (Gj A packed low G m lo)) (e : Nat)
    (he : e ≤ (induceBasisJob A packed low G m lo).n) :
    Eventually tr (fun st ↦ ∃ g, At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) m0.dmem e e (Hk c.start)) g st) ⟨m0, Host.addrOf k⟩ := by
  have hi := h.inv
  obtain ⟨⟨h1, h2, h3, h4, h5, -, h7, h8, h9, -, h11, h12, h13, -, -, t⟩, -⟩ := hi.src
  have hf := g0_fixed (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo)
  have v4 : g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 4 = m0.regs.get64 .rsi := hf.regs .rsi
  have v3 : g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 3 = m0.regs.get64 .rdx := hf.regs .rdx
  have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have n {v : Nat} {b : BitVec 64} (h : WordAt m0.dmem b 8 v) : (BitVec.ofNat 64 v).toNat = v := toNat_ofNat_of (word_lt h)
  have ht := tab_words t
  have hE := enter (al := [(.var 5, 1, 0)]) (bd := [alignFact 10 16]) (k := k) h hC e he (words_ok ?_) ?_ ?_ ?_
  · refine walkAt hp hl h hC sE hE (by simp) (by simp) wE (fun lf hk ↦ ?_) fun lf st' hk hm hc hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; exact .inl ⟨i, hs⟩
    · obtain ⟨i, hs, hk⟩ := at_of hk
      have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with hk | ⟨rfl, hk⟩
      · have := conds_mem hc hk
        rw [someS, SBool.eval, ev_ult] at this
        have this : (!decide ((g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 4).toNat <
          (g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 3).toNat)) = true := this
        rw [v4, v3, h.rsi, h.rdx] at this
        have hst := h.st
        simp [hst] at this
      · have v4' : g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 4 = BitVec.ofNat 64 c.start := by
          rw [v4, ← h.rsi]; exact (ofNat_toNat _).symm
        refine .done _ ⟨_, step h hC hE sE sH hm hpc hk (by simp) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨v4', ?_⟩⟩
        show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 4) (BitVec.ofNat 64 6))
          (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g0 (Cx A packed low G m lo c m0 S) L.F (Gj A packed low G m lo) 4) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 2)) = _
        rw [v4', shl64 _ (by decide), add64, mul64, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 6 = BitVec.ofNat 64 64 by decide, ← BitVec.ofNat_mul,
          ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        congr 1; omega
  · simp only [L, List.forall_mem_cons]
    have hc := hi.view
    have hw := hi.widthAt
    have hn := hi.len
    refine ⟨⟨trivial, wordAt_of hi.data (z _) ?_⟩, ⟨trivial, wordAt_of hi.cl (z _) ?_⟩, ⟨trivial, wordAt_of hc rfl ?_⟩, ⟨trivial, wordAt_of hi.base (z _) rfl⟩,
      ⟨trivial, wordAt_of hw rfl (n hw)⟩, ⟨trivial, wordAt_of hn rfl (n hn)⟩, ⟨trivial, wordAt_of h1 (z _) ?_⟩, ⟨trivial, wordAt_of h2 (z _) ?_⟩,
      ⟨trivial, wordAt_of h3 rfl ?_⟩, ⟨trivial, wordAt_of h4 rfl ?_⟩, ⟨trivial, wordAt_of h5 rfl ?_⟩, ⟨trivial, wordAt_of h7 rfl rfl⟩,
      ⟨trivial, wordAt_of h8 rfl (n h8)⟩, ⟨trivial, wordAt_of h9 (z _) (n h9)⟩, ⟨trivial, wordAt_of h11 rfl rfl⟩, ⟨trivial, wordAt_of h12 rfl (n h12)⟩,
      ⟨trivial, wordAt_of h13 (z _) (n h13)⟩,
      ⟨trivial, wordAt_of (ht 0 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 1 (by decide)) rfl ?_⟩, fun _ hw ↦ by cases hw⟩ <;>
      first | (refine congrArg BitVec.toNat (ev_ptr.trans ?_); exact z _) | (show (BitVec.ofNat 64 _).toNat = _; decide +kernel)
  · intro r hr
    rw [show L.labs = [(".LCPI687_0", 10)] from rfl, List.mem_singleton] at hr
    subst hr; rfl
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact ((hf.regs .rdi).trans h.rdi).trans (z _).symm
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact align_eval (e := 4) (by decide) t.2

section
variable (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A packed low G m lo c m0 S).Rd (Cx A packed low G m lo c m0 S).Wr Host.exe s P → tr s P)
  (h : Ok L.F (Cx A packed low G m lo c m0 S)) (hN : Nums A packed low G m lo) (hC : ConOk (Cx A packed low G m lo c m0 S) L (Gj A packed low G m lo))
include hp hl h hN hC

/-- **From the chunk's bounds to the division** of `low`'s length, in 64 or 32 bits. -/
theorem toDiv (ht : t < 2 ^ (m - lo))
    (hA : At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cC (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Hk t)) g st) :
    Eventually tr (fun st' ↦ ∃ g' b32, (b32 = true → 8 * G < 2 ^ 32 ∧ low.size < 2 ^ 32) ∧
      At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH (if b32 then cE32 else cE64)
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Ek A lo t)) g' st') st := by
  have hH := hA.p.q
  have hc := hA.p.con
  obtain ⟨hch, hD0, hfit⟩ := hN.chunk ht
  obtain ⟨s1, s2, s3, s4⟩ := hN.small
  have hG0 := hN.G0
  let env := cC.envAt k g st.data
  have g23 : g 23 = A.base := hc 23 (by decide) (by decide)
  have g24 : g 24 = BitVec.ofNat 64 (2 ^ lo) := hc 24 (by decide) (by decide)
  have g25 : g 25 = BitVec.ofNat 64 (2 ^ m) := hc 25 (by decide) (by decide)
  have g33 : g 33 = BitVec.ofNat 64 low.size := hc 33 (by decide) (by decide)
  have g34 : g 34 = BitVec.ofNat 64 (8 * G) := hc 34 (by decide) (by decide)
  have hQ : Ek A lo t (gOf σC env) := by
    refine ⟨⟨hH.g50, hH.g59⟩, ?_, ?_⟩
    · show BinOp.apply .add .W64 (g 23) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (wtS.eval env) (BinOp.apply .mul .W64 (wtS.eval env) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 3)) = _
      rw [shl64 _ (by decide), add64, add64, mul64, g23, wtS_eval (env := env) g24 hH.g50, BitVec.shiftLeft_eq_mul_twoPow,
        show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 2; omega
    · show lenS.eval env = _
      rw [lenS_eval (env := env) g24 g25 hH.g50 (by omega) (by omega) (by omega), Nat.min_eq_right (by omega)]
  refine walkAt hp hl h hC sC hA (by simp) (by simp) wC (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; exact .inl ⟨i, hs⟩
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with (hk | ⟨rfl, hk⟩) | ⟨⟨hk1, rfl⟩, hk⟩
  · exfalso
    have e : noPadS.eval env = true := conds_mem hcs hk
    rw [noPadS, ev_eq] at e
    have e : BinOp.apply .and .W64 (g 34) (g 34) = BitVec.ofNat 64 0 := of_decide_eq_true e
    rw [and64, BitVec.and_self, g34] at e
    have := ofNat_inj (by omega) (by decide) e
    omega
  · exact .done _ ⟨_, false, fun e ↦ (by cases e), step h hC hA sC sE64 hm hpc hk (by simp) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ⟩
  · refine .done _ ⟨_, true, fun _ ↦ ?_, step h hC hA sC sE32 hm hpc hk (by simp) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ⟩
    have hh : smallS.eval env = true := conds_mem hcs hk1
    rw [smallS, ev_eq] at hh
    have e : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 33) (g 34)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := of_decide_eq_true hh
    rw [or64, shr64 _ (by decide), g33, g34] at e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.shiftRight_eq_div_pow] at e
    have h1 : low.size ≤ low.size ||| 8 * G := Nat.left_le_or
    have h2 : 8 * G ≤ low.size ||| 8 * G := Nat.right_le_or
    have e : (low.size ||| 8 * G) / 2 ^ 32 = 0 := e
    omega

/-- **From the division to the first output**: the five checks hold, and the row has all its groups and all its outputs. -/
theorem toOut (ht : t < 2 ^ (m - lo)) {b32 : Bool}
    (hA : At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH (cR (if b32 then 88 else 79))
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b fun g ↦ Ek A lo t g ∧ g 60 = BitVec.ofNat 64 (2 ^ lo)) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cO
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Rk A G lo t 0)) g' st') st := by
  obtain ⟨hE, g60⟩ := hA.p.q
  have hc := hA.p.con
  obtain ⟨hch, hD0, hfit⟩ := hN.chunk ht
  obtain ⟨s1, s2, s3, s4⟩ := hN.small
  obtain ⟨p1, p2⟩ := hN.prow ht
  have hG0 := hN.G0
  have hlo : 2 ^ lo ≤ 2 ^ m := by omega
  let env := (cR (if b32 then 88 else 79)).envAt k g st.data
  have g34 : g 34 = BitVec.ofNat 64 (8 * G) := hc 34 (by decide) (by decide)
  have g36 : g 36 = BitVec.ofNat 64 packed.size := hc 36 (by decide) (by decide)
  have g37 : g 37 = BitVec.ofNat 64 G := hc 37 (by decide) (by decide)
  have erows : rowsS.eval env = BitVec.ofNat 64 (2 ^ lo) := by
    show (if (SBool.cmp .ult .W64 (.var 60) (.var 52)).eval env = true then g 60 else g 52) = _
    rw [g60, hE.g52, ite_self]
  have eshr : (Sym.bin .shr .W64 (.var 34) (.lit 3)).eval env = BitVec.ofNat 64 G := by
    show BinOp.apply .shr .W64 (g 34) (BitVec.ofNat 64 3) = _
    rw [shr64 _ (by decide), g34]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.shiftRight_eq_div_pow]
    omega
  have egrp : grpS.eval env = BitVec.ofNat 64 G := by
    show (if (!(SBool.cmp .ult .W64 (.bin .shr .W64 (.var 34) (.lit 3)) (.var 37)).eval env) = true then g 37 else
      (Sym.bin .shr .W64 (.var 34) (.lit 3)).eval env) = _
    rw [eshr, g37, ite_self]
  have erow : rowS.eval env = BitVec.ofNat 64 (t * G) := by
    show BinOp.apply .mul .W64 (g 37) (g 50) = _
    rw [mul64, g37, hE.g50, ← BitVec.ofNat_mul, Nat.mul_comm]
  have eleft : (Sym.bin .sub .W64 (.var 36) rowS).eval env = BitVec.ofNat 64 (packed.size - t * G) := by
    show BinOp.apply .sub .W64 (g 36) (rowS.eval env) = _
    rw [sub64, g36, erow]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub (by rw [toNat_ofNat_of (by omega)]; omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
  have nz : ∀ v : Nat, 0 < v → v < 2 ^ 64 → ∀ s : Sym, s.eval env = BitVec.ofNat 64 v → (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval env = false := by
    intro v h0 hv s hs
    rw [ev_eq]
    refine decide_eq_false fun e ↦ ?_
    have e : BinOp.apply .and .W64 (s.eval env) (s.eval env) = BitVec.ofNat 64 0 := e
    rw [and64, BitVec.and_self, hs] at e
    have := ofNat_inj hv (by decide) e
    omega
  have c1 : noneS.eval env = false := nz _ hD0 (by omega) _ erows
  have c2 : pastS.eval env = false := by
    rw [pastS, ev_ult, erow, show (Sym.var 36).eval env = _ from g36, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    exact decide_eq_false (by omega)
  have c3 : overS.eval env = false := by
    show ((!(SBool.cmp .ult .W64 (.var 37) (.bin .sub .W64 (.var 36) rowS)).eval env) && !(SBool.cmp .eq .W64 (.var 37) (.bin .sub .W64 (.var 36) rowS)).eval env) = false
    rw [ev_ult, ev_eq, eleft, show (Sym.var 37).eval env = _ from g37, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    rcases (by omega : G < packed.size - t * G ∨ G = packed.size - t * G) with hlt | heq
    · rw [decide_eq_true hlt]; rfl
    · rw [← heq, decide_eq_true rfl, Bool.and_comm]; rfl
  have c4 : diffS.eval env = false := by
    show (!(SBool.cmp .eq .W64 (.var 34) (.bin .mul .W64 (.var 37) (.lit 8))).eval env) = false
    rw [ev_eq, show (Sym.var 34).eval env = _ from g34, show (Sym.bin .mul .W64 (.var 37) (.lit 8)).eval env = BitVec.ofNat 64 (8 * G) from by
      show BinOp.apply .mul .W64 (g 37) (BitVec.ofNat 64 8) = _
      rw [mul64, g37, ← BitVec.ofNat_mul, Nat.mul_comm], decide_eq_true rfl]
    rfl
  have c5 : noGrpS.eval env = false := nz _ hG0 (by omega) _ egrp
  refine walkAt hp hl h hC (sR _) hA (by simp) (by simp) (wR b32) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; exact .inl ⟨i, hs⟩
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with (((((hk | hk) | hk) | hk) | hk) | hk) | ⟨rfl, hk⟩
  · exact absurd (c1.symm.trans (conds_mem hcs hk)) (by decide)
  · have e : (!noneS.eval env) = false := conds_mem hcs hk
    rw [c1] at e; cases e
  · exact absurd (c2.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c3.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c4.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c5.symm.trans (conds_mem hcs hk)) (by decide)
  · refine .done _ ⟨_, step h hC hA (sR _) sO hm hpc hk (by simp) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      ⟨⟨hE.g50, hE.g59⟩, hE.g51, ?_, rfl, ?_, egrp, erows⟩⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 32) = _
      rw [add64, hc 32 (by decide) (by decide), BitVec.add_comm, Nat.zero_mul]; rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (BinOp.apply .add .W64 (g 35) (BinOp.apply .mul .W64 (g 37) (g 59))) = _
      rw [add64, add64, mul64, hc 35 (by decide) (by decide), g37, hE.g59, ← BitVec.ofNat_mul, BitVec.add_comm]
      show A.qp + _ + _ = _
      rw [add_ofNat_add, Nat.mul_left_comm, Nat.mul_comm G t]

/-- **From a chunk's start to its first output.** -/
theorem row (ht : t < 2 ^ (m - lo))
    (hA : At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Hk t)) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cO
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a b (Rk A G lo t 0)) g' st') st := by
  obtain ⟨hch, hD0, hfit⟩ := hN.chunk ht
  obtain ⟨s1, s2, s3, s4⟩ := hN.small
  have hG0 := hN.G0
  have hcnt : t < (2 ^ m + 2 ^ lo - 1) / 2 ^ lo := by
    rw [ceil_eq hD0, hN.pow, Nat.mul_div_cancel_left _ hD0]; omega
  refine Eventually.bindR (boundsCode.bounds (Q := Hk t) hp hl h hC hD0 (show 2 ^ lo < 2 ^ 64 by omega) (show 2 ^ m < 2 ^ 64 by omega) rfl rfl
    (fun g j v hj hg ↦ ⟨(setG_ne (by omega)).trans hg.g50, (setG_ne (by omega)).trans hg.g59⟩) (t := t) hcnt (fun _ h ↦ h.g50) hA) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bindR (toDiv hp hl h hN hC ht h1) fun st2 ⟨g2, b32, h32, h2⟩ ↦ ?_
  have hc := h2.p.con
  have hqr : low.size / (8 * G) = 2 ^ lo := by rw [hN.hl, Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := div_row b32
  refine Eventually.bindR (divStep (B := cR (if b32 then 88 else 79)) (r := .r14) (iN := 33) (iD := 34) (N := low.size) (D := 8 * G) hp hl h hC
    (by cases b32 <;> first | exact sE32 | exact sE64) (sR _) (by decide) (by decide) rfl rfl (by cases b32 <;> rfl) (by decide) (by decide)
    ⟨d1, d2, d3, d4, d5, .inr d6, d7⟩
    (by omega) (by omega) (by omega) h32 (fun g j v hj hg ↦ ⟨⟨(setG_ne (by omega)).trans hg.g50, (setG_ne (by omega)).trans hg.g59⟩,
      (setG_ne (by omega)).trans hg.g51, (setG_ne (by omega)).trans hg.g52⟩) (hc 33 (by decide) (by decide)) (hc 34 (by decide) (by decide)) h2) fun st3 ⟨g3, h3⟩ ↦ ?_
  rw [hqr] at h3
  exact toOut hp hl h hN hC ht (weaken h3 fun hq ↦ ⟨hq.1, hq.2.1⟩)

end

end

end

end ProverX64V3Clmul.Whir.InduceBasis
