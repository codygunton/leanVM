module

public import ProverX64V3Clmul.Whir.InducePacked.Checks
public import ProverX64V3Clmul.Whir.InducePacked.Contract

/-!
# `induce_basis`' packed weights: the entry, and one weight

- `Nums`, `Gj`: the numbers of the job's invariant, the constant ghosts. `Pk`, `Bk`, `Sk`: what is known at a pack's start, at a weight's block and at the
  pack's store.
- `enterAt`, `block`: the claim's entry, one weight.
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure0Closure0Closure02
open ProverAsm.Model.Whir.Induce (scaledWeight)
open ProverAsm.Field.Lanes (tab0 tab1 tabV rp)

@[expose] public section

/-- The groups of eight, and the chunks. -/
abbrev Gr (weights : List E) : Nat := (weights.length + 7) / 8

/-- **The numbers of the job's invariant.** -/
structure Nums (A : InducePackedAt) (weights : List E) (high : Array K) (m lo : Nat) : Prop where
  W0 : 0 < weights.length
  hs : high.size = weights.length * 2 ^ (m - lo)
  lm : lo ≤ m
  m64 : m < 64
  al : A.base.toNat % 16 = 0
  fits : A.base.toNat + 192 * (Gr weights * 2 ^ (m - lo)) < 2 ^ 64
  wN : NoWrap A.wp (24 * weights.length)
  kN : NoWrap A.hp (8 * high.size)

/-- **The job's words**: the constant ghosts. -/
def Gj [Kraken.Labels] (A : InducePackedAt) (weights : List E) (high : Array K) (m lo : Nat) : Nat → BitVec 64
  | 18 => addrOf ".LCPI686_0"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 (Gr weights)
  | 25 => BitVec.ofNat 64 (Gr weights * 2 ^ (m - lo))
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.wp
  | 29 => BitVec.ofNat 64 weights.length
  | 30 => A.hv
  | 31 => A.mp
  | 32 => A.lp
  | 33 => A.hp
  | 34 => BitVec.ofNat 64 high.size
  | 35 => BitVec.ofNat 64 m
  | 36 => BitVec.ofNat 64 lo
  | _ => 0

/-- Weight `q` of pack `p` of chunk `t`. -/
abbrev wt (weights : List E) (high : Array K) (m lo t p q : Nat) : E := scaledWeight weights high (m - lo) (8 * p + q) t

/-- **At pack `p` of chunk `t`.** -/
structure Pk (A : InducePackedAt) (weights : List E) (t p : Nat) (g : Nat → BitVec 64) : Prop where
  g50 : g 50 = BitVec.ofNat 64 t
  g51 : g 51 = A.base + BitVec.ofNat 64 (192 * (Gr weights * t))
  g53 : g 53 = A.base + BitVec.ofNat 64 (192 * (Gr weights * t + Gr weights))
  g54 : g 54 = BitVec.ofNat 64 (8 * p + 7)
  g55 : g 55 = BitVec.ofNat 64 (192 * p)

/-- **At the block of weight `q`**, which is a query's. -/
structure Bk (A : InducePackedAt) (weights : List E) (high : Array K) (m lo t p q : Nat) (g : Nat → BitVec 64) : Prop extends Pk A weights t p g where
  live : 8 * p + q < weights.length
  g56 : g 56 = A.wp + BitVec.ofNat 64 (24 * (8 * p + q))
  g57 : g 57 = A.hp + BitVec.ofNat 64 (8 * ((8 * p + q) <<< (m - lo) ||| t))
  g59 : g 59 = BitVec.ofNat 64 (8 * p + q)
  lims : ∀ j < q, ∀ l < 3, g (70 + 3 * j + l) = limb (wt weights high m lo t p j) l

/-- **At the pack's store.** -/
structure Sk (A : InducePackedAt) (weights : List E) (high : Array K) (m lo t p : Nat) (g : Nat → BitVec 64) : Prop extends Pk A weights t p g where
  g58 : g 58 = A.base + BitVec.ofNat 64 (192 * (Gr weights * t + p))
  lims : ∀ j < 8, ∀ l < 3, g (70 + 3 * j + l) = limb (wt weights high m lo t p j) l

/-- A claim of the job. -/
abbrev Cx [Kraken.Labels] (A : InducePackedAt) (weights : List E) (high : Array K) (m lo : Nat) (c : Claim) (m0 : MachineData) (S : Nat) : Ctx :=
  ⟨inducePackedJob A weights high m lo, c, m0, S⟩

end

public section

variable {A : InducePackedAt} {weights : List E} {high : Array K} {m lo t p q : Nat}

theorem nums [Kraken.Labels] {d : DataMem} (h : (inducePackedJob A weights high m lo).ChunkInv d) : Nums A weights high m lo := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -⟩, -, c1, c2, c3, c4, c5⟩ := h.src
  exact ⟨c1, c2, c3, c4, c5, h.fits, h12.1, h13.1⟩

/-! ## Words of the code -/

section eval
variable [Kraken.Labels] {env : Env}

/-- `log_msg_cols - lo`, of 32 bits. -/
theorem shS_eval (hm : m < 64) (hl : lo ≤ m) (e35 : env.vars 35 = BitVec.ofNat 64 m) (e36 : env.vars 36 = BitVec.ofNat 64 lo) :
    shS.eval env = BitVec.ofNat 64 (m - lo) := by
  have h : ∀ a b : Fin 64, b.val ≤ a.val → BinOp.apply .sub .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 a.val))
      (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 b.val)) = BitVec.ofNat 64 (a.val - b.val) := by decide +kernel
  show BinOp.apply .sub .W32 (UnOp.apply (.bytes 0 4) .W64 (env.vars 35)) (UnOp.apply (.bytes 0 4) .W64 (env.vars 36)) = _
  rw [e35, e36]
  exact h ⟨m, hm⟩ ⟨lo, by omega⟩ hl

/-- **The index in `high`.** -/
theorem idx_eval {s : Sym} {i : Nat} (hm : m < 64) (hl : lo ≤ m) (e35 : env.vars 35 = BitVec.ofNat 64 m) (e36 : env.vars 36 = BitVec.ofNat 64 lo)
    (e50 : env.vars 50 = BitVec.ofNat 64 t) (hs : s.eval env = BitVec.ofNat 64 i) (ht : t < 2 ^ (m - lo)) (hI : i * 2 ^ (m - lo) + t < 2 ^ 64) :
    (idxS s).eval env = BitVec.ofNat 64 (i <<< (m - lo) ||| t) := by
  show BinOp.apply .or .W64 (BinOp.apply .shl .W64 (s.eval env) (shS.eval env)) (env.vars 50) = _
  rw [shS_eval hm hl e35 e36, hs, e50, or64, shl64 _ (by omega)]
  have hp : 0 < 2 ^ (m - lo) := Nat.two_pow_pos _
  have hi : i < 2 ^ 64 := by have := Nat.le_mul_of_pos_right i hp; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, toNat_ofNat_of hi, toNat_ofNat_of (show t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    toNat_ofNat_of]
  rw [← Nat.shiftLeft_add_eq_or_of_lt ht, Nat.shiftLeft_eq]; exact hI

/-- **The index of a weight.** -/
theorem ix_eval (hq : q < 8) (e54 : env.vars 54 = BitVec.ofNat 64 (8 * p + 7)) : (ixS q).eval env = BitVec.ofNat 64 (8 * p + q) := by
  unfold ixS
  split
  · rename_i h; subst h; exact e54
  · show BinOp.apply .add .W64 (env.vars 54) (BitVec.ofNat 64 _) = _
    rw [add64, e54]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **The test of a weight.** -/
theorem live_eval (hq : q < 8) (e54 : env.vars 54 = BitVec.ofNat 64 (8 * p + 7)) (e29 : env.vars 29 = BitVec.ofNat 64 weights.length)
    (hp : 8 * p + 7 < 2 ^ 64) (hn : weights.length < 2 ^ 64) : (liveS q).eval env = decide (8 * p + q < weights.length) := by
  rw [liveS, ev_ult, ix_eval hq e54, show (Sym.var 29).eval env = _ from e29, toNat_ofNat_of (by omega), toNat_ofNat_of hn]

theorem isLive_eval {cs : List (SBool × Bool)} (hc : CondsOk env cs) (h : isLive cs q = true) : (liveS q).eval env = true := by
  rw [isLive, Bool.or_eq_true] at h
  rcases h with h | h
  · have := conds_mem hc h; rw [SBool.eval] at this; simpa using this
  · exact conds_mem hc h

theorem isDead_eval {cs : List (SBool × Bool)} (hc : CondsOk env cs) (h : isDead cs q = true) : (liveS q).eval env = false := by
  rw [isDead, Bool.or_eq_true] at h
  rcases h with h | h
  · have := conds_mem hc h; rw [SBool.eval] at this; simpa using this
  · exact conds_mem hc h

/-- No run has a query after the last. -/
theorem contra_false {cs : List (SBool × Bool)} (hc : CondsOk env cs) (e54 : env.vars 54 = BitVec.ofNat 64 (8 * p + 7))
    (e29 : env.vars 29 = BitVec.ofNat 64 weights.length) (hp : 8 * p + 7 < 2 ^ 64) (hn : weights.length < 2 ^ 64) : contra cs = false := by
  refine Bool.eq_false_iff.mpr fun h ↦ ?_
  obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at h
  obtain ⟨i, hi, h2⟩ := List.any_eq_true.mp h.2
  have hj := List.mem_range.mp hj
  have hi := List.mem_range.mp hi
  have e1 := isLive_eval hc h.1
  have e2 := isDead_eval hc h2
  rw [live_eval hj e54 e29 hp hn] at e1
  rw [live_eval (by omega) e54 e29 hp hn] at e2
  have := of_decide_eq_true e1
  have := of_decide_eq_false e2
  omega

end eval

/-! ## The limits of the numbers -/

theorem Nums.idx (h : Nums A weights high m lo) {i : Nat} (hi : i < weights.length) (ht : t < 2 ^ (m - lo)) :
    i * 2 ^ (m - lo) + t < high.size ∧ i <<< (m - lo) ||| t = i * 2 ^ (m - lo) + t ∧ 8 * high.size ≤ 2 ^ 64 := by
  have h1 : i * 2 ^ (m - lo) + 2 ^ (m - lo) ≤ high.size := by
    rw [h.hs, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have h2 := h.kN
  unfold NoWrap at h2
  exact ⟨by omega, by rw [← Nat.shiftLeft_add_eq_or_of_lt ht, Nat.shiftLeft_eq], by omega⟩

theorem Nums.len (h : Nums A weights high m lo) : 24 * weights.length ≤ 2 ^ 64 := by
  have := h.wN; unfold NoWrap at this; omega

theorem Nums.chunk (h : Nums A weights high m lo) (ht : t < 2 ^ (m - lo)) :
    Gr weights * t + Gr weights ≤ Gr weights * 2 ^ (m - lo) ∧ 0 < Gr weights ∧ A.base.toNat + 192 * (Gr weights * t + Gr weights) < 2 ^ 64 := by
  have h1 : Gr weights * t + Gr weights ≤ Gr weights * 2 ^ (m - lo) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  have := h.fits
  have := h.W0
  exact ⟨h1, by unfold Gr; omega, by omega⟩

section
variable [Host] {c : Claim} {m0 : MachineData} {S k : Nat} {g : Nat → BitVec 64} {st : MachineState} {dT : DataMem} {a b : Nat}
  {tr : MachineState → (MachineState → Prop) → Prop}

omit [Host] in
theorem sE : Shape L [] none cE := Lay.cut_shape ..
omit [Host] in
theorem sH : Shape L [] none cH := Lay.cut_shape ..
omit [Host] in
theorem sC : Shape L [] none cC := Lay.cut_shape ..
omit [Host] in
theorem sG : Shape L [] none cG := Lay.cut_shape ..
omit [Host] in
theorem sB (q : Nat) : Shape L [(56, 24), (57, 8)] none (bC q) := Lay.cut_shape ..
omit [Host] in
theorem sS : Shape L [] (some (58, 192)) cS := Lay.cut_shape ..
omit [Host] in
theorem sX : Shape L [] none cX := Lay.cut_shape ..

omit [Host] in
/-- **The bases of the cuts' regions are bytes that a claim reads.** -/
theorem conOk [Kraken.Labels] {d : DataMem} (h : (inducePackedJob A weights high m lo).ChunkInv d) : ConOk (Cx A weights high m lo c m0 S) L (Gj A weights high m lo) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, t⟩, ⟨n1, n2, n3, n4, n5⟩, -⟩ := h.src
  have hl : NoWrap (addrOf ".LCPI686_0") 16 := by
    have := t.2
    have e : shuffle.length = 16 := rfl
    rw [e] at this
    have := (addrOf ".LCPI686_0").isLt
    unfold NoWrap; omega
  intro r hr
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, rdReg_of h.noWrap.1 (by decide) fun q hq ↦ .inl (.inl hq)⟩
  · exact ⟨by decide, by decide, rdReg_of h.noWrap.2.1 (by decide) fun q hq ↦ .inl (.inr (.inl hq))⟩
  · exact ⟨by decide, by decide, rdReg_of h.noWrap.2.2 (by decide) fun q hq ↦ .inl (.inr (.inr hq))⟩
  · exact ⟨by decide, by decide, rdReg_of n1 (by decide) fun q hq ↦ .inr (.inl hq)⟩
  · exact ⟨by decide, by decide, rdReg_of n2 (by decide) fun q hq ↦ .inr (.inr (.inl hq))⟩
  · exact ⟨by decide, by decide, rdReg_of n3 (by decide) fun q hq ↦ .inr (.inr (.inr (.inl hq)))⟩
  · exact ⟨by decide, by decide, rdReg_of n4 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))⟩
  · exact ⟨by decide, by decide, rdReg_of n5 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))⟩
  · exact ⟨by decide, by decide, rdReg_of hl (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))⟩

omit [Host] in
/-- A word of the job's data, as a region's known word. -/
theorem wordAt_of {d : DataMem} {b b' : BitVec 64} {o n : Nat} {v : BitVec 64} (h : WordAt d b 8 n) (hb : b' + BitVec.ofNat 64 o = b) (hv : v.toNat = n) :
    WordAt d (b' + BitVec.ofNat 64 o) 8 v.toNat := by rw [hb, hv]; exact h

/-- **The claim's entry**, up to its first chunk. -/
theorem enterAt (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A weights high m lo c m0 S).Rd (Cx A weights high m lo c m0 S).Wr Host.exe s P → tr s P)
    (h : Ok L.F (Cx A weights high m lo c m0 S)) (hC : ConOk (Cx A weights high m lo c m0 S) L (Gj A weights high m lo)) (e : Nat)
    (he : e ≤ (inducePackedJob A weights high m lo).n) :
    Eventually tr (fun st ↦ ∃ g, At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cH
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) m0.dmem e e fun g ↦ g 50 = BitVec.ofNat 64 c.start) g st) ⟨m0, Host.addrOf k⟩ := by
  have hi := h.inv
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, -, -, t⟩, -⟩ := hi.src
  have hf := g0_fixed (Cx A weights high m lo c m0 S) L.F (Gj A weights high m lo)
  have v4 : g0 (Cx A weights high m lo c m0 S) L.F (Gj A weights high m lo) 4 = m0.regs.get64 .rsi := hf.regs .rsi
  have v3 : g0 (Cx A weights high m lo c m0 S) L.F (Gj A weights high m lo) 3 = m0.regs.get64 .rdx := hf.regs .rdx
  have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have n {v : Nat} {b : BitVec 64} (h : WordAt m0.dmem b 8 v) : (BitVec.ofNat 64 v).toNat = v := toNat_ofNat_of (word_lt h)
  have ht : ∀ w ∈ [0, 1], WordAt m0.dmem (addrOf ".LCPI686_0" + BitVec.ofNat 64 (8 * w)) 8 (([tab0, tab1].getD w 0)) := fun w hw ↦ by
    have hb : ∀ i < 16, m0.dmem.get? (addrOf ".LCPI686_0" + BitVec.ofNat 64 i) = some (shuffle.getD i 0) := fun i hi ↦ by
      rw [t.1 i hi, List.getD_eq_getElem _ _ (show i < shuffle.length from hi)]; rfl
    have hv : ∀ w ∈ [0, 1], ∀ i < 8, shuffle.getD (8 * w + i) 0 = byteOf (BitVec.ofNat 64 ([tab0, tab1].getD w 0)) i := by decide +kernel
    have hv' : ∀ w ∈ [0, 1], (BitVec.ofNat 64 ([tab0, tab1].getD w 0)).toNat = [tab0, tab1].getD w 0 := by decide +kernel
    have h2 : w < 2 := by simp at hw; omega
    rw [← hv' w hw]
    refine wordAt_of_bytes fun i hi ↦ ?_
    rw [add_ofNat_add, hb _ (by omega), hv w hw i hi]
  have hE := enter (al := [(.var 5, 1, 0)]) (bd := [alignFact 9 16]) (k := k) h hC e he (words_ok ?_) ?_ ?_ ?_
  · refine walkAt hp hl h hC sE hE (by simp) (by simp) wE (fun lf hk ↦ ?_) fun lf st' hk hm hc hpc ↦ ?_
    · unfold okE at hk; split at hk
      · rename_i i hs; exact .inl ⟨i, hs⟩
      · cases hk
    · unfold okE at hk
      split at hk
      · rename_i i hs
        have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
        rcases hk with hk | ⟨rfl, hk⟩
        · have := conds_mem hc hk
          rw [someS, SBool.eval, ev_ult] at this
          have this : (!decide ((g0 (Cx A weights high m lo c m0 S) L.F (Gj A weights high m lo) 4).toNat <
            (g0 (Cx A weights high m lo c m0 S) L.F (Gj A weights high m lo) 3).toNat)) = true := this
          rw [v4, v3, h.rsi, h.rdx] at this
          have hst := h.st
          simp [hst] at this
        · refine .done _ ⟨_, step h hC hE sE sH hm hpc hk (by simp) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ?_⟩
          show gOf σE _ 50 = _
          rw [gOf_some (s := .var 4) rfl, ← h.rsi]
          exact v4.trans (ofNat_toNat _).symm
      · cases hk
  · simp only [L, List.forall_mem_cons]
    have hc := hi.view
    have hw := hi.widthAt
    have hn := hi.len
    refine ⟨⟨trivial, wordAt_of hi.data (z _) ?_⟩, ⟨trivial, wordAt_of hi.cl (z _) ?_⟩, ⟨trivial, wordAt_of hc rfl ?_⟩, ⟨trivial, wordAt_of hi.base (z _) rfl⟩,
      ⟨trivial, wordAt_of hw rfl (n hw)⟩, ⟨trivial, wordAt_of hn rfl (n hn)⟩, ⟨trivial, wordAt_of h1 (z _) ?_⟩, ⟨trivial, wordAt_of h2 (z _) rfl⟩,
      ⟨trivial, wordAt_of h3 rfl (n h3)⟩, ⟨trivial, wordAt_of h4 rfl ?_⟩, ⟨trivial, wordAt_of h5 rfl ?_⟩, ⟨trivial, wordAt_of h6 rfl ?_⟩,
      ⟨trivial, wordAt_of h8 rfl rfl⟩, ⟨trivial, wordAt_of h9 rfl (n h9)⟩, ⟨trivial, wordAt_of h10 (z _) (n h10)⟩, ⟨trivial, wordAt_of h11 (z _) (n h11)⟩,
      ⟨trivial, wordAt_of (ht 0 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 1 (by decide)) rfl ?_⟩, fun _ hw ↦ by cases hw⟩ <;>
      first | (refine congrArg BitVec.toNat (ev_ptr.trans ?_); exact z _) | (show (BitVec.ofNat 64 _).toNat = _; decide +kernel)
  · intro r hr
    rw [show L.labs = [(".LCPI686_0", 9)] from rfl, List.mem_singleton] at hr
    subst hr; rfl
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact ((hf.regs .rdi).trans h.rdi).trans (z _).symm
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact align_eval (e := 4) (by decide) t.2

/-! ## One weight -/

/-- **Limb `l` of the product** that block `q` computes is the weight's. -/
theorem prod (hN : Nums A weights high m lo) (ht : t < 2 ^ (m - lo)) {d : DataMem} (hi : (inducePackedJob A weights high m lo).ChunkInv d) {env : Env}
    (e0 : env.mem0 = d) (b10 : env.base 10 = A.wp + BitVec.ofNat 64 (24 * (8 * p + q)))
    (b11 : env.base 11 = A.hp + BitVec.ofNat 64 (8 * ((8 * p + q) <<< (m - lo) ||| t))) (hlv : 8 * p + q < weights.length) {l : Nat} (h3 : l < 3) :
    (prodS l).eval env = limb (wt weights high m lo t p q) l := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -⟩, -⟩ := hi.src
  obtain ⟨hx, hxe, -⟩ := hN.idx hlv ht
  have hw : ∀ l < 3, env.load 10 (8 * l) 8 = limb (weights.getD (8 * p + q) 0) l := fun l hl ↦ by
    refine load_word rfl ?_
    rw [b10, add_ofNat_add, e0]
    exact es_word h12 hlv hl
  have hk : env.load 11 0 8 = (high.getD ((8 * p + q) <<< (m - lo) ||| t) 0).lane.toBitVec := by
    refine load_word (BitVec.add_zero _) ?_
    rw [b11, e0, ← ProverAsm.Model.Whir.Induce.array_getD_toList]
    exact ks_word h13 (by rw [hxe, Array.length_toList]; exact hx)
  have he : wt weights high m lo t p q = weights.getD (8 * p + q) 0 * ofK (high.getD ((8 * p + q) <<< (m - lo) ||| t) 0) := by
    unfold wt scaledWeight
    rw [List.getElem?_eq_getElem hlv, List.getD_eq_getElem _ _ hlv]
  rw [he, mulK_limb _ _ h3]
  have lo' : ∀ l < 3, (Sym.bin .clmul .W64 (.load 10 (8 * l) 8) (.load 11 0 8)).eval env =
      ProverAsm.Field.Lanes.pl (limb (weights.getD (8 * p + q) 0) l) (high.getD ((8 * p + q) <<< (m - lo) ||| t) 0).lane.toBitVec := fun l hl ↦ by
    show BinOp.apply .clmul .W64 (env.load 10 (8 * l) 8) (env.load 11 0 8) = _
    rw [hw l hl, hk, clmul64]
  have hi' : ∀ l < 3, (Sym.bin .clmulhi .W64 (.load 10 (8 * l) 8) (.load 11 0 8)).eval env =
      ProverAsm.Field.Lanes.ph (limb (weights.getD (8 * p + q) 0) l) (high.getD ((8 * p + q) <<< (m - lo) ||| t) 0).lane.toBitVec := fun l hl ↦ by
    show BinOp.apply .clmulhi .W64 (env.load 10 (8 * l) 8) (env.load 11 0 8) = _
    rw [hw l hl, hk, clmulhi64]
  rcases (by omega : l = 2 ∨ l < 2) with rfl | h2
  · refine (redG_eval (shN_eval _)).trans ?_
    rw [lo' 2 h3, hi' 2 h3]
  · unfold prodS
    rw [ite_eq_right (by omega)]
    refine (redV_eval ((sh2_eval h2).trans ?_)).trans ?_
    · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
    · rw [lo' l h3, hi' l h3]

omit [Host] in
/-- **The places of weight `q`**, from a pack's ghosts. -/
theorem places [Kraken.Labels] (hN : Nums A weights high m lo) (ht : t < 2 ^ (m - lo)) {env : Env} (hc : ∀ j, 18 ≤ j → j < L.N → env.vars j = Gj A weights high m lo j)
    (hP : Pk A weights t p env.vars) (hq : q < 8) (hlv : 8 * p + q < weights.length) {σ : List (Nat × Sym)}
    (h56 : σ.lookup 56 = (placeS q).lookup 56) (h57 : σ.lookup 57 = (placeS q).lookup 57) (h59 : σ.lookup 59 = (placeS q).lookup 59) :
    gOf σ env 56 = A.wp + BitVec.ofNat 64 (24 * (8 * p + q)) ∧ gOf σ env 57 = A.hp + BitVec.ofNat 64 (8 * ((8 * p + q) <<< (m - lo) ||| t)) ∧
      gOf σ env 59 = BitVec.ofNat 64 (8 * p + q) := by
  obtain ⟨hx, hxe, hx8⟩ := hN.idx hlv ht
  have e : ∀ j, 18 ≤ j → j < L.N → env.vars j = Gj A weights high m lo j := hc
  refine ⟨?_, ?_, ?_⟩
  · rw [gOf_some (h56.trans rfl)]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 28) (env.vars 55)) (BitVec.ofNat 64 (24 * q)) = _
    rw [add64, add64, hc 28 (by decide) (by decide), hP.g55]
    show A.wp + _ + _ = _
    rw [add_ofNat_add]
    congr 2; omega
  · rw [gOf_some (h57.trans rfl)]
    show BinOp.apply .add .W64 (env.vars 33) (BinOp.apply .mul .W64 ((idxS (ixS q)).eval env) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, hc 33 (by decide) (by decide), idx_eval hN.m64 hN.lm (hc 35 (by decide) (by decide)) (hc 36 (by decide) (by decide)) hP.g50
      (ix_eval hq hP.g54) ht (by omega), ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  · rw [gOf_some (h59.trans rfl)]
    exact ix_eval hq hP.g54

omit [Host] in
/-- The ghosts that an edge inside a pack keeps. -/
theorem pk_keep [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} (h : ∀ j ∈ [50, 51, 53, 54, 55], σ.lookup j = none) (hP : Pk A weights t p env.vars) :
    Pk A weights t p (gOf σ env) :=
  ⟨(gOf_none (h 50 (by decide))).trans hP.g50, (gOf_none (h 51 (by decide))).trans hP.g51, (gOf_none (h 53 (by decide))).trans hP.g53,
    (gOf_none (h 54 (by decide))).trans hP.g54, (gOf_none (h 55 (by decide))).trans hP.g55⟩

/-! ## The ghosts that the edges set -/

omit [Host] in
theorem σB_keep : ∀ q < 8, ∀ j ∈ [50, 51, 53, 54, 55], (σB q).lookup j = none := by decide +kernel
omit [Host] in
theorem σB_place : ∀ q < 7, (σB q).lookup 56 = (placeS (q + 1)).lookup 56 ∧ (σB q).lookup 57 = (placeS (q + 1)).lookup 57 ∧
    (σB q).lookup 59 = (placeS (q + 1)).lookup 59 := by decide +kernel
omit [Host] in
theorem σB_lim : ∀ q < 8, ∀ j < q + 1, ∀ l < 3, (σB q).lookup (70 + 3 * j + l) = if j = q then some (prodS l) else none := by decide +kernel
omit [Host] in
theorem σS_keep : ∀ q < 8, ∀ j ∈ [50, 51, 53, 54, 55], (σS q).lookup j = none := by decide +kernel
omit [Host] in
theorem σS_lim : ∀ q < 8, ∀ j < 8, ∀ l < 3, (σS q).lookup (70 + 3 * j + l) = if j = q then some (prodS l) else if j < q then none else some (.lit 0) := by
  decide +kernel
omit [Host] in
theorem place_keep : ∀ j ∈ [50, 51, 53, 54, 55], (placeS 0).lookup j = none := by decide +kernel

/-! ## One pack -/

omit [Host] in
/-- The buffer's alignment at a pack. -/
theorem pack_align (hN : Nums A weights high m lo) (e : Nat) : (A.base + BitVec.ofNat 64 (192 * e)).toNat % 16 = 0 := by
  have := hN.al
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The regions of a weight's block are bytes that the claim reads. -/
theorem blockRd [Kraken.Labels] (hN : Nums A weights high m lo) (ht : t < 2 ^ (m - lo)) (hlv : 8 * p + q < weights.length) {g : Nat → BitVec 64} (g56 : g 56 = A.wp + BitVec.ofNat 64 (24 * (8 * p + q)))
    (g57 : g 57 = A.hp + BitVec.ofNat 64 (8 * ((8 * p + q) <<< (m - lo) ||| t))) :
    ∀ r ∈ [(56, 24), (57, 8)], RdReg (Cx A weights high m lo c m0 S) (g r.1) r.2 := by
  obtain ⟨hx, hxe, -⟩ := hN.idx hlv ht
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show RdReg _ (g 56) 24
    rw [g56]
    exact rdReg_sub hN.wN (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · show RdReg _ (g 57) 8
    rw [g57]
    exact rdReg_sub hN.kN (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))

/-- The places of a block's data are what its loads use. -/
theorem blockAl (hN : Nums A weights high m lo) (ht : t < 2 ^ (m - lo)) (hlv : 8 * p + q < weights.length) (hq : q < 8) {g : Nat → BitVec 64} {d : MachineData}
    (hc : ∀ j, 18 ≤ j → j < L.N → g j = Gj A weights high m lo j) (hB : Bk A weights high m lo t p q g) :
    ∀ r ∈ (bC q).aliases, r.1.eval ((bC q).envAt k g d) = ((bC q).envAt k g d).base r.2.1 + BitVec.ofInt 64 r.2.2 := by
  obtain ⟨hx, hxe, hx8⟩ := hN.idx hlv ht
  intro r hr
  have hr : r ∈ [(Sym.bin .add .W64 (.var 28) (.var 55), 10, -(24 * q : Int)),
      (Sym.bin .add .W64 (.var 33) (.bin .mul .W64 (idxS (if q < 7 then .var 59 else .var 54)) (.lit 8)), 11, 0)] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show BinOp.apply .add .W64 (g 28) (g 55) = g 56 + BitVec.ofInt 64 (-(24 * q : Int))
    rw [add64, hc 28 (by decide) (by decide), hB.g55, hB.g56]
    show A.wp + _ = _
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · have hs : (if q < 7 then Sym.var 59 else .var 54).eval ((bC q).envAt k g d) = BitVec.ofNat 64 (8 * p + q) := by
      split
      · exact hB.g59
      · obtain rfl : q = 7 := by omega
        exact hB.g54
    show BinOp.apply .add .W64 (g 33) (BinOp.apply .mul .W64 ((idxS (if q < 7 then .var 59 else .var 54)).eval ((bC q).envAt k g d)) (BitVec.ofNat 64 8)) =
      g 57 + 0#64
    rw [idx_eval hN.m64 hN.lm (hc 35 (by decide) (by decide)) (hc 36 (by decide) (by decide)) hB.g50 hs ht (by omega), add64, mul64,
      hc 33 (by decide) (by decide), hB.g57, ← BitVec.ofNat_mul, Nat.mul_comm, BitVec.add_zero]
    rfl

section
variable (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A weights high m lo c m0 S).Rd (Cx A weights high m lo c m0 S).Wr Host.exe s P → tr s P)
  (h : Ok L.F (Cx A weights high m lo c m0 S)) (hN : Nums A weights high m lo) (hC : ConOk (Cx A weights high m lo c m0 S) L (Gj A weights high m lo))
include hp hl h hN hC

/-- **The block of weight `q`**: to the next one, or to the store, where the weights past the last query are zeros. -/
theorem block (ht : t < 2 ^ (m - lo)) (hpG : p < Gr weights) (hst : c.start ≤ t) (hsp : t < c.stop) (hq : q < 8)
    (hA : At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH (bC q)
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a b (Bk A weights high m lo t p q)) g st) :
    Eventually tr (fun st' ↦ ∃ g', (q + 1 < 8 ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH (bC (q + 1))
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a b (Bk A weights high m lo t p (q + 1))) g' st') ∨
      At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cS
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a b (Sk A weights high m lo t p)) g' st') st := by
  have hB := hA.p.q
  have hc := hA.p.con
  have hlen := hN.len
  obtain ⟨hx, hxe, hx8⟩ := hN.idx hB.live ht
  obtain ⟨hch, hG0, hfit⟩ := hN.chunk ht
  have hpn : 8 * p + 7 < 2 ^ 64 := by have := hB.live; omega
  have hln : weights.length < 2 ^ 64 := by omega
  let env := (bC q).envAt k g st.data
  have e29 : env.vars 29 = BitVec.ofNat 64 weights.length := hc 29 (by decide) (by decide)
  have hpr : ∀ l < 3, (prodS l).eval env = limb (wt weights high m lo t p q) l := fun l h3 ↦ prod (env := env) hN ht hA.p.inv rfl hB.g56 hB.g57 hB.live h3
  refine walkAt hp hl h hC (sB q) hA (blockRd hN ht hB.live hB.g56 hB.g57) (by simp) (wB q hq) (fun lf hk ↦ ?_)
    fun lf st' hk hm hcs hpc ↦ ?_
  · unfold okB at hk; split at hk
    · rename_i i hs; exact .inl ⟨i, hs⟩
    · cases hk
  unfold okB at hk
  split at hk
  · rename_i i hs
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ((hk | hk) | ⟨⟨⟨hq7, hk1⟩, rfl⟩, hk⟩) | ⟨⟨hk1, rfl⟩, hk⟩
    · rw [contra_false hcs hB.g54 e29 hpn hln] at hk; cases hk
    · exfalso
      have this : (SBool.not (highS q)).eval env = true := conds_mem hcs hk
      have hs : (if q < 7 then Sym.var 59 else .var 54).eval env = BitVec.ofNat 64 (8 * p + q) := by
        split
        · exact hB.g59
        · obtain rfl : q = 7 := by omega
          exact hB.g54
      have e34 : (Sym.var 34).eval env = BitVec.ofNat 64 high.size := hc 34 (by decide) (by decide)
      rw [SBool.eval, highS, ev_ult, idx_eval hN.m64 hN.lm (hc 35 (by decide) (by decide)) (hc 36 (by decide) (by decide)) hB.g50 hs ht (by omega),
        e34, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)] at this
      simp at this; omega
    · have hq7 : q < 7 := Nat.blt_eq.mp hq7
      have hlv : (liveS (q + 1)).eval env = true := isLive_eval hcs hk1
      rw [live_eval (by omega) hB.g54 e29 hpn hln] at hlv
      have hlv := of_decide_eq_true hlv
      obtain ⟨p1, p2, p3⟩ := σB_place q hq7
      obtain ⟨g1, g2, g3⟩ := places (env := env) hN ht hc hB.toPk (by omega) hlv p1 p2 p3
      have hB' : Bk A weights high m lo t p (q + 1) (gOf (σB q) env) := by
        refine ⟨pk_keep (σB_keep q hq) hB.toPk, hlv, g1, g2, g3, fun j hj l h3 ↦ ?_⟩
        have e := σB_lim q hq j hj l h3
        by_cases hjq : j = q
        · rw [ite_eq_left hjq] at e; rw [gOf_some e, hjq]; exact hpr l h3
        · rw [ite_eq_right hjq] at e; rw [gOf_none e]; exact hB.lims j (by omega) l h3
      refine .done _ ⟨_, .inl ⟨by omega, step h hC hA (sB q) (sB (q + 1)) hm hpc hk (blockRd hN ht hlv g1 g2) (by simp)
        (blockAl hN ht hlv (by omega) (fun j h1 h2 ↦ ?_) hB') (fun _ hq ↦ by cases hq) hB'⟩⟩
      refine (gOf_low ?_ env h2).trans (hc j h1 h2)
      simp only [edgeB, Bool.and_eq_true] at hk
      exact hk.1.2
    · have hdead : ∀ j, q < j → j < 8 → weights.length ≤ 8 * p + j := fun j h1 h2 ↦ by
        rcases hk1 with rfl | hk1
        · omega
        · by_cases h7 : q + 1 < 8
          · have this : (liveS (q + 1)).eval env = false := isDead_eval hcs hk1
            rw [live_eval h7 hB.g54 e29 hpn hln] at this
            have := of_decide_eq_false this
            omega
          · omega
      have hk' := hk
      have g58 : gOf (σS q) env 58 = A.base + BitVec.ofNat 64 (192 * (Gr weights * t + p)) := by
        rw [gOf_some (s := ad (.var 51) (.var 55)) rfl]
        show BinOp.apply .add .W64 (g 51) (g 55) = _
        rw [add64, hB.g51, hB.g55, add_ofNat_add, ← Nat.mul_add]
      have hS : Sk A weights high m lo t p (gOf (σS q) env) := by
        refine ⟨pk_keep (σS_keep q hq) hB.toPk, g58, fun j hj l h3 ↦ ?_⟩
        have e := σS_lim q hq j hj l h3
        by_cases hjq : j = q
        · rw [ite_eq_left hjq] at e; rw [gOf_some e, hjq]; exact hpr l h3
        · rw [ite_eq_right hjq] at e
          by_cases hj2 : j < q
          · rw [ite_eq_left hj2] at e; rw [gOf_none e]; exact hB.lims j hj2 l h3
          · rw [ite_eq_right hj2] at e
            have hz : wt weights high m lo t p j = 0 := by
              unfold wt scaledWeight
              rw [List.getElem?_eq_none (hdead j (by omega) hj)]
            rw [gOf_some e, hz, limb_zero]; rfl
      refine .done _ ⟨_, .inr (step h hC hA (sB q) sS hm hpc hk (by simp) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_) hS)⟩
      · cases hr
        show WrReg _ (gOf (σS q) env 58) 192
        rw [g58]
        have h1 : (Cx A weights high m lo c m0 S).J.lo c.start ≤ Gr weights * t := Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ hst)
        have h2 : Gr weights * t + Gr weights ≤ (Cx A weights high m lo c m0 S).J.lo c.stop := by
          refine Nat.le_min.mpr ⟨hch, ?_⟩
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hsp
        have e0 : ∀ i < 192, (A.base + BitVec.ofNat 64 (192 * (Gr weights * t + p)) + BitVec.ofNat 64 i - A.base).toNat = 192 * (Gr weights * t + p) + i :=
          fun i hi ↦ by rw [add_ofNat_add, toNat_add_ofNat_sub _ (by omega)]
        refine ⟨?_, by decide, fun i hi ↦ ?_⟩
        · unfold NoWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show 192 * (Cx A weights high m lo c m0 S).J.lo c.start ≤ (A.base + BitVec.ofNat 64 (192 * (Gr weights * t + p)) + BitVec.ofNat 64 i - A.base).toNat ∧
            (A.base + BitVec.ofNat 64 (192 * (Gr weights * t + p)) + BitVec.ofNat 64 i - A.base).toNat < 192 * (Cx A weights high m lo c m0 S).J.lo c.stop
          rw [e0 i hi]; omega
      · have hr : r ∈ [(Sym.bin .add .W64 (.var 51) (.var 55), 10, (0 : Int))] := hr
        rw [List.mem_singleton] at hr
        subst hr
        show BinOp.apply .add .W64 (gOf (σS q) env 51) (gOf (σS q) env 55) = gOf (σS q) env 58 + 0#64
        rw [hS.g51, hS.g55, g58, add64, add_ofNat_add, ← Nat.mul_add, BitVec.add_zero]
      · have hr : r ∈ [alignFact 10 16] := hr
        rw [List.mem_singleton] at hr
        subst hr
        refine align_eval (e := 4) (by decide) ?_
        show (gOf (σS q) env 58).toNat % 16 = 0
        rw [g58]; exact pack_align hN _
  · cases hk

end

end

end

end ProverX64V3Clmul.Whir.InducePacked
