module

public import ProverX64V3Clmul.Whir.InducePacked.Blocks

/-!
# `induce_basis`' packed weights: a pack's store

`store`: the pack's bytes are the new element, then the next pack, the next chunk or the epilogue.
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

omit [Host] in
/-- Two places in the buffer. -/
theorem place_inj {b : BitVec 64} {x y : Nat} (hx : b.toNat + x < 2 ^ 64) (hy : b.toNat + y < 2 ^ 64) :
    b + BitVec.ofNat 64 x = b + BitVec.ofNat 64 y ↔ x = y := by
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]⟩
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
  omega

omit [Host] in
theorem lastP_eval [Kraken.Labels] {env : Env} (hfit : A.base.toNat + 192 * (Gr weights * t + Gr weights) < 2 ^ 64) (hpG : p < Gr weights)
    (hS : Pk A weights t p env.vars) : lastP.eval env = decide (p + 1 = Gr weights) := by
  rw [lastP, ev_eq]
  refine decide_eq_decide.mpr ?_
  show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (BinOp.apply .add .W64 (env.vars 51) (env.vars 55)) = env.vars 53 ↔ _
  rw [add64, add64, hS.g51, hS.g55, hS.g53, add_ofNat_add, BitVec.add_comm (BitVec.ofNat 64 192), add_ofNat_add,
    place_inj (by omega) (by omega)]
  omega

omit [Host] in
theorem lastT_eval [Kraken.Labels] {env : Env} {stop : Nat} (hst : t < stop) (hsl : stop < 2 ^ 64) (g50 : env.vars 50 = BitVec.ofNat 64 t)
    (g3 : env.vars 3 = BitVec.ofNat 64 stop) : lastT.eval env = decide (t + 1 = stop) := by
  rw [lastT, ev_eq]
  refine decide_eq_decide.mpr ?_
  show BinOp.apply .add .W64 (env.vars 50) (BitVec.ofNat 64 1) = env.vars 3 ↔ _
  rw [add64, g50, g3, ← BitVec.ofNat_add]
  exact ⟨fun e ↦ ofNat_inj (by omega) hsl e, fun e ↦ by rw [e]⟩

omit [Host] in
/-- **A word of the pack** is a limb of a weight. -/
theorem packS_eval [Kraken.Labels] {env : Env} (hS : Sk A weights high m lo t p env.vars) {s : Nat} (hs : s < 24) :
    (packS s).eval env = limb (wt weights high m lo t p (if s < 8 then s / 2 * 2 else if s < 16 then s / 2 * 2 - 7 else s - 16)) (if s < 16 then s % 2 else 2) := by
  have h1 : (if s < 8 then s / 2 * 2 else if s < 16 then s / 2 * 2 - 7 else s - 16) < 8 := by
    split
    · omega
    · split <;> omega
  have h2 : (if s < 16 then s % 2 else 2) < 3 := by split <;> omega
  unfold packS vS
  exact hS.lims _ h1 _ h2

omit [Host] in
/-- **The new element**, as its definition has it for pack `p` of chunk `t`. -/
theorem new_eq [Kraken.Labels] (hpG : p < Gr weights) (d : DataMem) {i : Nat} (hi : i < 192) :
    (inducePackedJob A weights high m lo).new d (Gr weights * t + p + i / 192) (i % 192) =
      byteOf (limb (wt weights high m lo t p (if i / 8 < 8 then i / 8 / 2 * 2 else if i / 8 < 16 then i / 8 / 2 * 2 - 7 else i / 8 - 16))
        (if i / 8 < 16 then i / 8 % 2 else 2)) (i % 8) := by
  have hj1 : (Gr weights * t + p) % Gr weights = p := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hpG]
  have hj2 : (Gr weights * t + p) / Gr weights = t := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hpG, Nat.add_zero]
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero, ← packBytes_get (wt weights high m lo t p) (s := i / 8) (o := i % 8) (by omega) (by omega),
    Nat.div_add_mod]
  show (packBytes fun q ↦ scaledWeight weights high (m - lo) (8 * ((Gr weights * t + p) % Gr weights) + q) ((Gr weights * t + p) / Gr weights)).getD i 0 = _
  rw [hj1, hj2]

section
variable (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A weights high m lo c m0 S).Rd (Cx A weights high m lo c m0 S).Wr Host.exe s P → tr s P)
  (h : Ok L.F (Cx A weights high m lo c m0 S)) (hN : Nums A weights high m lo) (hC : ConOk (Cx A weights high m lo c m0 S) L (Gj A weights high m lo))
include hp hl h hN hC

/-- **The store of a pack**: to the chunk's next pack, to the claim's next chunk, or to the epilogue. -/
theorem store (ht : t < 2 ^ (m - lo)) (hpG : p < Gr weights) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64)
    (hA : At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cS
      (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + p) (Sk A weights high m lo t p)) g st) :
    Eventually tr (fun st' ↦ ∃ g',
      (p + 1 < Gr weights ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cG
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + (p + 1)) (Pk A weights t (p + 1))) g' st') ∨
      (p + 1 = Gr weights ∧ t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cH
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + (p + 1)) fun g ↦ g 50 = BitVec.ofNat 64 (t + 1)) g' st') ∨
      (p + 1 = Gr weights ∧ t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH cX
        (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + (p + 1)) fun _ ↦ True) g' st')) st := by
  have hS := hA.p.q
  obtain ⟨hch, hG0, hfit⟩ := hN.chunk ht
  let env := cS.envAt k g st.data
  have h1 : (Cx A weights high m lo c m0 S).J.lo c.start ≤ Gr weights * t := Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ hst)
  have h2 : Gr weights * t + Gr weights ≤ (Cx A weights high m lo c m0 S).J.lo c.stop := by
    refine Nat.le_min.mpr ⟨hch, ?_⟩
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hsp
  have hW : ∀ i < 192, (Cx A weights high m lo c m0 S).J.W c (g 58 + BitVec.ofNat 64 i) := fun i hi ↦ by
    show 192 * (Cx A weights high m lo c m0 S).J.lo c.start ≤ (g 58 + BitVec.ofNat 64 i - A.base).toNat ∧
      (g 58 + BitVec.ofNat 64 i - A.base).toNat < 192 * (Cx A weights high m lo c m0 S).J.lo c.stop
    rw [hS.g58, add_ofNat_add, toNat_add_ofNat_sub _ (by omega)]; omega
  have hWr : ∀ r ∈ (some (58, 192) : Option (Nat × Nat)), WrReg (Cx A weights high m lo c m0 S) (g r.1) r.2 := fun r hr ↦ by
    cases hr
    refine ⟨?_, by decide, hW⟩
    show NoWrap (g 58) 192
    rw [hS.g58]; unfold NoWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb1 : Gr weights * t + (p + 1) ≤ (Cx A weights high m lo c m0 S).J.n := Nat.le_trans (by omega) hch
  have hlP : lastP.eval env = decide (p + 1 = Gr weights) := lastP_eval (env := env) hfit hpG hS.toPk
  have hlT : lastT.eval env = decide (t + 1 = c.stop) :=
    lastT_eval (env := env) hsp hsl hS.g50 ((hA.fixed.regs .rdx).trans (by rw [← h.rdx, ofNat_toNat]))
  have hc := hA.p.con
  refine walkAt hp hl h hC sS hA (by simp) hWr wS (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · unfold okS at hk; rw [Bool.and_eq_true] at hk; replace hk := hk.2; split at hk
    · rename_i i hs; exact .inl ⟨i, hs⟩
    · cases hk
  unfold okS at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨hmem, hk⟩ := hk
  split at hk
  · rename_i i hs
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    have hnew : ∀ i < 192, st'.data.dmem.get? (g 58 + BitVec.ofNat 64 i) =
        some ((Cx A weights high m lo c m0 S).J.new st.data.dmem (Gr weights * t + p + i / 192) (i % 192)) := fun i hi ↦ by
      have h1 := stores_get hm hmem (b := g 58) (N := 192) rfl (by decide) (s := i / 8) (o := i % 8) (by omega) (by omega)
      rw [Nat.div_add_mod, packS_eval (env := env) hS (by omega)] at h1
      rw [h1]
      exact congrArg some (new_eq hpG st.data.dmem hi).symm
    have up : ∀ {B : Cut2} {σ : List (Nat × Sym)} {Q' : (Nat → BitVec 64) → Prop}, Shape L [] none B → B.aliases = [] → B.bounds = [] →
        st'.pc = Host.addrOf (k + B.i) → edgeW L σ cS B lf.S 10 192 = true → Q' (gOf σ env) →
        At2 k m0 L.F ((Cx A weights high m lo c m0 S).Out L.F) noH B
          (PB (Cx A weights high m lo c m0 S) L.N (Gj A weights high m lo) dT a (Gr weights * t + (p + 1)) Q') (gOf σ env) st' :=
      fun hB ha hb hpc hk hQ ↦ stepW h hC hA sS rfl hB hm hpc hk (by omega) hb1 hS.g58 (by rw [Nat.add_sub_add_left, Nat.add_sub_cancel_left]; rfl) hW hnew (by simp) (by simp)
        (fun _ hq ↦ by rw [ha] at hq; cases hq) (fun _ hq ↦ by rw [hb] at hq; cases hq) hQ
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with (⟨⟨hk1, rfl⟩, hk⟩ | ⟨⟨⟨hk1, hk2⟩, rfl⟩, hk⟩) | ⟨⟨⟨hk1, hk2⟩, rfl⟩, hk⟩
    · have h1 : lastP.eval env = false := conds_mem hcs hk1
      rw [hlP] at h1
      have h1 := of_decide_eq_false h1
      refine .done _ ⟨_, .inl ⟨by omega, up sG rfl rfl hpc hk ?_⟩⟩
      refine ⟨hS.g50, hS.g51, hS.g53, ?_, ?_⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 54) = _
        rw [add64, hS.g54, ← BitVec.ofNat_add]; congr 1; omega
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 55) = _
        rw [add64, hS.g55, ← BitVec.ofNat_add]; congr 1; omega
    · have h1 : lastP.eval env = true := conds_mem hcs hk1
      have h2 : lastT.eval env = false := conds_mem hcs hk2
      rw [hlP] at h1
      rw [hlT] at h2
      have h1 := of_decide_eq_true h1
      have h2 := of_decide_eq_false h2
      refine .done _ ⟨_, .inr (.inl ⟨h1, by omega, up sH rfl rfl hpc hk ?_⟩)⟩
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [add64, hS.g50, ← BitVec.ofNat_add]
    · have h1 : lastP.eval env = true := conds_mem hcs hk1
      have h2 : lastT.eval env = true := conds_mem hcs hk2
      rw [hlP] at h1
      rw [hlT] at h2
      exact .done _ ⟨_, .inr (.inr ⟨of_decide_eq_true h1, of_decide_eq_true h2, up sX rfl rfl hpc hk trivial⟩)⟩
  · cases hk

end

end

end

end ProverX64V3Clmul.Whir.InducePacked
