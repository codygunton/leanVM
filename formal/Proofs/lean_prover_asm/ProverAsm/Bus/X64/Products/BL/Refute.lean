module

public import ProverAsm.Bus.X64.Products.BL.Join

/-!
# `gkr::prove_products_with`: `BL`'s pool path's refuted leaves

The publication (`c748`) and the join (`c790`) reach the locks' slow paths (`lock_contended`: 1045,
1062), `is_zero_slow_path` (1052, 1068, 1100, 1109) and four panics: a poisoned lock's
`unwrap_failed` (8704, 8722), `slice_index_fail` on no worker (8712) and `resume_unwind` of a
pending payload (8911). Each is refuted by its leaf's condition (`ok748L`, `ok790L`) against the
pool: `PoolAt` holds both locks free and not poisoned, no payload, `T ≥ 1` workers and no thread
panicking; at `c790` the `Pool`'s bytes off the publication's offsets (`PubOff`) and the statics are
as when the pool was ready (`PoolMid`).

- `poisonC_false`, `zeroT_false`, `payC_false`: the conditions false on the pool's words;
- `leaf748`, `leaf790`: no leaf of `c748`, `c790` at one of these stops is taken.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverX64V3Clmul.Runtime (PubOff)

set_option Elab.async false

@[expose] public section

/-- The `m` bytes at `b` of a zero word at `a` of `n ≥ o + m` bytes, `a + o = b`. -/
theorem zero_at {d : DataMem} {p : BitVec 64} {a b n o m : Nat} (h : WordAt d (p + BitVec.ofNat 64 a) n 0)
    (hb : a + o = b) (hm : o + m ≤ n) : WordAt d (p + BitVec.ofNat 64 b) m 0 := by
  subst hb
  rw [← addr_add]
  exact ProverX64V3Clmul.Runtime.WordAt.zero_sub h hm

section
variable [Host] {k : Nat} {pool : BitVec 64}

/-- **A lock not poisoned** (its poison byte at `o` of the pool, region 25, `0`): `poisonC` is
false. -/
theorem poisonC_false {A : Cut2} (hA25 : A.rs[25]? = some (69, 640)) {g : Nat → BitVec 64} (h69 : g 69 = pool)
    {d : MachineData} {o : Nat} (hw : WordAt d.dmem (pool + BitVec.ofNat 64 o) 1 0) :
    (poisonC o).eval (A.envAt k g d) = false := by
  have hl : (A.envAt k g d).load o0 o 1 = 0#64 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq (pool_region hA25 g), h69]
    show BitVec.ofNat 64 (wordOf d.dmem (pool + BitVec.ofNat 64 o) 1) = 0#64
    rw [hw.2]
  simp only [poisonC, SBool.eval, Sym.eval, hl]
  rfl

/-- **No panic payload** (the word at 552 of the pool `0`): `payC` is false. -/
theorem payC_false {A : Cut2} (hA25 : A.rs[25]? = some (69, 640)) {g : Nat → BitVec 64} (h69 : g 69 = pool)
    {d : MachineData} (hw : WordAt d.dmem (pool + BitVec.ofNat 64 poolPanicPayload) 8 0) :
    payC.eval (A.envAt k g d) = false := by
  have hl : (A.envAt k g d).load o0 552 8 = 0#64 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq (pool_region hA25 g), h69]
    show BitVec.ofNat 64 (wordOf d.dmem (pool + BitVec.ofNat 64 poolPanicPayload) 8) = 0#64
    rw [hw.2]
  simp only [payC, SBool.eval, Sym.eval, hl]
  rfl

/-- **Some worker** (the workers' count at 584 of the pool `T`, `0 < T < 2^64`): `zeroT` is
false. -/
theorem zeroT_false {A : Cut2} (hA25 : A.rs[25]? = some (69, 640)) {g : Nat → BitVec 64} (h69 : g 69 = pool)
    {d : MachineData} {T : Nat} (hw : WordAt d.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T) (hT : 0 < T)
    (hT64 : T < 2 ^ 64) : zeroT.eval (A.envAt k g d) = false := by
  have hl : (A.envAt k g d).load o0 584 8 = BitVec.ofNat 64 T := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq (pool_region hA25 g), h69]
    show BitVec.ofNat 64 (wordOf d.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8) = _
    rw [hw.2]
  have hne : BitVec.ofNat 64 T ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT64] at this
    simp at this
    omega
  simp only [zeroT, SBool.eval, Sym.eval, hl, BinOp.apply, CmpOp.apply, low_W64, BitVec.and_self]
  simpa using hne

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The publication's refuted leaves** (`c748`'s at 1045, 1052, 8704, 8712): the pool ready
(`PoolAt`: the dispatch lock free and not poisoned, `T ≥ 1` workers, no thread panicking). -/
theorem leaf748 (t : Fin 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c748 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (XP σ0 m0 T sc.lines a t pool) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c748 t.val).i (c748 t.val).S).getD [])
    (hc : CondsOk ((c748 t.val).envAt k g st.data) l.conds)
    (hs : l.stop = .at 1045 ∨ l.stop = .at 1052 ∨ l.stop = .at 8704 ∨ l.stop = .at 8712) : False := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.1.1.1.1.1.1 l hl
  simp only [ok748L, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1045, h1052⟩, h8704⟩, h8712⟩, -⟩, -⟩ := h
  obtain ⟨σ, hB, hxp⟩ := hA.p.2.rt
  obtain ⟨-, h69, h2⟩ := hxp
  obtain ⟨L, ⟨⟨htop, hpp, -⟩, -⟩, -⟩ := hB.pool.1
  have hpa := (hpp h2).pool
  have hAs : Std (c748 t.val) := cB_std
  rcases hs with e | e | e | e
  · rw [e] at h1045
    simp only [bne_self_eq_false, Bool.false_or] at h1045
    have := cond_of_mem h1045 hc
    dsimp only at this
    rw [lockC_true (A := c748 t.val) rfl h69 (zero_at (b := 536) hpa.2.2.2.2.1 (o := 0) rfl (by decide))] at this
    cases this
  · rw [e] at h1052
    simp only [bne_self_eq_false, Bool.false_or] at h1052
    have := cond_of_mem h1052 hc
    dsimp only at this
    rw [panicC_false (A := c748 t.val) hAs hA hpa.2.2.2.2.2.2.2.2.2.2.2.2] at this
    cases this
  · rw [e] at h8704
    simp only [bne_self_eq_false, Bool.false_or] at h8704
    have := cond_of_mem h8704 hc
    dsimp only at this
    rw [poisonC_false (A := c748 t.val) rfl h69 (zero_at (b := 540) hpa.2.2.2.2.1 (o := 4) rfl (by decide))] at this
    cases this
  · rw [e] at h8712
    simp only [bne_self_eq_false, Bool.false_or] at h8712
    have := cond_of_mem h8712 hc
    dsimp only at this
    have hnw := hpa.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, -, -, -, -, h1⟩ := htop
    rw [zeroT_false (A := c748 t.val) rfl h69 hpa.2.2.2.2.2.2.2.2.1 h1 (by unfold NoWrap workerBytes at hnw; omega)] at this
    cases this

/-- **The join's refuted leaves** (`c790`'s at 1062, 1068, 1100, 1109, 8722, 8911): the pool between
the publication and the join (`PoolMid`), its bytes off `PubOff` and the statics as when it was
ready (`PoolAt`: the panic lock free and not poisoned, no payload, no thread panicking). -/
theorem leaf790 (t : Fin 3) {Y : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hYp : ∀ σ g d, Y σ g d → XP σ0 m0 T sc.lines a t pool σ g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c790 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c790 t.val).i (c790 t.val).S).getD [])
    (hc : CondsOk ((c790 t.val).envAt k g st.data) l.conds)
    (hs : l.stop = .at 1062 ∨ l.stop = .at 1068 ∨ l.stop = .at 1100 ∨ l.stop = .at 1109 ∨ l.stop = .at 8722 ∨
      l.stop = .at 8911) : False := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.2 l hl
  simp only [ok790L, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1062, hpan⟩, h8722⟩, h8911⟩, -⟩ := h
  obtain ⟨σ, hB, hy⟩ := hA.p.2.rt
  have h69 : g 69 = pool := (hYp _ _ _ hy).2.1
  obtain ⟨-, d0, ⟨-, ⟨hpa, -⟩, -⟩, -, hag, hst, -⟩ := hB.pool.1
  have hAs : Std (c790 t.val) := cB_std
  /- a word of the `Pool` off `PubOff`: as when the pool was ready -/
  have hw : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes →
      WordAt d0 (pool + BitVec.ofNat 64 o) n v → WordAt st.data.dmem (pool + BitVec.ofNat 64 o) n v :=
    fun {o n v} ho h0 => h0.of_agree fun i hi => by
      have e640 : poolBytes = 640 := rfl
      rw [addr_add]
      exact hag _ (by omega) fun hp => by unfold PubOff at hp; omega
  have hnp : NoPanic st.data.dmem :=
    hpa.2.2.2.2.2.2.2.2.2.2.2.2.of_agree fun i hi => hst _ (.inr (.inl (.inr (.inr (inRange_add_self hi)))))
  have hpl := hpa.2.2.2.2.2.1
  rcases hs with e | e | e | e | e | e
  · rw [e] at h1062
    simp only [bne_self_eq_false, Bool.false_or] at h1062
    have := cond_of_mem h1062 hc
    dsimp only at this
    rw [lockC_true (A := c790 t.val) rfl h69 (hw (by decide) (zero_at (b := 544) hpl (o := 0) rfl (by decide)))] at this
    cases this
  rotate_left 3
  · rw [e] at h8722
    simp only [bne_self_eq_false, Bool.false_or] at h8722
    have := cond_of_mem h8722 hc
    dsimp only at this
    rw [poisonC_false (A := c790 t.val) rfl h69 (hw (by decide) (zero_at (b := 548) hpl (o := 4) rfl (by decide)))] at this
    cases this
  · rw [e] at h8911
    simp only [bne_self_eq_false, Bool.false_or] at h8911
    have := cond_of_mem h8911 hc
    dsimp only at this
    rw [payC_false (A := c790 t.val) rfl h69 (hw (by decide) hpa.2.2.2.2.2.2.1)] at this
    cases this
  all_goals
    rw [e] at hpan
    simp only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_or] at hpan
    have := cond_of_mem hpan hc
    dsimp only at this
    rw [panicC_false (A := c790 t.val) hAs hA hnp] at this
    cases this

end

end

end ProverAsm.Bus.X64.Products.BL
