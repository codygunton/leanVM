module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Step

/-!
# `next` (x86-64): the values of the iterator's steps

- `eval_cmpEq`, `eval_isZero`: the walks' conditions on numbers; `load_word`: a load of a word.
- The iterator's addresses (`hintAddr_eq_iff`, `listAddr_eq_iff`, `listAddr_zero`, `hintAddr_zero`).
- The hints left at a position (`rem_none_hi`, `rem_some_len`, `rem_some`, `rem_next`).
- `win_read`, `win_blk`: the two kinds of windows.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)

public section

/-! ## Conditions -/

section
variable [Kraken.Labels]

theorem eval_cmpEq {E : Env} {a b : Sym} :
    (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- A walk's negated condition. -/
theorem eval_not {E : Env} {b : SBool} : (SBool.not b).eval E = !b.eval E := rfl

theorem eval_isZero {E : Env} {s : Sym} :
    (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = decide (s.eval E = 0#64) := by
  rw [eval_cmpEq]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]

end

/-! ## Addresses

The addresses are compared as offsets from one base (`offset_inj`), so no step reasons about a sum modulo `2 ^ 64`. -/

/-- Offsets below `2 ^ 64` from one base give one address only when they are equal. -/
theorem offset_inj {b : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : b + BitVec.ofNat 64 x = b + BitVec.ofNat 64 y) : x = y := by
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1

/-- An offset within a range that does not wrap around, from a base that is not null, is below `2 ^ 64`. -/
theorem offset_lt {b : BitVec 64} {x m : Nat} (h0 : b ≠ 0#64) (hnw : NoWrap b m) (hx : x ≤ m) : x < 2 ^ 64 := by
  have hb : 0 < b.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at hnw
  omega

theorem toNat_hintAddr {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n))
    (hj : j < n) : (hintAddr hp i j).toNat = (hp i).toNat + 40 * j := by
  unfold NoWrap at hnw
  exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)

/-- Two hints' addresses of a list, `j ≤ n`, are equal only for the same hint. -/
theorem hintAddr_eq_iff {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n))
    (h0 : hp i ≠ 0#64) (hj : j ≤ n) : hintAddr hp i j = hintAddr hp i n ↔ j = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : 40 * j = 40 * n :=
    offset_inj (offset_lt h0 hnw (Nat.mul_le_mul_left 40 hj)) (offset_lt h0 hnw (Nat.le_refl _)) h
  omega

/-- Two lists' addresses, both at most the lists' count, are equal only for the same list. -/
theorem listAddr_eq_iff {e : PlanEnv} {i j : Nat} (hnw : NoWrap e.lists (32 * e.n))
    (h0 : e.lists ≠ 0#64) (hi : i ≤ e.n) (hj : j ≤ e.n) : listAddr e i = listAddr e j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : 32 * i = 32 * j := offset_inj (offset_lt h0 hnw (Nat.mul_le_mul_left 32 hi))
    (offset_lt h0 hnw (Nat.mul_le_mul_left 32 hj)) h
  omega

/-- A list's address is null only past the last list, at the top of memory. -/
theorem listAddr_zero {e : PlanEnv} {i : Nat} (hnw : NoWrap e.lists (32 * e.n))
    (h0 : e.lists ≠ 0#64) (hi : i ≤ e.n) (h : listAddr e i = 0#64) : i = e.n := by
  by_cases h1 : e.lists.toNat + 32 * i < 2 ^ 64
  · refine absurd (BitVec.eq_of_toNat_eq ?_) h0
    have h2 : (listAddr e i).toNat = e.lists.toNat + 32 * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ h1
    rw [h] at h2
    exact Nat.eq_zero_of_add_eq_zero_right h2.symm
  · clear h
    unfold NoWrap at hnw
    omega

/-! ## The hints left -/

theorem rem_none_hi {ls : List (List RHint × Nat)} {hi : Nat} : (IterPos.mk hi hi none).rem ls = [] := by
  simp [IterPos.rem]

theorem rem_some_len {ls : List (List RHint × Nat)} {i hi : Nat} :
    (IterPos.mk i hi (some (lenOf ls (i - 1)))).rem ls = (IterPos.mk i hi none).rem ls := by
  simp [IterPos.rem, lenOf]

theorem rem_some {ls : List (List RHint × Nat)} {i hi j : Nat} {x : RHint}
    (hx : (ls.getD (i - 1) ([], 0)).1[j]? = some x) :
    (IterPos.mk i hi (some j)).rem ls = x :: (IterPos.mk i hi (some (j + 1))).rem ls := by
  obtain ⟨hj, hxj⟩ := List.getElem?_eq_some_iff.mp hx
  simp only [IterPos.rem]
  rw [List.drop_eq_getElem_cons hj, hxj, List.cons_append]

theorem hintAddr_zero {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n)) (h0 : hp i ≠ 0#64) (hj : j ≤ n)
    (h : hintAddr hp i j = 0#64) : j = n := by
  by_cases h1 : (hp i).toNat + 40 * j < 2 ^ 64
  · have h2 : (hintAddr hp i j).toNat = (hp i).toNat + 40 * j := NativeRustcX64.Sym.toNat_add_ofNat _ _ h1
    rw [h] at h2
    exact absurd (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_add_eq_zero_right h2.symm)) h0
  · clear h
    unfold NoWrap at hnw
    omega

theorem hintAddr_succ {hp : Nat → BitVec 64} {i j : Nat} : hintAddr hp i j + 40#64 = hintAddr hp i (j + 1) := by
  unfold hintAddr
  rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
  rfl

theorem listAddr_succ {e : PlanEnv} {i : Nat} : listAddr e i + 32#64 = listAddr e (i + 1) := by
  unfold listAddr
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
  rfl

/-- **Into the next list.** -/
theorem rem_next {ls : List (List RHint × Nat)} {i hi : Nat} (h : i < hi) (hl : hi ≤ ls.length) :
    (IterPos.mk (i + 1) hi (some 0)).rem ls = (IterPos.mk i hi none).rem ls := by
  have hi' : i < ls.length := by omega
  simp only [IterPos.rem, Nat.add_sub_cancel, List.drop_zero, List.nil_append]
  rw [List.drop_eq_getElem_cons hi', show hi - i = (hi - (i + 1)) + 1 by omega, List.take_succ_cons, List.flatMap_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  rfl

/-! ## The measure -/

theorem μ_hint {g g' : Nat → BitVec 64} {d d' : MachineData} : μ 4 g' d' < μ 1 g d := by
  unfold μ; simp only [W, T]; omega

theorem μ_end {g g' : Nat → BitVec 64} {d d' : MachineData} (h : listsLeft g' = listsLeft g) : μ 2 g' d' < μ 1 g d := by
  unfold μ; simp only [W, T, h]; omega

theorem μ_list {g g' : Nat → BitVec 64} {d d' : MachineData} (h : listsLeft g' = listsLeft g) : μ 3 g' d' < μ 2 g d := by
  unfold μ; simp only [W, h]; omega

theorem μ_next {g g' : Nat → BitVec 64} {d d' : MachineData} (h : listsLeft g' < listsLeft g) : μ 1 g' d' < μ 3 g d := by
  unfold μ; simp only [W, T]; omega

/-! ## Loads -/

section
variable [Kraken.Labels]

/-- **A load of a word** of `n` bytes that memory holds. -/
theorem load_word {env : Env} {r off n v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

omit [Kraken.Labels] in
theorem toNat_of_ofNat {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [Kraken.Labels] in
/-- A word's value fits it. -/
theorem word_lt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n := h.2 ▸ wordOf_lt_pow d a n

/-! ## Windows -/

variable {c : NC} {cur : List Region} {B : Cut2} {r : Nat} {b : BitVec 64} {n : Nat}

/-- **A window into what the function reads.** -/
theorem win_read (he : c.Entry) (hr : ReadsIn c.R b n) (hnw : NoWrap b n) (hn : 0 < n) (hro : r ∈ B.ro) (hbo : r ∉ B.born) :
    c.x.Win cur B r b n := by
  have hq : ∀ q, InRange b n q → c.R q := fun q h ↦ by obtain ⟨i, hi, rfl⟩ := at_off h; exact hr i hi
  refine .inl ⟨clean_own (x := c.x) he.fn hnw fun q h ↦ .inl (hq q h), hbo, fun h ↦ absurd hro h, fun j b' n' hb hj ↦ ?_⟩
  have hj : j ∉ c.x.ro := hj.resolve_left fun h ↦ h hro
  obtain ⟨-, hn'⟩ := base_clean he j b' n' hb
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨i', hi', e⟩ := addr_of_range h3 h4
  have hR := hr i hi
  rcases (NC.ok he).wr j b' n' hb hj i' hi' with h | h
  · exact (he.fn.sep _ h).1 (e ▸ hR)
  · exact (he.fn.own _ (.inl hR)).2 (e ▸ h)

/-- **A window into a block.** -/
theorem win_blk {p : Region} (hp : p ∈ cur) (hw : Fun.Within b n p) (hbo : r ∈ B.born) : c.x.Win cur B r b n :=
  .inr ⟨hbo, p, hp, hw⟩

omit [Kraken.Labels] in
theorem Within.noWrap {p : Region} (hw : Fun.Within b n p) (h : NoWrap p.1 p.2) : NoWrap b n := by
  unfold Fun.Within at hw
  unfold NoWrap at *
  omega

omit [Kraken.Labels] in
theorem Within.mapped {d : DataMem} {p : Region} (hw : Fun.Within b n p) (h : Mapped d p.1 p.2) : Mapped d b n := fun i hi ↦ by
  obtain ⟨i', hi', e⟩ := at_off (hw.byte hi)
  rw [e]
  exact h i' hi'

theorem PhA.reads {g : Nat → BitVec 64} {m : MachineData} (h : PhA c cur g m) (he : c.Entry) :
    ∀ q, c.R q → m.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ h.same.seen he h.held.own q (.inl (.inl hq))

/-- The function's own bytes stay data memory. -/
theorem PhA.own_mapped {g : Nat → BitVec 64} {m : MachineData} (h : PhA c cur g m) (he : c.Entry) {q : BitVec 64}
    (hq : c.R q ∨ InRegions [(c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)] q) : (m.dmem.get? q).isSome := by
  rw [h.same.seen he h.held.own q (hq.imp .inl .inl)]
  rcases hq with hq | ⟨b, hb, hq⟩
  · exact (he.fn.own _ (.inl hq)).1
  · exact (he.fn.own _ (.inr (he.wr b (List.mem_cons_of_mem _ hb) q hq))).1

theorem mapped_read {d : DataMem} (he : c.Entry) (hs : ∀ q, c.R q → d.get? q = c.m0.dmem.get? q) (hr : ReadsIn c.R b n) :
    Mapped d b n := fun i hi ↦ by
  rw [hs _ (hr i hi)]
  exact (he.fn.own _ (.inl (hr i hi))).1

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
