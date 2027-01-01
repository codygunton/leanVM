module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Calls
public import ProverAsm.Witness.X64.FromCommitted.Head.Cuts
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# `from_committed` up to the tasks: what its cuts carry

`Ctx` is the function's call. Its part `x` is the tail's context with the entry's machine, runtime and no slots' `Vec`
(`written = 0`), so that the tail's lemmas on the frame, the stack and the runtime's blocks hold here. `Ok` is what
the entry gives.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.FromCommitted.Tail (Area Clean RtNow Rc frameAlign outLow not_unm)
open ProverAsm.Witness.X64.BlockLanes.Into (tls0 malloc_mem free_mem)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)

@[expose] public section

/-- **A call of `from_committed`.** -/
structure Ctx where
  x : Tail.Ctx
  inst : Nat
  /-- The committed column and its length. -/
  col : BitVec 64
  len : Nat
  /-- The thread's block of thread-local storage. -/
  tb : BitVec 64
  /-- The pool's threads. -/
  T : Nat

/-- The blocks holding an input. -/
def Ctx.w (y : Ctx) : Nat := (y.inst + 511) / 512

/-- The constants' words, by label and offset. -/
def poolVals : List (Label × Nat × Nat) :=
  [(".LCPI205_0", 0, 0), (".LCPI205_0", 8, 1), (".LCPI205_0", 16, 2), (".LCPI205_0", 24, 3), (".LCPI205_1", 0, 102400),
    (".LCPI205_2", 0, 409600), (".LCPI205_3", 0, 819200), (".LCPI205_4", 0, 1228800), (".LCPI205_5", 0, 16)]

section
variable [Kraken.Labels]

/-- **What the entry gives.** -/
structure Ok (y : Ctx) : Prop where
  x : Tail.Ok y.x
  w0 : y.x.written = 0
  itEq : y.x.it = y.tb + addrOf inTaskDtpoffLabel
  rsi : y.x.m0.regs.get64 .rsi = BitVec.ofNat 64 y.x.nLog
  rdx : y.x.m0.regs.get64 .rdx = BitVec.ofNat 64 y.x.depth
  rcx : y.x.m0.regs.get64 .rcx = BitVec.ofNat 64 y.inst
  r8 : y.x.m0.regs.get64 .r8 = y.col
  r9 : y.x.m0.regs.get64 .r9 = BitVec.ofNat 64 y.len
  df : y.x.m0.df = false
  instLe : y.inst ≤ 2 ^ y.x.nLog
  lenGe : 25 * 2 ^ y.x.nLog ≤ y.len
  lenLt : y.len < 2 ^ 64
  sizeLt : 2560000 * y.w < 2 ^ 63
  ro : ∀ q ∈ labR.tail, Area y.x (addrOf q.1) q.2
  itRo : ∀ q ∈ labR.tail, Apart y.x.it 1 (addrOf q.1) q.2
  pools : ∀ q ∈ poolVals, WordAt y.x.m0.dmem (addrOf q.1 + BitVec.ofNat 64 q.2.1) 8 q.2.2
  poolAl : (addrOf ".LCPI205_0").toNat % 32 = 0
  topo : TopologyAt y.T y.x.m0.dmem
  TLt : y.T < 2 ^ 64
  itZero : WordAt y.x.m0.dmem y.x.it 1 0
  tlsArea : Area y.x (addrOf inTaskTlsIndexLabel) 16
  tlsOff : WordAt y.x.m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0

end

/-! ## The regions -/

theorem rs_ix {r j n : Nat} (hr : r < 9) (h : rs[r + 1]? = some (j, n)) : ∃ q, labR[r]? = some q ∧ j = 18 + r ∧ n = q.2 := by
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h =>
    simp only [rs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl, rfl⟩
  | r + 9, _ => omega

section
variable [Kraken.Labels] {y : Ctx}

/-- **The fixed regions' bases**: the frame's region, the labels, `IN_TASK`. -/
def BaseG (y : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 17 = y.x.fr ∧ (∀ r q, labR[r]? = some q → g (18 + r) = addrOf q.1) ∧ g 47 = y.x.it

theorem BaseG.congr {g g' : Nat → BitVec 64} (h : BaseG y g) (hg : ∀ j, 17 ≤ j → j ≤ 26 → g' j = g j)
    (h47 : g' 47 = g 47) : BaseG y g' := by
  refine ⟨(hg 17 (by omega) (by omega)).trans h.1, fun r q hr ↦ ?_, h47.trans h.2.2⟩
  have hlt : r < 9 := (List.getElem?_eq_some_iff.mp hr).1
  exact (hg _ (by omega) (by omega)).trans (h.2.1 r q hr)

/-- An edge keeps them. -/
theorem BaseG.next {g : Nat → BitVec 64} (h : BaseG y g) {A : Cut2} {k : Nat} [Host] {d : MachineData}
    {σ : List (Nat × Sym)} (hσ : ∀ j ∈ 47 :: List.range' 17 10, σ.lookup j = none) :
    BaseG y (gOf σ (A.envAt k g d)) := by
  have at' : ∀ j ∈ 47 :: List.range' 17 10, gOf σ (A.envAt k g d) j = g j := fun j hj ↦ by
    unfold gOf sv; rw [hσ j hj]; rfl
  exact h.congr (fun j h1 h2 ↦ at' j (List.mem_cons_of_mem _ (List.mem_range'_1.mpr ⟨h1, by omega⟩)))
    (at' 47 List.mem_cons_self)

/-- **The first eleven regions**: the frame, a label's or `IN_TASK`. -/
theorem reg_cases {c : Cut2} {t : List (Nat × Nat)} (hc : c.rs = rs ++ t) {g : Nat → BitVec 64} (hB : BaseG y g)
    {r : Nat} (hr : r < 11) {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = y.x.fr ∧ n = 232) ∨ (1 ≤ r ∧ r < 10 ∧ ∃ q, labR[r - 1]? = some q ∧ b = addrOf q.1 ∧ n = q.2) ∨
      (r = 10 ∧ b = y.x.it ∧ n = 1) := by
  rw [Cut.regions_get, hc, List.getElem?_append_left (by exact hr)] at h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hr | rfl
  · cases r with
    | zero =>
      simp only [rs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm.trans hB.1, h.2.symm⟩
    | succ r =>
      cases hj : rs[r + 1]? with
      | none => rw [hj] at h; cases h
      | some p =>
        obtain ⟨q, hq, h1, h2⟩ := rs_ix (r := r) (by omega) (j := p.1) (n := p.2) (by rw [hj])
        rw [hj] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact .inr (.inl ⟨by omega, hr, q, hq, by rw [← h.1, h1]; exact hB.2.1 r q hq, by rw [← h.2, h2]⟩)
  · simp only [rs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    exact .inr (.inr ⟨rfl, h.1.symm.trans hB.2.2, h.2.symm⟩)

omit [Kraken.Labels] in
/-- The window. -/
theorem reg_win {c : Cut2} {j N : Nat} (hc : c.rs = rs ++ [(j, N)]) {g : Nat → BitVec 64} :
    (c.regions g)[11]? = some (g j, N) := by
  rw [Cut.regions_get, hc]; rfl

omit [Kraken.Labels] in
theorem reg_le {c : Cut2} {j N : Nat} (hc : c.rs = rs ++ [(j, N)]) {g : Nat → BitVec 64} {r : Nat}
    {q : BitVec 64 × Nat} (h : (c.regions g)[r]? = some q) : r ≤ 11 := by
  rw [Cut.regions_get, hc] at h
  refine Classical.byContradiction fun hn ↦ ?_
  rw [List.getElem?_eq_none (by show 12 ≤ r; omega)] at h
  cases h

/-- **A byte of a label's region**: none of the runtime's, data memory, off the stack. -/
theorem Ok.labByte (hy : Ok y) {r : Nat} {q : Label × Nat} (hq : labR[r]? = some q) {i : Nat} (hi : i < q.2) :
    ¬ y.x.own (addrOf q.1 + BitVec.ofNat 64 i) ∧ (y.x.m0.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ scratchRet y.x.m0 y.x.S (addrOf q.1 + BitVec.ofNat 64 i) := by
  cases r with
  | zero =>
    obtain rfl : ("malloc@GOTPCREL", 8) = q := Option.some.inj hq
    exact hy.x.gotClean malloc_mem hi
  | succ r =>
    have ha := hy.ro q (List.mem_of_getElem? (i := r) hq)
    exact ⟨(ha.2.2.2 i hi).2, ha.1 i hi, (ha.2.2.2 i hi).1⟩

theorem Ok.labNoWrap (hy : Ok y) {r : Nat} {q : Label × Nat} (hq : labR[r]? = some q) : NoWrap (addrOf q.1) q.2 := by
  cases r with
  | zero =>
    obtain rfl : ("malloc@GOTPCREL", 8) = q := Option.some.inj hq
    exact (hy.x.rtAt.2.2.1 _ malloc_mem).2.1
  | succ r => exact (hy.ro q (List.mem_of_getElem? (i := r) hq)).2.1

/-- The regions of the cut `A` are data memory of the entry's, off the runtime and off the callees' stack. -/
def RegOk (y : Ctx) (A : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
    ¬ y.x.own (b + BitVec.ofNat 64 i) ∧ (y.x.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬ InRange y.x.lo (y.x.S - 224) (b + BitVec.ofNat 64 i)

theorem Ok.regByte (hy : Ok y) {c : Cut2} {t : List (Nat × Nat)} (hc : c.rs = rs ++ t) {g : Nat → BitVec 64}
    (hB : BaseG y g) {r : Nat} (hr : r < 11) {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ y.x.own (b + BitVec.ofNat 64 i) ∧ (y.x.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬ InRange y.x.lo (y.x.S - 224) (b + BitVec.ofNat 64 i) := by
  rcases reg_cases hc hB hr h with ⟨-, rfl, rfl⟩ | ⟨-, -, q, hq, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · have h := hy.x.frameByte hi
    exact ⟨hy.x.offStack _ h.2.1, (hy.x.stackClean h.2.1).2.1, h.2.2⟩
  · have h := hy.labByte hq hi
    exact ⟨h.1, h.2.1, fun h' ↦ h.2.2 (outLow h').2⟩
  · have ha := hy.x.itArea
    exact ⟨(ha.2.2.2 i hi).2, ha.1 i hi, fun h' ↦ (ha.2.2.2 i hi).1 (outLow h').2⟩

theorem Ok.regOk (hy : Ok y) {c : Cut2} (hc : c.rs = rs) {g : Nat → BitVec 64} (hB : BaseG y g) : RegOk y c g :=
  fun r b n h i hi ↦ by
    have hr : r < 11 := by
      rw [Cut.regions_get, hc] at h
      refine Classical.byContradiction fun hn ↦ ?_
      rw [List.getElem?_eq_none (by show 11 ≤ r; omega)] at h
      cases h
    exact hy.regByte (t := []) (by rw [hc, List.append_nil]) hB hr h hi

/-- **The alignment facts** of every cut. -/
theorem Ok.bounds (hy : Ok y) {c : Cut2} {t : List (Nat × Nat)} (hc : c.rs = rs ++ t)
    (hb : c.bounds = [frameAlign, poolAlign]) {g : Nat → BitVec 64} (hB : BaseG y g) [Host] {k : Nat} {d : MachineData} :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  have reg : ∀ {r j n : Nat}, rs[r]? = some (j, n) → r < 11 → (c.envAt k g d).base r = g j := fun {r j n} h hr ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hc, List.getElem?_append_left (by exact hr), h]; rfl
  rw [hb] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 72) (BitVec.ofNat 64 15)).toNat < 1
    rw [reg (j := 17) (n := 232) rfl (by decide), hB.1]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨h1, h2, h3⟩ := hy.x.fr_toNat
    have ha := hy.x.align
    rw [BitVec.toNat_add, show (BitVec.ofInt 64 72).toNat = 72 from rfl]
    omega
  · show (BinOp.apply .and .W64 ((c.envAt k g d).base 2 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [reg (j := 19) (n := 32) rfl (by decide), hB.2.1 1 _ rfl]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
      show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hy.poolAl]
    exact Nat.one_pos

/-! ## The frame -/

/-- The cuts' heap part: every byte that may have changed off the dirty ranges. -/
abbrev Hx (y : Ctx) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a ↦ y.x.Out a ∨ Unm y.x.m0 a

variable [Host] {k : Nat}

omit [Kraken.Labels] [Host] in
theorem inRange_of {a b : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) : InRange b n a := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  omega

/-- A byte of the ranges that a walk writes: the frame's, `IN_TASK`, the window's. -/
theorem lim_cases {A : Cut2} {t : List (Nat × Nat)} (hA : A.rs = rs ++ t) {g : Nat → BitVec 64} (hB : BaseG y g)
    {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q = (0, 0, 224) ∨ q = (10, 0, 1) ∨ ∃ p, t = [p] ∧ q = (11, 0, p.2)) {a : BitVec 64}
    (h : InLim (A.envAt k g d) lim a) :
    InRange y.x.fr 224 a ∨ ((10, 0, 1) ∈ lim ∧ InRange y.x.it 1 a) ∨ ∃ p, t = [p] ∧ InRange (g p.1) p.2 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  rcases hl q hq with rfl | rfl | ⟨p, rfl, rfl⟩
  · rcases reg_cases hA hB (by decide : 0 < 11) hb' with ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    exact .inl (inRange_of (by simp only at h1; omega) h2)
  · rcases reg_cases hA hB (by decide : 10 < 11) hb' with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, rfl, -⟩ <;> try omega
    exact .inr (.inl ⟨hq, inRange_of (by simp only at h1; omega) h2⟩)
  · rw [reg_win hA] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact .inr (.inr ⟨p, rfl, inRange_of (by simp only at h1; omega) h2⟩)

/-- A byte of the frame is in every cut's dirty range. -/
theorem Ok.cov (hy : Ok y) {B : Cut2} {t : List (Nat × Nat)} (hB : B.rs = rs ++ t) (hd : (0, 0, 224) ∈ B.dirty)
    {g : Nat → BitVec 64} (hg : BaseG y g) {d : MachineData} {a : BitVec 64} (h : InRange y.x.fr 224 a) :
    InLim (B.envAt k g d) B.dirty a := by
  have hf := hy.x.fr_toNat
  have hr : (B.envAt k g d).regions[0]? = some (y.x.fr, 232) := by
    show (B.regions g)[0]? = _
    rw [Cut.regions_get, hB, ← hg.1]; rfl
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have := a.isLt
  exact ⟨_, hd, _, _, hr, by show y.x.fr.toNat + 0 ≤ _; omega, by show _ < y.x.fr.toNat + 224; omega⟩

omit [Host] in
/-- A byte of the frame is on the stack. -/
theorem Ok.frameClean (hy : Ok y) {a : BitVec 64} (h : InRange y.x.fr 224 a) : Clean y.x a ∧ scratch y.x.m0 y.x.S a := by
  have hf := hy.x.fr_toNat
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have := a.isLt
  have hs := hy.x.scratchOf (a := a) (by omega) (by omega)
  exact ⟨hy.x.stackClean (by unfold scratch scratchRet InRange at *; omega), hs⟩

omit [Host] in
/-- A byte of one of the function's blocks is outer memory. -/
theorem blockOut {bs : List (BitVec 64 × Nat)} {d : DataMem} (hrt : RtNow y.x bs d) {b : BitVec 64 × Nat}
    (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) : y.x.Out p ∨ Unm y.x.m0 p :=
  (hrt.block hb hp).imp_left fun h ↦ .inr (.inl h)

omit [Host] in
/-- **A window in one of the function's blocks is a new region.** -/
theorem Ok.freshWin (hy : Ok y) {B : Cut2} {j N : Nat} (hB : B.rs = rs ++ [(j, N)]) (hN : 0 < N) (hbo : 11 ∈ B.born)
    {g : Nat → BitVec 64} (hg : BaseG y g) {d : MachineData} {bs : List (BitVec 64 × Nat)} (hrt : RtNow y.x bs d.dmem)
    {b : BitVec 64 × Nat} (hb : b ∈ bs) {o : Nat} (ho : o + N ≤ b.2) (hj : g j = b.1 + BitVec.ofNat 64 o) :
    Fresh2 y.x.m0 d y.x.Out B g 11 := by
  obtain ⟨hm, hw, -⟩ := hrt.blockAt hb
  have at' : ∀ i < N, InRange b.1 b.2 (g j + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact Tramp.Run.inRange_add (by omega)
  intro r hr b' n' hb'
  obtain rfl : r = 11 := Nat.le_antisymm (reg_le hB hb') hr
  rw [reg_win hB] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  refine ⟨fun i hi ↦ ?_, ?_, fun r b2 n hne hb2 _ ↦ ?_, fun h ↦ absurd hbo h,
    fun _ i hi ↦ (blockOut hrt hb (at' i hi)).imp_right Option.isNone_iff_eq_none.mp⟩
  · rw [hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  · rw [hj]; exact NoWrap.shift hw (by omega) hN
  · have hr : r < 11 := by have := reg_le hB hb2; omega
    have hn : 0 < n := by
      rcases reg_cases hB hg hr hb2 with ⟨-, -, rfl⟩ | ⟨-, -, q, hq, -, rfl⟩ | ⟨-, -, rfl⟩
      · decide
      · have : ∀ q ∈ labR, 0 < q.2 := by decide
        exact this q (List.mem_of_getElem? hq)
      · decide
    refine apart_of_ne hN hn fun i hi i' hi' e ↦ ?_
    have hc := hy.regByte hB hg hr hb2 hi'
    rcases hrt.block hb (at' i hi) with h | h
    · exact hc.1 (.inl (e ▸ h))
    · exact not_unm hc.2.1 (e ▸ h)

end

end

end ProverAsm.Witness.X64.FromCommitted.Head
