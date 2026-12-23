module

public import ProverAsm.Bus.X64.Products.RL.B.Loop
public import ProverAsm.Bus.X64.Products.RL.B.Alloc

/-!
# `RL`'s scalar message (part b): the `coarsen`s' loops' facts along the edges

`lkS t i`: what a leaf from tree `t`'s cut at directive `i` gives each target of the `coarsen`s'
walks, the ghosts it sets (`some s`) or keeps (`none`) and the branch it takes; the walks' modules
decide it (`lkOk`). `LI_step`: the loops' facts at the target from those at the source, and along a
loop's edge the measure `M` down (the bytes left, then the cut's rank `rk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A `coarsen`'s cut's rank in its loop, `k` past its first loop's head. -/
def rkO : Nat → Nat
  | 0 => 1 | 25 => 1 | 73 => 2 | 67 => 3 | 62 => 4 | 63 => 4 | 40 => 5 | _ => 0

/-- The loops' measure at a `coarsen`'s cut `k` past its first loop's head: the bytes left and the
rank. -/
def MO (k : Nat) (g : Nat → BitVec 64) : Nat :=
  (match k with
    | 0 | 3 => (g 1112).toNat
    | 25 | 28 => (g 1114 - g 1119).toNat
    | _ => (g 1114 - g 1118).toNat) + rkO k

/-- The loops' measure at a `coarsen`'s cut at directive `i`, its first loop's head `b`. -/
def MG (b i : Nat) (g : Nat → BitVec 64) : Nat := MO (i - b) g

/-- The loops' measure at tree `t`'s cut at directive `i`. -/
def M (i : Nat) (g : Nat → BitVec 64) : Nat := if i < 6504 then MG 6413 i g else MG 6504 i g

/-- The second loop's cuts, past the first's head. -/
def lp2 : List Nat := [25, 28, 40, 62, 63, 67, 73]

/-- A loop's edge, from `k` to `k'` past the first loop's head. -/
def isLoopO (k k' : Nat) : Bool := (k == 0 && k' == 3) || (k == 3 && k' == 0) || (lp2.contains k && lp2.contains k')

/-- A loop's edge of a `coarsen`, its first loop's head `b`. -/
def isLoopG (b i n : Nat) : Prop := b ≤ i ∧ b ≤ n ∧ isLoopO (i - b) (n - b) = true

/-- A loop's edge. -/
def isLoop (i n : Nat) : Prop := if i < 6504 then isLoopG 6413 i n else isLoopG 6504 i n

/-! ### The edges -/

section
variable [Kraken.Labels]

theorem ev_none {env : Env} {j : Nat} : ((none : Option Sym).getD (.var j)).eval env = env.vars j := rfl

theorem ev_var {env : Env} {j j' : Nat} : ((some (Sym.var j')).getD (.var j)).eval env = env.vars j' := rfl

theorem ev_p16 {env : Env} {j : Nat} : (p16.getD (.var j)).eval env = env.base 26 + 16#64 := by
  show env.base 26 + BitVec.ofInt 64 16 = _
  rfl

theorem ev_m16 {env : Env} {j : Nat} :
    ((some (Sym.bin .add .W64 (.lit 18446744073709551600) (.var 1112))).getD (.var j)).eval env =
      BitVec.ofNat 64 18446744073709551600 + env.vars 1112 := by
  simp only [Option.getD_some, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_shl4 {env : Env} {j l : Nat} :
    ((some (Sym.bin .shl .W64 (.var l) (.lit 4))).getD (.var j)).eval env = BitVec.ofNat 64 (16 * (env.vars l).toNat) := by
  rw [Option.getD_some, shl_eval (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
  rfl

theorem ev_end {env : Env} {j p l : Nat} :
    ((some (Sym.bin .add .W64 (.var p) (.bin .shl .W64 (.var l) (.lit 4)))).getD (.var j)).eval env =
      env.vars p + BitVec.ofNat 64 (16 * (env.vars l).toNat) := by
  have := ev_shl4 (env := env) (j := j) (l := l)
  rw [Option.getD_some] at this ⊢
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this ⊢
  rw [this]

theorem c12_ne {env : Env} (h : c12.1.eval env = c12.2) : env.vars 1112 ≠ 0 := by
  intro h0
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars 1112) (env.vars 1112)) (BitVec.ofNat 64 0) = false := h
  rw [h0] at h'
  revert h'
  decide

theorem c19_ne {env : Env} (h : c19.1.eval env = c19.2) : env.vars 1119 ≠ env.vars 1114 := by
  intro he
  have h' : CmpOp.apply .eq .W64 (env.vars 1119) (env.vars 1114) = false := h
  rw [cmpEq64, he] at h'
  simp at h'

end

section
variable {s : Src} {g g' : Nat → BitVec 64}

theorem bv_add_sub_add (p x y : BitVec 64) : p + x - (p + y) = x - y := by
  conv_lhs => rw [← BitVec.sub_add_cancel x y]
  rw [show p + (x - y + y) = x - y + (p + y) by ac_rfl, BitVec.add_sub_cancel]

/-- The bytes from a run to the end: `16` a run left. -/
theorem left_toNat {j i : Nat} (he : EF s g) (hi : i ≤ (g s.lp).toNat) (hj : At16 s g j i) :
    (g 1114 - g j).toNat = 16 * ((g s.lp).toNat - i) := by
  obtain ⟨h14, h63⟩ := he
  unfold At16 at h14 hj
  rw [h14, hj, bv_add_sub_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 16 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 16 * (g s.lp).toNat < 2 ^ 64 by omega)]
  omega

/-- The first loop's next run: the bytes left down by `16`. -/
theorem H1.next_lt (h : H1 s g) (hne : g 1112 ≠ 0) (h2 : g' 1112 = BitVec.ofNat 64 18446744073709551600 + g 1112) :
    (g' 1112).toNat + 1 < (g 1112).toNat := by
  obtain ⟨⟨-, h63⟩, i, hi, -, h12⟩ := h
  have hiL : i < (g s.lp).toNat := lt_of_left_ne (h12 ▸ hne)
  rw [h2, h12, show (g s.lp).toNat - i = (g s.lp).toNat - (i + 1) + 1 by omega, neg16_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A run before the end: the bytes to the end at least `16` more than the next's. -/
theorem Pos.next_lt {j j' : Nat} (he : EF s g) (hp : Pos s g j) (hne : g j ≠ g 1114)
    (hj : g' j' = g j + 16#64) (h4 : g' 1114 = g 1114) (hpp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) :
    (g' 1114 - g' j').toNat + 16 ≤ (g 1114 - g j).toNat ∧ Pos s g' j' := by
  obtain ⟨i, hi, hji⟩ := hp
  have hiL : i < (g s.lp).toNat := lt_of_ne_end hi (by rw [← hji, ← he.1]; exact hne)
  have hp' := Pos.next hiL hji hj hpp hl
  have hj' : At16 s g' j' (i + 1) := by unfold At16 at *; rw [hj, hji, hpp, ofNat_add16]
  refine ⟨?_, hp'⟩
  rw [left_toNat he hi hji, left_toNat (he.congr h4 hpp hl) (by rw [hl]; omega) hj', hl]
  omega

end

/-- A `coarsen`'s targets: from its first loop's head on. -/
theorem lkC_tgt {s : Src} {b i n : Nat} {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)}
    (h : (n, cs, ls) ∈ lkC s b i) : b ≤ n ∧ n ≤ b + 73 := by
  unfold lkC at h
  split at h
  · unfold lkO at h
    split at h <;> simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h <;>
      omega
  · simp at h

section
variable [Kraken.Labels]

/- A `coarsen`'s cut's facts and measure, past its first loop's head. -/
set_option hygiene false in
local macro "lsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [LIg, MG, Nat.le_add_right, Nat.le_refl,
  ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self, LO, MO, rkO] $[$loc]?)

/- Not a loop's edge. -/
set_option hygiene false in
local macro "noloop" : tactic =>
  `(tactic| (intro hl; simp only [isLoopG, Nat.add_sub_cancel_left, Nat.sub_self] at hl; exact absurd hl.2.2 (by decide)))

/-- **The loops' facts along a `coarsen`'s edge**. -/
theorem LIC_step {s : Src} {b i n : Nat} {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)}
    (hp : (n, cs, ls) ∈ lkC s b i) {env : Env} {g' : Nat → BitVec 64}
    (hc : ∀ c ∈ cs, c.1.eval env = c.2) (hg : ∀ q ∈ ls, g' q.1 = (q.2.getD (.var q.1)).eval env)
    (hb : (i = b + 3 → env.base 26 = env.vars 1113) ∧ (i = b + 28 → env.base 26 = env.vars 1119))
    (hA : LIg s b i env.vars) :
    LIg s b n g' ∧ (isLoopG b i n → MG b n g' < MG b i env.vars) := by
  unfold lkC at hp
  split at hp
  swap
  · simp at hp
  rename_i hbi
  obtain ⟨k, rfl⟩ : ∃ k, i = b + k := ⟨i - b, by omega⟩
  rw [Nat.add_sub_cancel_left] at hp
  unfold lkO at hp
  split at hp
  · /- the first loop's head, to its body -/
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kp, List.forall_mem_cons] at hg
    obtain ⟨e12, e13, e14, -, epp, elp, -⟩ := hg
    have e12 : g' 1112 = env.vars 1112 := e12
    have hne : env.vars 1112 ≠ 0 := c12_ne (hc c12 (List.mem_singleton_self _))
    have hA : H1 s env.vars := by lsimp at hA; exact hA
    refine ⟨by lsimp; exact ⟨hA.congr e12 e13 e14 epp elp, by rw [e12]; exact hne⟩, fun _ => ?_⟩
    lsimp
    rw [e12]; omega
  · /- the first loop's body, to its head or the kept run -/
    have hA3 : H1 s env.vars ∧ env.vars 1112 ≠ 0 := by lsimp at hA; exact hA
    have hb3 := hb.1 rfl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [kp, List.forall_mem_cons] at hg
      obtain ⟨e13, e12, e14, -, epp, elp, -⟩ := hg
      rw [ev_p16, hb3] at e13
      rw [ev_m16] at e12
      have hlt := H1.next_lt hA3.1 hA3.2 e12
      refine ⟨by lsimp; exact H1.next hA3.1 hA3.2 e12 e13 e14 epp elp, fun _ => ?_⟩
      lsimp
      omega
    · simp only [kp, List.forall_mem_cons] at hg
      obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
      rw [ev_p16, hb3] at e18
      exact ⟨by lsimp; exact H1.nx hA3.1 hA3.2 e18 e14 epp elp, by noloop⟩
  /- the cuts holding the next run: to the next -/
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kN, kp, List.forall_mem_cons] at hg
    obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
    have e18 : g' 1118 = env.vars 1118 := e18
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e18 epp elp⟩, ?_⟩
    noloop
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kN, kp, List.forall_mem_cons] at hg
    obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
    have e18 : g' 1118 = env.vars 1118 := e18
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e18 epp elp⟩, ?_⟩
    noloop
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [kN, kp, List.forall_mem_cons] at hg
      obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
      have e18 : g' 1118 = env.vars 1118 := e18
      have e14 : g' 1114 = env.vars 1114 := e14
      refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e18 epp elp⟩, ?_⟩
      intro _; lsimp; rw [e18, e14]; omega
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kN, kp, List.forall_mem_cons] at hg
    obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
    have e18 : g' 1118 = env.vars 1118 := e18
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e18 epp elp⟩, ?_⟩
    intro _; lsimp; rw [e18, e14]; omega
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kN, kp, List.forall_mem_cons] at hg
    obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
    have e18 : g' 1118 = env.vars 1118 := e18
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e18 epp elp⟩, ?_⟩
    intro _; lsimp; rw [e18, e14]; omega
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kN, kp, List.forall_mem_cons] at hg
    obtain ⟨e18, e14, -, epp, elp, -⟩ := hg
    have e18 : g' 1118 = env.vars 1118 := e18
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e18 epp elp⟩, ?_⟩
    intro _; lsimp; rw [e18, e14]; omega
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kp, List.forall_mem_cons] at hg
    obtain ⟨e19, e14, -, epp, elp, -⟩ := hg
    have e19 : g' 1119 = env.vars 1118 := e19
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.copy e19 epp elp⟩, ?_⟩
    noloop
  · have hA : EF s env.vars ∧ Pos s env.vars 1118 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [kp, List.forall_mem_cons] at hg
    obtain ⟨e19, e14, -, epp, elp, -⟩ := hg
    have e19 : g' 1119 = env.vars 1118 := e19
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.copy e19 epp elp⟩, ?_⟩
    intro _; lsimp; rw [e19, e14]; omega
  · /- the second loop's head, to its body -/
    have hA : EF s env.vars ∧ Pos s env.vars 1119 := by lsimp at hA; exact hA
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    have hne := c19_ne (hc c19 (List.mem_singleton_self _))
    simp only [kp, List.forall_mem_cons] at hg
    obtain ⟨e19, e14, -, epp, elp, -⟩ := hg
    have e19 : g' 1119 = env.vars 1119 := e19
    have e14 : g' 1114 = env.vars 1114 := e14
    refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hA.2.congr e19 epp elp, by rw [e19, e14]; exact hne⟩,
      fun _ => ?_⟩
    lsimp
    rw [e19, e14]; omega
  · /- the second loop's body: to its head, the push or the growth -/
    have hA : EF s env.vars ∧ Pos s env.vars 1119 ∧ env.vars 1119 ≠ env.vars 1114 := by lsimp at hA; exact hA
    have hb28 := hb.2 rfl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [kp, List.forall_mem_cons] at hg
      obtain ⟨ej, e14, -, epp, elp, -⟩ := hg
      rw [ev_p16, hb28] at ej
      have e14 : g' 1114 = env.vars 1114 := e14
      obtain ⟨hlt, hpos⟩ := Pos.next_lt hA.1 hA.2.1 hA.2.2 ej e14 epp elp
      refine ⟨by lsimp; exact ⟨hA.1.congr e14 epp elp, hpos⟩, fun _ => ?_⟩
      lsimp
      omega
  · simp at hp

/-- **The loops' facts into a `coarsen`**: its first loop's head, from the source's runs. -/
theorem LIE_step {s : Src} {b n : Nat} {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)}
    (hp : (n, cs, ls) ∈ lkE s b) {env : Env} {g' : Nat → BitVec 64}
    (hg : ∀ q ∈ ls, g' q.1 = (q.2.getD (.var q.1)).eval env) (hL : 16 * (env.vars s.lp).toNat < 2 ^ 63) :
    n = b ∧ LIg s b n g' := by
  simp only [lkE, List.mem_singleton, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  simp only [List.forall_mem_cons] at hg
  obtain ⟨e14, e13, e12, -, epp, elp, -⟩ := hg
  rw [ev_end] at e14
  rw [ev_shl4] at e12
  have e13 : g' 1113 = env.vars s.pp := e13
  have epp : g' s.pp = env.vars s.pp := epp
  have elp : g' s.lp = env.vars s.lp := elp
  refine ⟨rfl, ?_⟩
  simp only [LIg, Nat.le_refl, ↓reduceIte, Nat.sub_self, LO]
  refine ⟨⟨by unfold At16; rw [e14, epp, elp], by rw [elp]; exact hL⟩, 0, Nat.zero_le _, ?_, ?_⟩
  · unfold At16; rw [e13, epp]; simp
  · rw [e12, elp, Nat.sub_zero]

/-- **The loops' facts along an edge of the `coarsen`s' walks** (`lkS`), the measure down along a
loop's. -/
theorem LI_step {t i n : Nat} {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)}
    (hp : (n, cs, ls) ∈ lkS t i) {env : Env} {g' : Nat → BitVec 64}
    (hc : ∀ c ∈ cs, c.1.eval env = c.2) (hg : ∀ q ∈ ls, g' q.1 = (q.2.getD (.var q.1)).eval env)
    (hb : (i = 6416 ∨ i = 6507 → env.base 26 = env.vars 1113) ∧ (i = 6441 ∨ i = 6532 → env.base 26 = env.vars 1119))
    (hL : (i = 6399 → 16 * (env.vars (src1 t).lp).toNat < 2 ^ 63) ∧ (i = 6498 → 16 * (env.vars src2.lp).toNat < 2 ^ 63))
    (hA : LIc t i env.vars) :
    LIc t n g' ∧ (isLoop i n → M n g' < M i env.vars) := by
  unfold lkS at hp
  split_ifs at hp with e99 e98 elt
  · obtain ⟨rfl, h⟩ := LIE_step hp hg (hL.1 e99)
    subst e99
    refine ⟨by simp only [LIc, show (6413 : Nat) < 6504 by decide, ↓reduceIte]; exact h, fun hl => ?_⟩
    simp only [isLoop, isLoopG] at hl; exact absurd hl (by decide)
  · obtain ⟨rfl, h⟩ := LIE_step hp hg (hL.2 e98)
    subst e98
    refine ⟨by simp only [LIc, show ¬(6504 : Nat) < 6504 by decide, ↓reduceIte]; exact h, fun hl => ?_⟩
    simp only [isLoop, isLoopG] at hl; exact absurd hl (by decide)
  · have hn := lkC_tgt hp
    have hA : LIg (src1 t) 6413 i env.vars := by simp only [LIc, elt, ↓reduceIte] at hA; exact hA
    have h := LIC_step hp hc hg ⟨fun h => hb.1 (.inl h), fun h => hb.2 (.inl h)⟩ hA
    refine ⟨by simp only [LIc, show n < 6504 by omega, ↓reduceIte]; exact h.1, fun hl => ?_⟩
    simp only [isLoop, elt, ↓reduceIte] at hl
    simp only [M, elt, show n < 6504 by omega, ↓reduceIte]
    exact h.2 hl
  · have hn := lkC_tgt hp
    have hA : LIg src2 6504 i env.vars := by simp only [LIc, elt, ↓reduceIte] at hA; exact hA
    have h := LIC_step hp hc hg ⟨fun h => hb.1 (.inr h), fun h => hb.2 (.inr h)⟩ hA
    refine ⟨by simp only [LIc, show ¬n < 6504 by omega, ↓reduceIte]; exact h.1, fun hl => ?_⟩
    simp only [isLoop, elt, ↓reduceIte] at hl
    simp only [M, elt, show ¬n < 6504 by omega, ↓reduceIte]
    exact h.2 hl

end

end

end ProverAsm.Bus.X64.Products.RL.B
