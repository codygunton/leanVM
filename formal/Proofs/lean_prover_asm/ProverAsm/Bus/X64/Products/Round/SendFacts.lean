module

public import ProverAsm.Bus.X64.Products.Round.SendWalks
import all ProverAsm.Bus.X64.Products.Round.SendWalks
public import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Heavy

/-!
# The round's message: what the walks compute

- `cv`: the value of a term that depends on no ghost, where a carry-less product with zero is zero: the code starts the sum of each coefficient from the combiner times zero.
- `TurnLeaf`, `HalfLeaf`: what the two halves of a turn of the loop leave, with each word checked by its XOR leaves (`foldOk`). `turn_leaf`, `half_leaf`: the walks do.
- `fold_limb`: the value of a checked word.
- `Vec2`: a vector of two words.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.FoldWord (foldOk foldOk_eval lwk_add)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk net_red clmul64 clmulhi64 pl_zero_right ph_zero_right)
open ProverAsm.Field.Lanes (tabV tab0 tab1)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## Closed terms -/

mutual

/-- The value of a term without ghosts, if it is one. -/
def cv : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .bin op w a b => match cv b with
    | none => none
    | some y => if (op = .clmul ∨ op = .clmulhi) ∧ w = .W64 ∧ y = 0#64 then some 0#64 else (cv a).map fun x ↦ op.apply w x y
  | .un op w a => (cv a).map (op.apply w)
  | .ite c a b => match cb c with
    | none => none
    | some t => if t then cv a else cv b
  | _ => none

@[inherit_doc cv] def cb : SBool → Option Bool
  | .lit b => some b
  | .not b => (cb b).map (!·)
  | .and b c => (cb b).bind fun x ↦ (cb c).map (x && ·)
  | .or b c => (cb b).bind fun x ↦ (cb c).map (x || ·)
  | .cmp op w a b => (cv a).bind fun x ↦ (cv b).map fun y ↦ op.apply w x y
  | _ => none

end

/-! ## Vectors of two words -/

/-- The words `a` and `b` are the low lanes of `x`, and the others are zero. -/
structure Vec2 (x : BitVec 512) (a b : BitVec 64) : Prop where
  low : lane64 x 0 = a
  high : lane64 x 1 = b
  rest : ∀ j < 8, 2 ≤ j → lane64 x j = 0

/-! ## The leaves -/

/-- A lane, a register and a word of the frame at a leaf. -/
def laneS (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)

@[inherit_doc laneS] def regS (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

@[inherit_doc laneS] def wordS (S : SState) (o : Nat) : Sym := ((S.mem.find? fun w ↦ w.r == 0 && w.off == o && w.n == 8).map (·.v)).getD (.lit 0)

/-- The combiner's limbs. -/
def combS (k : Nat) : Sym := .var (21 + k)

/-- The factor of the combiner in the first half of a turn: the third tree's coefficient and the zero. -/
def thirdS (k : Nat) : Sym := .bin .xor .W64 (.var (30 + k)) (.var (24 + k))

/-- The factor of the combiner in the second half. -/
def partS (k : Nat) : Sym := .var (30 + k)

/-- What both halves of a turn keep. -/
structure Keeps (S : SState) (rcx : Nat) : Prop where
  rsp : S.reg .rsp = some (.ptr 0 (8 : Nat))
  rbp : S.reg .rbp = some (.var 18)
  r13 : S.reg .r13 = some (.var 19)
  rbx : S.reg .rbx = some (.var 20)
  rax : S.reg .rax = some (.var 26)
  rcx : S.reg .rcx = some (.lit rcx)
  mm3 : S.vreg .mm3 = some [.var 24, .var 25]
  lam : ∀ p ∈ Send.lamV, S.vreg p.1 = some p.2

/-- **The first half of a turn**: the three limbs of the second tree's coefficient plus the combiner times the third's. -/
structure TurnLeaf (S : SState) (j : Nat) : Prop where
  keeps : Keeps S (24 * j)
  mm4 : S.vreg .mm4 = some [laneS S .mm4 0, laneS S .mm4 1]
  rdi : S.reg .rdi = some (regS S .rdi)
  fold : foldOk (laneS S .mm4 0) 33 0 combS thirdS = true ∧ foldOk (laneS S .mm4 1) 34 1 combS thirdS = true ∧ foldOk (regS S .rdi) 35 2 combS thirdS = true
  writes : writesWithin S [] = true

/-- **The second half of a turn**: the three limbs of the first tree's coefficient plus the combiner times the sum so far, at `1472 + 24 * j`. -/
structure HalfLeaf (S : SState) (j : Nat) : Prop where
  keeps : Keeps S (24 * (j + 1))
  word : ∀ l < 3, hasWord (Send.half j) S 0 (1472 + 24 * j + 8 * l + 8) (wordS S (1472 + 24 * j + 8 * l + 8)) = true
  fold : ∀ l < 3, foldOk (wordS S (1472 + 24 * j + 8 * l + 8)) (33 + l) l combS partS = true
  writes : writesWithin S [(0, 1472 + 24 * j + 8, 1472 + 24 * j + 32)] = true

end

public section

theorem turn_leaf : ∀ j < 4, ∃ S, run code Send.jt Send.cuts (Send.turn j).i (Send.turn j).S = some [⟨[], S, .at 5323⟩] ∧ TurnLeaf S j := by
  have key : ∀ (S : SState) (j : Nat), (S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rbp = some (.var 18) ∧ S.reg .r13 = some (.var 19) ∧ S.reg .rbx = some (.var 20) ∧ S.reg .rax = some (.var 26) ∧
      S.reg .rcx = some (.lit (24 * j)) ∧ S.vreg .mm3 = some [.var 24, .var 25] ∧ (∀ p ∈ Send.lamV, S.vreg p.1 = some p.2) ∧ S.vreg .mm4 = some [laneS S .mm4 0, laneS S .mm4 1] ∧ S.reg .rdi = some (regS S .rdi)) →
      (foldOk (laneS S .mm4 0) 33 0 combS thirdS = true ∧ foldOk (laneS S .mm4 1) 34 1 combS thirdS = true ∧ foldOk (regS S .rdi) 35 2 combS thirdS = true) → writesWithin S [] = true → TurnLeaf S j :=
    fun _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ b c ↦ ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9, a10, b, c⟩
  intro j hj
  match j, hj with
  | 0, _ => exact ⟨_, Send.wTurn0, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | 1, _ => exact ⟨_, Send.wTurn1, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | 2, _ => exact ⟨_, Send.wTurn2, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | 3, _ => exact ⟨_, Send.wTurn3, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem half_leaf : ∀ j < 4, ∃ S, run code Send.jt Send.cuts (Send.half j).i (Send.half j).S = some [⟨[], S, .at (if j = 3 then 5370 else 5277)⟩] ∧ HalfLeaf S j := by
  have key : ∀ (S : SState) (j : Nat), (S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rbp = some (.var 18) ∧ S.reg .r13 = some (.var 19) ∧ S.reg .rbx = some (.var 20) ∧ S.reg .rax = some (.var 26) ∧
      S.reg .rcx = some (.lit (24 * (j + 1))) ∧ S.vreg .mm3 = some [.var 24, .var 25] ∧ (∀ p ∈ Send.lamV, S.vreg p.1 = some p.2)) →
      (∀ l < 3, hasWord (Send.half j) S 0 (1472 + 24 * j + 8 * l + 8) (wordS S (1472 + 24 * j + 8 * l + 8)) = true) → (∀ l < 3, foldOk (wordS S (1472 + 24 * j + 8 * l + 8)) (33 + l) l combS partS = true) →
      writesWithin S [(0, 1472 + 24 * j + 8, 1472 + 24 * j + 32)] = true → HalfLeaf S j :=
    fun _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ b c d ↦ ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b, c, d⟩
  intro j hj
  match j, hj with
  | 0, _ => exact ⟨_, Send.wHalf0, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | 1, _ => exact ⟨_, Send.wHalf1, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | 2, _ => exact ⟨_, Send.wHalf2, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | 3, _ => exact ⟨_, Send.wHalf3, key _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **The start**: the combiner's words in the vectors, and zero in XMM3 and RAX. -/
theorem start_leaf : cv (laneS Send.wStart.S0 .mm3 0) = some 0#64 ∧ cv (laneS Send.wStart.S0 .mm3 1) = some 0#64 ∧ cv (regS Send.wStart.S0 .rax) = some 0#64 := by decide +kernel

section
variable [Kraken.Labels] {env : Env}

mutual

theorem cv_eval : ∀ {s : Sym} {v : BitVec 64}, cv s = some v → s.eval env = v
  | .lit n, v, h => by cases h; rfl
  | .bin op w a b, v, h => by
    simp only [cv] at h
    split at h
    · cases h
    · rename_i y hy
      have e2 := cv_eval hy
      split at h
      · rename_i hc
        obtain ⟨ho, rfl, rfl⟩ := hc
        cases h
        simp only [Sym.eval, e2]
        rcases ho with rfl | rfl
        · rw [clmul64, pl_zero_right]
        · rw [clmulhi64, ph_zero_right]
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Sym.eval, e2, cv_eval hx]
  | .un op w a, v, h => by
    simp only [cv] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Sym.eval, cv_eval hx]
  | .ite c a b, v, h => by
    simp only [cv] at h
    split at h
    · cases h
    · rename_i t ht
      have e1 := cb_eval ht
      simp only [Sym.eval, e1]
      cases t with
      | true => exact cv_eval h
      | false => exact cv_eval h
  | .reg _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h | .tern _ _ _ _ _, _, h => by simp [cv] at h

theorem cb_eval : ∀ {s : SBool} {v : Bool}, cb s = some v → s.eval env = v
  | .lit b, v, h => by cases h; rfl
  | .not b, v, h => by
    simp only [cb] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [SBool.eval, cb_eval hx]
  | .and b c, v, h => by
    simp only [cb] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [SBool.eval, cb_eval hx, cb_eval hy]
  | .or b c, v, h => by
    simp only [cb] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [SBool.eval, cb_eval hx, cb_eval hy]
  | .cmp op w a b, v, h => by
    simp only [cb] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [SBool.eval, cv_eval hx, cv_eval hy]
  | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h | .flagCF, _, h | .flagZF, _, h | .flagSF, _, h | .flagOF, _, h => by simp [cb] at h

end

/-- **A checked word** is the limb of `a + y * d`. -/
theorem fold_limb {w : Sym} {lv k : Nat} {Y D : Nat → Sym} (h : foldOk w lv k Y D = true) (hk : k < 3) {a y d : E} (ha : env.vars lv = lwk k a) (hY : ∀ m < 3, (Y m).eval env = lwk m y)
    (hD : ∀ m < 3, (D m).eval env = lwk m d) : w.eval env = lwk k (a + y * d) := by
  rw [foldOk_eval h, ha, net_red hk hY hD, lwk_add hk]

theorem Vec2.of {x : BitVec 512} {s t : Sym} (h : VecOk env [s, t] x) : Vec2 x (s.eval env) (t.eval env) := by
  refine ⟨h 0 (by decide), h 1 (by decide), fun j hj h2 ↦ ?_⟩
  rw [h j (by omega)]
  match j, h2 with
  | j + 2, _ => rfl

theorem Vec2.ok {x : BitVec 512} {a b : BitVec 64} (h : Vec2 x a b) {s t : Sym} (hs : s.eval env = a) (ht : t.eval env = b) : VecOk env [s, t] x := fun j hj ↦ by
  match j with
  | 0 => exact h.low.trans hs.symm
  | 1 => exact h.high.trans ht.symm
  | j + 2 => exact (h.rest (j + 2) (by omega) (by omega)).trans rfl

end

end

end ProverAsm.Bus.X64.Products.Round
