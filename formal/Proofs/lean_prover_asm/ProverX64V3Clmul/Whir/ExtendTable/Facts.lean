module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverX64V3Clmul.Whir.ExtendTable.Cuts
public import ProverX64V3Clmul.Whir.ExtendTable.Contract
public import ProverAsm.Model.Whir.StackOpen.Table

/-!
# `stack_open::basis::extend_table`: the facts of the cuts

- `HasE`: elements in memory, byte by byte. `up_at`: a cut with more known words and bounds.
- `Cx.C i`: the list with the table of the first `i` factors. `Cx.D i j`: the longer list in the loop of factor `i`, `j` elements done; `D_step`, `D_full`: an element more, and all.
- `Fac`: a factor in the ghosts. Each `F…` is the facts of a cut, and its `good` says that they give the cut's regions.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.ChunkWalk (limb)
open ProverAsm.Model.Whir.StackOpen (Factor fprod fprod_concat)
open ProverAsm.Contract.Whir (FactorAt)
open LeanVM.Parameters

@[expose] public section

/-- **`n` elements `F` in memory** from `p` on. -/
def HasE (n : Nat) (F : Nat → E) (p : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < n, ∀ u < 24, d.get? (p + BitVec.ofNat 64 (24 * i + u)) = some (NativeRustcX64.Sym.byteOf (limb (F i) (u / 8)) (u % 8))

/-- The call: the `Vec`, the factors, the constants' places. -/
structure Cx where
  v : BitVec 64
  f : BitVec 64
  t1 : BitVec 64
  t2 : BitVec 64
  out : List E
  fs : List Factor

def Cx.s (v : Cx) : Nat := v.out.length
def Cx.n (v : Cx) : Nat := v.fs.length
def Cx.fac (v : Cx) (i : Nat) : Factor := v.fs.getD i (.fixed false)

/-- The table of the first `i` factors. -/
def Cx.T (v : Cx) (i y : Nat) : E := fprod (v.fs.take i) y

/-- The list with the table of the first `i` factors. -/
def Cx.C (v : Cx) (i p : Nat) : E := if p < v.s then v.out.getD p 0 else v.T i (p - v.s)

/-- The list of twice the table, `j` elements done. -/
def Cx.D (v : Cx) (i j p : Nat) : E :=
  if p < v.s then v.out.getD p 0
  else if p - v.s < j then v.T i (p - v.s) * (v.fac i).eval false
  else if p - v.s < 2 ^ i then v.T i (p - v.s)
  else if p - v.s < 2 ^ i + j then v.T i (p - v.s - 2 ^ i) * (v.fac i).eval true
  else 0

/-- A factor in the ghosts. -/
def Fac (g : Nat → BitVec 64) : Factor → Prop
  | .fixed b => g 31 = 0 ∧ g 32 = BitVec.ofNat 64 (if b then 1 else 0)
  | .eq p => g 31 = 1 ∧ g 33 = limb p 0 ∧ g 35 = limb p 1 ∧ g 36 = limb p 2

/-- **What the call finds.** -/
structure Ok' [Host] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 128
  rt1 : In x.Rd v.t1 16
  rt2 : In x.Rd v.t2 16
  rv : In x.Wr v.v 24
  rf : 0 < v.n → In x.Rd v.f (32 * v.n)
  facs : ∀ i (h : i < v.fs.length), FactorAt x.m0.dmem (v.f + BitVec.ofNat 64 (32 * i)) v.fs[i]
  n64 : v.n < 64
  few : v.s + 2 ^ v.n ≤ 2 ^ 51
  al : v.t1.toNat % 16 = 0

/-- What holds at every cut: the `Vec`'s buffer `w.1` has room for `w.2` elements. -/
structure Base (v : Cx) (w : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop where
  g5 : g 5 = v.v
  g18 : g 18 = v.t1
  g34 : g 34 = v.t2
  g20 : g 20 = BitVec.ofNat 64 w.2
  g21 : g 21 = w.1
  g22 : g 22 = BitVec.ofNat 64 v.s
  al8 : w.1.toNat % 8 = 0
  room : v.s + 2 ^ v.n ≤ w.2

/-- There is room. -/
structure F287 (v : Cx) (w : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v w g where
  g3 : g 3 = BitVec.ofNat 64 v.n
  g4 : g 4 = v.f
  has : HasE v.s (v.out.getD · 0) w.1 d.dmem

structure F20 (v : Cx) (w : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F287 v w g d where
  g40 : g 40 = w.1 + BitVec.ofNat 64 (24 * v.s)

/-- What the loop over the factors keeps, at factor `i`. -/
structure Lp (v : Cx) (w : BitVec 64 × Nat) (i : Nat) (g : Nat → BitVec 64) : Prop extends Base v w g where
  lt : i < v.n
  g25 : g 25 = BitVec.ofNat 64 (24 * v.s)
  g26 : g 26 = v.f + BitVec.ofNat 64 (32 * v.n)
  g27 : g 27 = BitVec.ofNat 64 (2 ^ 64 - 1 - v.s)
  g28 : g 28 = BitVec.ofNat 64 (2 ^ 64 - 2 - v.s)
  g30 : g 30 = v.f + BitVec.ofNat 64 (32 * i)

/-- **Factor `i`** comes. -/
structure F50 (v : Cx) (w : BitVec 64 × Nat) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lp v w i g where
  g24 : g 24 = BitVec.ofNat 64 (v.s + 2 ^ i)
  has : HasE (v.s + 2 ^ i) (v.C i) w.1 d.dmem

/-- The list grows by zeros: `z` of them are written. -/
structure Zr (v : Cx) (w : BitVec 64 × Nat) (i z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lp v w i g where
  g24 : g 24 = BitVec.ofNat 64 (v.s + 2 ^ i)
  fac : Fac g (v.fac i)
  has : HasE (v.s + 2 ^ i + z) (v.D i 0) w.1 d.dmem

/-- `q` rounds of eight and `c` more come. -/
structure F84 (v : Cx) (w : BitVec 64 × Nat) (i z q c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Zr v w i z g d where
  g44 : g 44 = BitVec.ofNat 64 (2 ^ i)
  g40 : g 40 = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + z))
  g42 : g 42 = BitVec.ofNat 64 (8 * q)
  g43 : g 43 = BitVec.ofNat 64 c
  q0 : 0 < q
  c8 : c < 8
  sum : z + 8 * q + c + 1 = 2 ^ i

structure F107 (v : Cx) (w : BitVec 64 × Nat) (i z c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Zr v w i z g d where
  g44 : g 44 = BitVec.ofNat 64 (2 ^ i)
  g40 : g 40 = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + z))
  g43 : g 43 = BitVec.ofNat 64 c
  c0 : 0 < c
  sum : z + c + 1 = 2 ^ i

structure F116 (v : Cx) (w : BitVec 64 × Nat) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Zr v w i (2 ^ i - 1) g d where
  g40 : g 40 = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + (2 ^ i - 1)))
  g41 : g 41 = BitVec.ofNat 64 (v.s + 2 ^ i + (2 ^ i - 1))

structure F120 (v : Cx) (w : BitVec 64 × Nat) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Zr v w i (2 ^ i) g d where
  g41 : g 41 = BitVec.ofNat 64 (v.s + 2 ^ i + 2 ^ i)

/-- **`j` elements are done.** -/
structure El (v : Cx) (w : BitVec 64 × Nat) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lp v w i g where
  g24 : g 24 = BitVec.ofNat 64 (v.s + 2 ^ i)
  g41 : g 41 = BitVec.ofNat 64 (v.s + 2 ^ i + 2 ^ i)
  g48 : g 48 = BitVec.ofNat 64 (v.s + j)
  g49 : g 49 = BitVec.ofNat 64 (v.s + 2 ^ i + 2 ^ i)
  jlt : j < 2 ^ i
  has : HasE (v.s + 2 ^ i + 2 ^ i) (v.D i j) w.1 d.dmem

/-- The same, with the two elements' places; the loop's pointer is `o` bytes further. -/
structure Ew (v : Cx) (w : BitVec 64 × Nat) (o i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends El v w i j g d where
  g45 : g 45 = w.1 + BitVec.ofNat 64 (o + 24 * j)
  g46 : g 46 = BitVec.ofNat 64 (24 * (v.s + 2 ^ i))
  g47 : g 47 = BitVec.ofNat 64 (v.s + 2 ^ i + j)
  g50 : g 50 = w.1 + BitVec.ofNat 64 (24 * (v.s + j))
  g51 : g 51 = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + j))

structure F143 (v : Cx) (w : BitVec 64 × Nat) (p : E) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Ew v w 16 i j g d where
  fe : v.fac i = .eq p
  gp : ∀ l < 3, (if l = 0 then g 33 else if l = 1 then g 35 else g 36) = limb p l

structure F159 (v : Cx) (w : BitVec 64 × Nat) (p : E) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F143 v w p i j g d where
  gx : ∀ l < 3, g (60 + l) = limb (v.T i j) l
  p2 : ProverAsm.Field.Lanes.red (g 63) (g 64) = limb (v.T i j * p) 2

structure F187 (v : Cx) (w : BitVec 64 × Nat) (p : E) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F143 v w p i j g d where
  gx : ∀ l < 3, g (60 + l) = limb (v.T i j) l
  p01 : ∀ l < 2, ProverAsm.Field.Lanes.red (g (65 + l)) (g (67 + l)) = limb (v.T i j * p) l
  p2 : g 69 = limb (v.T i j * p) 2

structure F220 (v : Cx) (w : BitVec 64 × Nat) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Ew v w 0 i j g d where
  fe : v.fac i = .fixed true

structure F243 (v : Cx) (w : BitVec 64 × Nat) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends El v w i j g d where
  fe : v.fac i = .fixed false

/-- **Factor `i` is done.** -/
structure F46 (v : Cx) (w : BitVec 64 × Nat) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lp v w i g where
  g41 : g 41 = BitVec.ofNat 64 (v.s + 2 ^ (i + 1))
  has : HasE (v.s + 2 ^ (i + 1)) (v.C (i + 1)) w.1 d.dmem

structure F271 (v : Cx) (w : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v w g where
  g41 : g 41 = BitVec.ofNat 64 (v.s + 2 ^ v.n)
  has : HasE (v.s + 2 ^ v.n) (v.C v.n) w.1 d.dmem

/-- The `Vec`'s block. -/
def blk (w : BitVec 64 × Nat) : List (BitVec 64 × Nat) := [(w.1, 24 * w.2)]

end

public section

/-! ## The list -/

section
variable {v : Cx} {i j p : Nat}

theorem take_succ (h : i < v.n) : v.fs.take (i + 1) = v.fs.take i ++ [v.fac i] := by
  rw [List.take_succ_eq_append_getElem h, Cx.fac, List.getD_eq_getElem _ _ h]

theorem T_succ (h : i < v.n) {y : Nat} (hy : y < 2 ^ (i + 1)) :
    v.T (i + 1) y = if y < 2 ^ i then v.T i y * (v.fac i).eval false else v.T i (y - 2 ^ i) * (v.fac i).eval true := by
  have hl : (v.fs.take i).length = i := by rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt h)
  unfold Cx.T
  rw [take_succ h, fprod_concat _ _ _ (by rw [hl]; exact hy), hl]

theorem T_zero (y : Nat) : v.T 0 y = 1 := rfl

theorem D_zero (hp : p < v.s + 2 ^ i) : v.D i 0 p = v.C i p := by
  unfold Cx.D Cx.C
  split
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem D_new (hp : v.s + 2 ^ i ≤ p) : v.D i 0 p = 0 := by
  have := Nat.two_pow_pos i
  unfold Cx.D
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem D_full (h : i < v.n) (hp : p < v.s + 2 ^ (i + 1)) : v.D i (2 ^ i) p = v.C (i + 1) p := by
  have := Nat.pow_succ 2 i
  unfold Cx.D Cx.C
  split
  · rfl
  · rw [T_succ h (by omega)]
    split
    · rfl
    · rw [ite_eq_left (by omega)]

theorem D_off (h1 : p ≠ v.s + j) (h2 : p ≠ v.s + 2 ^ i + j) : v.D i (j + 1) p = v.D i j p := by
  unfold Cx.D
  split
  · rfl
  · by_cases h : p - v.s < j
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
      split
      · rfl
      · by_cases h' : p - v.s < 2 ^ i + j
        · rw [ite_eq_left (by omega), ite_eq_left h']
        · rw [ite_eq_right (by omega), ite_eq_right h']

theorem D_at (hj : j < 2 ^ i) : v.D i j (v.s + j) = v.T i j := by
  unfold Cx.D
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem D_lo : v.D i (j + 1) (v.s + j) = v.T i j * (v.fac i).eval false := by
  unfold Cx.D
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem D_hi (hj : j < 2 ^ i) : v.D i (j + 1) (v.s + 2 ^ i + j) = v.T i j * (v.fac i).eval true := by
  unfold Cx.D
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show v.s + 2 ^ i + j - v.s - 2 ^ i = j by omega]

theorem D_top (hj : j < 2 ^ i) : v.D i j (v.s + 2 ^ i + j) = 0 := by
  unfold Cx.D
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A clear bit changes nothing. -/
theorem D_clear (hf : v.fac i = .fixed false) (hj : j < 2 ^ i) (p : Nat) : v.D i (j + 1) p = v.D i j p := by
  by_cases h1 : p = v.s + j
  · rw [h1, D_lo, D_at hj, hf]; exact mul_one _
  · by_cases h2 : p = v.s + 2 ^ i + j
    · rw [h2, D_hi hj, D_top hj, hf]; exact mul_zero _
    · exact D_off h1 h2

end

/-! ## Elements in memory -/

section
variable {n : Nat} {F F' : Nat → E} {p : BitVec 64} {d d' : DataMem}

theorem HasE.congr (h : HasE n F p d) (he : ∀ i < n, F' i = F i) : HasE n F' p d := fun i hi u hu ↦ by rw [he i hi]; exact h i hi u hu

/-- **Elements that stay, and elements that are written.** -/
theorem HasE.upd {n' : Nat} (h : HasE n F p d) (hs : ∀ i < n', (i < n ∧ F' i = F i ∧ ∀ u < 24, d'.get? (p + BitVec.ofNat 64 (24 * i + u)) = d.get? (p + BitVec.ofNat 64 (24 * i + u))) ∨
    ∀ u < 24, d'.get? (p + BitVec.ofNat 64 (24 * i + u)) = some (NativeRustcX64.Sym.byteOf (limb (F' i) (u / 8)) (u % 8))) : HasE n' F' p d' := fun i hi u hu ↦ by
  rcases hs i hi with ⟨h1, h2, h3⟩ | h1
  · rw [h3 u hu, h2]; exact h i h1 u hu
  · exact h1 u hu

end

section
variable [Kraken.Labels] {x : Fx} {new : List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- A step that writes none of the list. -/
theorem HasE.keep {n : Nat} {F : Nat → E} {d d' : DataMem} {w : BitVec 64 × Nat} {W : BitVec 64 → Prop} (h : HasE n F w.1 d) (hs : Same x (blk w) d d' W) (hn : n ≤ w.2)
    (hW : ∀ q, InRange w.1 (24 * w.2) q → ¬ W q) : HasE n F w.1 d' := h.upd fun i hi ↦ .inl ⟨hi, rfl, fun u hu ↦ by
  have hz : InRange w.1 (24 * w.2) (w.1 + BitVec.ofNat 64 (24 * i + u)) := inRange_lt (by omega)
  exact hs _ (.inr (.inr ⟨_, List.mem_singleton_self _, hz⟩)) (hW _ hz)⟩

end

/-! ## More words and bounds -/

/-- **A cut with more known words and bounds.** -/
theorem up_at [Host] {x : Fx} {k : Nat} {A : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (h : HAt x k A new P g st)
    {ws : List Write} {bs : List (Sym × Nat)}
    (hw : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (w.v.eval (A.envAt k g st.data)) i))
    (hb : ∀ q ∈ bs, (q.1.eval (A.envAt k g st.data)).toNat < q.2) :
    At2 k x.m0 x.F x.Out ProverX64V3Clmul.Whir.Open.HeapWalk.noH { A with words := ws, bounds := bs } (fun _ _ ↦ True) g st (some x.Out) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.at2
  exact ⟨h1, h2, h3, { h4 with known := hw, bounds := fun y n hq ↦ hb (y, n) hq }, h5, h6, h7, h8, h9⟩

end

end ProverX64V3Clmul.Whir.ExtendTable
