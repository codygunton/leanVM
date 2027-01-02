module

public import ProverAsm.Bus.X64.VFold.Head
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: whether the tree's runs cover the group

`covered(ones, 16 g..16 g + 16)` (`Vertical.covered`), the binary search the code inlines
(`Products.Closure.KitCovered`): from the loop's head `h` to the probe `p1` (`h_step`), the probe's
loop (`p1_step`), the last probe `f1` (`f1_step`) and the run's end `e1` (`e1_step`). A covered
group goes to the next group (`h`) or, the last, to the exit (`x0`); the others to `n9`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wH := run code jumpTargets cuts h.i h.S

/-- The edge from `h` to `f1`, one run. -/
def σH1 : List (Nat × Sym) :=
  [(37, .load 13 8 8), (38, .bin .shl .W64 (.var 31) (.lit 4)), (39, .lit 0), (43, .lit 0),
    (44, .bin .add .W64 (.load 13 8 8) (.lit 0))]

/-- The runs' count halved. -/
def hlfS : Sym := .bin .shr .W64 (.load 13 16 8) (.lit 1)

/-- The edge from `h` to `p1`, more runs. -/
def σH2 : List (Nat × Sym) :=
  [(37, .load 13 8 8), (38, .bin .shl .W64 (.var 31) (.lit 4)), (39, hlfS), (40, .lit 0),
    (41, .load 13 16 8), (42, hlfS), (43, .bin .shl .W64 hlfS (.lit 4)),
    (44, .bin .add .W64 (.load 13 8 8) (.bin .shl .W64 hlfS (.lit 4)))]

sym_walk wP1 := run code jumpTargets cuts p1.i p1.S
sym_walk wF1 := run code jumpTargets cuts f1.i f1.S
sym_walk wE1 := run code jumpTargets cuts e1.i e1.S

/-- The edge to the next group. -/
def σN : List (Nat × Sym) :=
  [(31, .bin .add .W64 (.var 31) (.lit 1)), (34, .bin .add .W64 (.lit 3072) (.var 34)),
    (35, .bin .add .W64 (.lit 3072) (.var 35))]

/-- The probe's new base: `base` if the run at the middle starts after `16 g`, else the middle. -/
def nbS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.load 15 0 8) (.var 38))) (.not (.cmp .eq .W64 (.load 15 0 8) (.var 38))))
    (.var 40) (.var 39)

/-- The new size, its half, the new middle. -/
def szS : Sym := .bin .sub .W64 (.var 41) (.var 42)
def hfS : Sym := .bin .shr .W64 szS (.lit 1)
def mdS : Sym := .bin .add .W64 hfS nbS

/-- The edge from `p1` to itself. -/
def σP1 : List (Nat × Sym) :=
  [(39, mdS), (40, nbS), (41, szS), (42, hfS), (43, .bin .shl .W64 mdS (.lit 4)),
    (44, .bin .add .W64 (.var 37) (.bin .shl .W64 mdS (.lit 4)))]

/-- The edge from `p1` to `f1`. -/
def σP2 : List (Nat × Sym) :=
  [(39, nbS), (43, .bin .shl .W64 nbS (.lit 4)), (44, .bin .add .W64 (.var 37) (.bin .shl .W64 nbS (.lit 4)))]

/-- The search's index: `base` and whether its run starts at or before `16 g`. -/
def idxS : Sym :=
  .bin .add .W64 (.var 39) (.bin .merge .W8 (.lit 0)
    (.ite (.or (.cmp .ult .W64 (.load 15 0 8) (.var 38)) (.cmp .eq .W64 (.load 15 0 8) (.var 38))) (.lit 1) (.lit 0)))

/-- The edge from `f1` to `e1`. -/
def σEof (t38 : Sym) : List (Nat × Sym) :=
  [(38, t38), (43, .bin .shl .W64 idxS (.lit 4)),
    (44, .bin .add .W64 (.bin .add .W64 (.var 37) (.bin .shl .W64 idxS (.lit 4))) (.lit 18446744073709551608))]

/-- The edge from `f1` to `e1`: `16 g + 16` as `16 + s`. -/
def σE : List (Nat × Sym) := σEof (.bin .add .W64 (.lit 16) (.var 38))

/-- At cut `c` with `P`. -/
def AtC [Host] (k S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat)
    (m0 : MachineData) (c : Cut2)
    (P : Nat → (Fin 3 → Vertical.Input) → (Fin 3 → BitVec 64) → Nat → MachineData →
      (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) c (P S inputs dst i m0) g st

/-- `AtCX` with the search's size (ghost 41) below `n`: a probe's step to the probe again. -/
def AtCXlt [Host] (k S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat)
    (m0 : MachineData) (X : (Nat → BitVec 64) → MachineData → Prop) (c : Cut2)
    (P : Nat → (Fin 3 → Vertical.Input) → (Fin 3 → BitVec 64) → Nat → MachineData →
      (Nat → BitVec 64) → MachineData → Prop) (n : Nat) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) c (fun g d => P S inputs dst i m0 g d ∧ X g d) g st ∧
    (g 41).toNat < n

/-- A fact a loop's step keeps: one that reads the group (ghost 31), the message (ghosts 33 and
100 to 159) and memory off the task's stack. -/
def XKeep (S : Nat) (m0 : MachineData) (X : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', X g d → g' 31 = g 31 → g' 33 = g 33 → (∀ j < 60, g' (100 + j) = g (100 + j)) →
    (∀ a, ¬Stk m0 S a → d'.dmem.get? a = d.dmem.get? a) → X g' d'

/-- At cut `c` with `P` and `X`. -/
def AtCX [Host] (k S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat)
    (m0 : MachineData) (X : (Nat → BitVec 64) → MachineData → Prop) (c : Cut2)
    (P : Nat → (Fin 3 → Vertical.Input) → (Fin 3 → BitVec 64) → Nat → MachineData →
      (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) c (fun g d => P S inputs dst i m0 g d ∧ X g d) g st

/-- A carried fact one group on (the loop's step to the next group, the group covered): `X` held
at a group `g0` its tree's runs cover; the group (ghost 31) one more, the message's ghosts and memory
off the task's stack as there. -/
def XAdv (S : Nat) (inputs : Fin 3 → Vertical.Input) (i : Nat) (m0 : MachineData)
    (X : (Nat → BitVec 64) → MachineData → Prop) (G : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ g0 d0, X g0 d0 ∧ (G 31).toNat = (g0 31).toNat + 1 ∧
    Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g0 31).toNat) (16 * (g0 31).toNat + 16) = true ∧
    G 33 = g0 33 ∧ (∀ j < 60, G (100 + j) = g0 (100 + j)) ∧ ∀ a, ¬Stk m0 S a → d.dmem.get? a = d0.dmem.get? a

/-- An edge's `σ` sets none of the message's ghosts 100 to 159. -/
def keepsM (σ : List (Nat × Sym)) : Bool := σ.all fun q => q.1 < 100 || 160 ≤ q.1

/-- An edge's `σ` sets none of a carried fact's ghosts: the group (31), the message's (33, 100 to 159). -/
def keepsX (σ : List (Nat × Sym)) : Bool := keepsM σ && σ.all fun q => q.1 != 31 && q.1 != 33

/-- A search at a probe: the runs' buffer `buf` (ghost 37), the start `s` (38), `base` (40) and
`size` (41, above 1) keeping `BsInv`, the half (42), the middle (39), `16 mid` (43) and the run
there (44). -/
structure Probe (l : List (Nat × Nat)) (buf : BitVec 64) (s : Nat) (g : Nat → BitVec 64) : Prop where
  pb : g 37 = buf
  ps : g 38 = BitVec.ofNat 64 s
  inv : BsInv l s (g 40).toNat (g 41).toNat
  big : 1 < (g 41).toNat
  half : g 42 = BitVec.ofNat 64 ((g 41).toNat / 2)
  mid : g 39 = BitVec.ofNat 64 ((g 40).toNat + (g 41).toNat / 2)
  mid16 : g 43 = BitVec.ofNat 64 (16 * ((g 40).toNat + (g 41).toNat / 2))
  run : g 44 = off buf (16 * ((g 40).toNat + (g 41).toNat / 2))

/-- A search at its last probe: `base` (39) with one run left, `16 base` (43), the run there (44). -/
structure Last (l : List (Nat × Nat)) (buf : BitVec 64) (s : Nat) (g : Nat → BitVec 64) : Prop where
  pb : g 37 = buf
  ps : g 38 = BitVec.ofNat 64 s
  inv : BsInv l s (g 39).toNat 1
  base16 : g 43 = BitVec.ofNat 64 (16 * (g 39).toNat)
  run : g 44 = off buf (16 * (g 39).toNat)

/-- A search at its index `pp l s`, above 0: `s + 16` (38), `16 pp` (43), the end of the run before
it (44). -/
structure End (l : List (Nat × Nat)) (buf : BitVec 64) (s : Nat) (g : Nat → BitVec 64) : Prop where
  pb : g 37 = buf
  ps : g 38 = BitVec.ofNat 64 (s + 16)
  pos : 0 < pp l s
  idx : g 43 = BitVec.ofNat 64 (16 * pp l s)
  run : g 44 = off buf (16 * (pp l s - 1) + 8)

/-- At the probe `p1`: `Ph`, the search for `16 g`. -/
structure Pp1 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d,
      Probe (vRuns inputs (task inputs i).1) (rbuf m0 (task inputs i).1) (16 * (g 31).toNat) g

/-- At the last probe `f1`. -/
structure Pf1 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d,
      Last (vRuns inputs (task inputs i).1) (rbuf m0 (task inputs i).1) (16 * (g 31).toNat) g

/-- At the run's end `e1`. -/
structure Pe1 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d,
      End (vRuns inputs (task inputs i).1) (rbuf m0 (task inputs i).1) (16 * (g 31).toNat) g

/-- At `n9`: `Ph`, the group not covered. -/
structure Pn9 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  nc : Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = false

/-- At the exit `x0`: `Pl`, every group done. -/
structure Px0 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pl S inputs dst i m0 g d where
  done : (g 31).toNat = (g 32).toNat

/-! ## Arithmetic and transport -/

theorem shl4v (x : BitVec 64) (h : 16 * x.toNat < 2 ^ 64) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show x.toNat * 2 ^ 4 = 16 * x.toNat by ring,
    Nat.mod_eq_of_lt h]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem shr1 {n : Nat} (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem toNat_of {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_toNat64 (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The probe's test: the run starts after `s`. -/
theorem gt_eval {st s : Nat} (hst : st < 2 ^ 64) (hs : s < 2 ^ 64) :
    (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s))) = decide (s < st) := by
  rw [ProverAsm.Bus.X64.ProductsInto.bult, ProverAsm.Bus.X64.ProductsInto.beq64, toNat_of hst, toNat_of hs]
  by_cases h : s < st
  · have hne : (BitVec.ofNat 64 st == BitVec.ofNat 64 s) = false := by
      rw [beq_eq_false_iff_ne]; intro e; have := ofNat_inj hst hs e; omega
    simp [hne, h, show ¬ st < s by omega]
  · by_cases h2 : st < s
    · simp [h, h2]
    · have : st = s := by omega
      subst this; simp

/-- The final test: the run starts at or before `s`. -/
theorem le_eval {st s : Nat} (hst : st < 2 ^ 64) (hs : s < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s)) = decide (st ≤ s) := by
  have := gt_eval hst hs
  revert this
  cases CmpOp.apply .ult .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s) <;>
    cases CmpOp.apply .eq .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s) <;> by_cases h : s < st <;>
    simp [h] <;> omega

theorem merge01 (b : Bool) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if b = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (if b = true then 1 else 0) := by
  cases b <;> decide

theorem sub_half {n : Nat} (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 2) = BitVec.ofNat 64 (n - n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_of h, toNat_of (by omega)]; omega),
    toNat_of h, toNat_of (by omega), toNat_of (by omega)]

/-- `16 j - 8` as the code adds it: the end of run `j - 1`. -/
theorem end_off (a : BitVec 64) {j : Nat} (hj : 0 < j) :
    a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 18446744073709551608 = off a (16 * (j - 1) + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * j + 18446744073709551608 = (16 * (j - 1) + 8) + 2 ^ 64 by omega, BitVec.ofNat_add,
    show BitVec.ofNat 64 (2 ^ 64) = 0#64 by decide, BitVec.add_zero]

section
variable [Kraken.Labels] {S : Nat} {inputs : Fin 3 → Vertical.Input} {dst : Fin 3 → BitVec 64} {i : Nat}
  {m0 : MachineData} {g G : Nat → BitVec 64} {d d' : MachineData}

/-- `Pl` at new ghosts and memory that keep its ghosts. -/
theorem Pl.keep (hP : Pl S inputs dst i m0 g d) (hM : Mem S inputs dst i m0 d') (hdf : d'.df = false)
    (hG : ∀ j < 37, j ≠ 31 → j ≠ 34 → j ≠ 35 → G j = g j) (h99 : G 99 = g 99) :
    Pl S inputs dst i m0 G d' :=
  ⟨⟨hM, hdf, by rw [hG 23 (by decide) (by decide) (by decide) (by decide)]; exact hP.loc,
      by rw [hG 23 (by decide) (by decide) (by decide) (by decide),
        hG 24 (by decide) (by decide) (by decide) (by decide)]; exact hP.ret⟩,
    by rw [hG 30 (by decide) (by decide) (by decide) (by decide)]; exact hP.t,
    by rw [hG 32 (by decide) (by decide) (by decide) (by decide)]; exact hP.en,
    by rw [hG 36 (by decide) (by decide) (by decide) (by decide),
      hG 30 (by decide) (by decide) (by decide) (by decide)]; exact hP.t3,
    by rw [h99]; exact hP.one,
    by rw [hG 25 (by decide) (by decide) (by decide) (by decide)]; exact hP.eqh,
    by rw [hG 26 (by decide) (by decide) (by decide) (by decide)]; exact hP.chal,
    by rw [hG 27 (by decide) (by decide) (by decide) (by decide)]; exact hP.outs,
    by rw [hG 28 (by decide) (by decide) (by decide) (by decide),
      hG 30 (by decide) (by decide) (by decide) (by decide)]; exact hP.runs,
    by rw [hG 29 (by decide) (by decide) (by decide) (by decide),
      hG 30 (by decide) (by decide) (by decide) (by decide)]; exact hP.inpt⟩

/-- `Ph` at new ghosts and memory that keep its ghosts. -/
theorem Ph.keep (hP : Ph S inputs dst i m0 g d) (hM : Mem S inputs dst i m0 d') (hdf : d'.df = false)
    (hG : ∀ j < 37, G j = g j) (h99 : G 99 = g 99) : Ph S inputs dst i m0 G d' :=
  ⟨hP.toPl.keep hM hdf (fun j hj _ _ _ => hG j hj) h99,
    by rw [hG 31 (by decide)]; exact hP.first,
    by rw [hG 31 (by decide), hG 32 (by decide)]; exact hP.lt,
    by rw [hG 31 (by decide), hG 34 (by decide)]; exact hP.r34,
    by rw [hG 31 (by decide), hG 35 (by decide)]; exact hP.r35⟩

end

/-! ## The search, whichever cut runs it -/

section
variable [Host] {rt : Runtime} {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
  {l : List (Nat × Nat)} {buf : BitVec 64} {s : Nat}

omit [Host] in
/-- The probe's run is in range. -/
theorem Probe.mid_lt (hP : Probe l buf s g) : (g 40).toNat + (g 41).toNat / 2 < l.length := by
  have := hP.inv.2.1; have := hP.big; omega

omit [Host] in
/-- The last probe's run is in range. -/
theorem Last.lt (hL : Last l buf s g) : (g 39).toNat < l.length := by
  have := hL.inv.2.1; omega

/-- **A probe's step** (`bs_step`): the new base and size, and the search from them, to a probe
again (`size > 1`) or to the last probe. -/
theorem probe_step (hP : Probe l buf s g) (hs : Sorted l) (hlen : 16 * l.length < 2 ^ 64) (hs64 : s < 2 ^ 64)
    (hst64 : (l.getD ((g 40).toNat + (g 41).toNat / 2) (0, 0)).1 < 2 ^ 64)
    (hst : (A.envAt k g d).load 15 0 8 =
      BitVec.ofNat 64 (l.getD ((g 40).toNat + (g 41).toNat / 2) (0, 0)).1) :
    ((!(CmpOp.apply .ult .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1)) &&
        !(CmpOp.apply .eq .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1))) = true →
      Probe l buf s (gOf σP1 (A.envAt k g d))) ∧
    ((!(CmpOp.apply .ult .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1)) &&
        !(CmpOp.apply .eq .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1))) = false →
      Last l buf s (gOf σP2 (A.envAt k g d))) := by
  let env := A.envAt k g d
  have hbs := bs_step hs hP.inv hP.big
  have hsz := hP.inv.2.1
  set base := (g 40).toNat
  set size := (g 41).toNat
  set st0 := (l.getD (base + size / 2) (0, 0)).1
  set base' := if s < st0 then base else base + size / 2
  set size' := size - size / 2
  have hinv' : BsInv l s base' size' := hbs.2
  have hb' : base' + size' ≤ l.length := hinv'.2.1
  have nbE : nbS.eval env = BitVec.ofNat 64 base' := by
    show (if (!(CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38)) && !(CmpOp.apply .eq .W64 (env.load 15 0 8) (g 38))) = true
      then g 40 else g 39) = _
    rw [hst, hP.ps, gt_eval hst64 hs64]
    by_cases h : s < st0
    · simp only [h, decide_true, ↓reduceIte, base']; exact ofNat_toNat64 _
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, base']; exact hP.mid
  have szE : szS.eval env = BitVec.ofNat 64 size' := by
    show BinOp.apply .sub .W64 (g 41) (g 42) = _
    rw [ProverAsm.Bus.X64.ProductsInto.bsub, hP.half, ofNat_toNat64 (g 41), toNat_of (by omega)]
    exact sub_half (by omega)
  have hfE : hfS.eval env = BitVec.ofNat 64 (size' / 2) := by
    show BinOp.apply .shr .W64 (szS.eval env) (BitVec.ofNat 64 1) = _
    rw [ProverAsm.Bus.X64.ProductsInto.bshr _ (by decide), szE, shr1 (by omega)]
  have mdE : mdS.eval env = BitVec.ofNat 64 (base' + size' / 2) := by
    show BinOp.apply .add .W64 (hfS.eval env) (nbS.eval env) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, hfE, nbE, ← BitVec.ofNat_add, Nat.add_comm]
  have e40 : (nbS.eval env).toNat = base' := by rw [nbE]; exact toNat_of (by omega)
  have e41 : (szS.eval env).toNat = size' := by rw [szE]; exact toNat_of (by omega)
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [szE, gt_eval (by omega) (by decide), decide_eq_true_eq] at c
    have G43 : BinOp.apply .shl .W64 (mdS.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (base' + size' / 2)) := by
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), mdE, shl4 (by omega)]
    refine ⟨hP.pb, hP.ps, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show BsInv l s (nbS.eval env).toNat (szS.eval env).toNat; rw [e40, e41]; exact hinv'
    · show 1 < (szS.eval env).toNat; rw [e41]; exact c
    · show hfS.eval env = BitVec.ofNat 64 ((szS.eval env).toNat / 2); rw [hfE, e41]
    · show mdS.eval env = BitVec.ofNat 64 ((nbS.eval env).toNat + (szS.eval env).toNat / 2); rw [mdE, e40, e41]
    · show BinOp.apply .shl .W64 (mdS.eval env) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * ((nbS.eval env).toNat + (szS.eval env).toNat / 2))
      rw [G43, e40, e41]
    · show BinOp.apply .add .W64 (g 37) (BinOp.apply .shl .W64 (mdS.eval env) (BitVec.ofNat 64 4)) =
        off buf (16 * ((nbS.eval env).toNat + (szS.eval env).toNat / 2))
      rw [ProverAsm.Bus.X64.ProductsInto.badd, G43, hP.pb, e40, e41]
  · rw [szE, gt_eval (by omega) (by decide), decide_eq_false_iff_not] at c
    have h1 : size' = 1 := by have := hinv'.1; omega
    have G43 : BinOp.apply .shl .W64 (nbS.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * base') := by
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), nbE, shl4 (by omega)]
    refine ⟨hP.pb, hP.ps, ?_, ?_, ?_⟩
    · show BsInv l s (nbS.eval env).toNat 1; rw [e40, ← h1]; exact hinv'
    · show BinOp.apply .shl .W64 (nbS.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (nbS.eval env).toNat)
      rw [G43, e40]
    · show BinOp.apply .add .W64 (g 37) (BinOp.apply .shl .W64 (nbS.eval env) (BitVec.ofNat 64 4)) =
        off buf (16 * (nbS.eval env).toNat)
      rw [ProverAsm.Bus.X64.ProductsInto.badd, G43, hP.pb, e40]

/-- **The probe's range shrinks**: the new size `size - size / 2` (ghost 41) below `size`. -/
theorem probe_drop (hP : Probe l buf s g) : (gOf σP1 (A.envAt k g d) 41).toNat < (g 41).toNat := by
  have h41 := (g 41).isLt
  have hb := hP.big
  show (BinOp.apply .sub .W64 (g 41) (g 42)).toNat < _
  rw [ProverAsm.Bus.X64.ProductsInto.bsub, hP.half,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_of (by omega)]; omega), toNat_of (by omega)]
  omega

/-- **The last probe's test** (`bs_final`): the index `pp l s`, 0 (not covered) or the search's
end. -/
theorem last_step (hL : Last l buf s g) (hs : Sorted l) (hlen : 16 * l.length < 2 ^ 64) (hs64 : s + 16 < 2 ^ 64)
    (hst64 : (l.getD (g 39).toNat (0, 0)).1 < 2 ^ 64)
    (hst : (A.envAt k g d).load 15 0 8 = BitVec.ofNat 64 (l.getD (g 39).toNat (0, 0)).1) {t38 : Sym}
    (h38 : t38.eval (A.envAt k g d) = BitVec.ofNat 64 (s + 16)) :
    (CmpOp.apply .eq .W64 (idxS.eval (A.envAt k g d)) (BitVec.ofNat 64 0) = true →
      Vertical.covered l s (s + 16) = false) ∧
    (CmpOp.apply .eq .W64 (idxS.eval (A.envAt k g d)) (BitVec.ofNat 64 0) = false →
      End l buf s (gOf (σEof t38) (A.envAt k g d))) := by
  let env := A.envAt k g d
  have hbl := hL.lt
  have hpp : pp l s = (g 39).toNat + if (l.getD (g 39).toNat (0, 0)).1 ≤ s then 1 else 0 := bs_final hs hL.inv
  have hppl : pp l s ≤ l.length := pp_le l s
  have idE : idxS.eval env = BitVec.ofNat 64 (pp l s) := by
    show BinOp.apply .add .W64 (g 39) (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if (CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38) || CmpOp.apply .eq .W64 (env.load 15 0 8) (g 38)) = true
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
    rw [hst, hL.ps, le_eval hst64 (by omega), merge01, ProverAsm.Bus.X64.ProductsInto.badd,
      ofNat_toNat64 (g 39), ← BitVec.ofNat_add, hpp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (g 39).isLt]
    simp only [decide_eq_true_eq]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [idE, ProverAsm.Bus.X64.ProductsInto.beq64, beq_iff_eq] at c
    rw [covered_eq, ofNat_inj (by omega) (by decide) c]
    rfl
  · rw [idE, ProverAsm.Bus.X64.ProductsInto.beq64, beq_eq_false_iff_ne] at c
    have hpos : 0 < pp l s := Nat.pos_of_ne_zero fun e => c (by rw [e])
    have G43 : BinOp.apply .shl .W64 (idxS.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * pp l s) := by
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), idE, shl4 (by omega)]
    refine ⟨hL.pb, h38, hpos, G43, ?_⟩
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 37) (BinOp.apply .shl .W64 (idxS.eval env)
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 18446744073709551608) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, ProverAsm.Bus.X64.ProductsInto.badd, G43, hL.pb]
    exact end_off _ hpos

omit [Host] in
/-- The run before the index is in range. -/
theorem End.lt (hE : End l buf s g) : pp l s - 1 < l.length := by
  have := pp_le l s; have := hE.pos; omega

/-- **The search's end**: whether the run before the index ends at or after `s + 16`. -/
theorem end_test (hE : End l buf s g) (hs16 : s + 16 < 2 ^ 64)
    (hen64 : (l.getD (pp l s - 1) (0, 0)).2 < 2 ^ 64)
    (hen : (A.envAt k g d).load 15 0 8 = BitVec.ofNat 64 (l.getD (pp l s - 1) (0, 0)).2) :
    CmpOp.apply .ult .W64 ((A.envAt k g d).load 15 0 8) (g 38) = !Vertical.covered l s (s + 16) := by
  rw [covered_eq, decide_eq_true hE.pos, Bool.true_and, hen, hE.ps, ProverAsm.Bus.X64.ProductsInto.bult,
    toNat_of hen64, toNat_of hs16]
  by_cases h : s + 16 ≤ (l.getD (pp l s - 1) (0, 0)).2
  · rw [decide_eq_true h, Bool.not_true]; exact decide_eq_false (by omega)
  · rw [decide_eq_false h, Bool.not_false]; exact decide_eq_true (by omega)

end

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- A ghost an edge does not set keeps its value. -/
theorem gOf_keep (c : Cut2) (σ : List (Nat × Sym)) {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    {j : Nat} (h : σ.lookup j = none) : gOf σ (c.envAt k g d) j = g j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

omit [Host] in
theorem keepsM_none {σ : List (Nat × Sym)} (h : keepsM σ = true) (j : Nat) (hj : j < 60) :
    σ.lookup (100 + j) = none := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    simp only [keepsM, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [List.lookup_cons, show (100 + j == a.1) = false from beq_false_of_ne (by omega)]
    exact ih h.2

omit [Host] in
theorem keeps_ne {σ : List (Nat × Sym)} (h : (σ.all fun q => q.1 != 31 && q.1 != 33) = true) {j : Nat}
    (hj : j = 31 ∨ j = 33) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rw [List.lookup_cons, show (j == a.1) = false from beq_false_of_ne (by omega)]
    exact ih h.2

omit [Host] in
theorem keepsX_none {σ : List (Nat × Sym)} (h : keepsX σ = true) :
    σ.lookup 31 = none ∧ σ.lookup 33 = none ∧ ∀ j < 60, σ.lookup (100 + j) = none := by
  simp only [keepsX, Bool.and_eq_true] at h
  exact ⟨keeps_ne h.2 (.inl rfl), keeps_ne h.2 (.inr rfl), fun j hj => keepsM_none h.1 j hj⟩

/-- A cut's facts but the carried one. -/
theorem at2_fst {fsz : Nat} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P X : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 fsz Out' H c (fun g d => P g d ∧ X g d) g st) : At2 k m0 fsz Out' H c P g st :=
  { h with p := h.p.1 }

/-- **A kept fact across an edge** from a cut from `f` on whose `σ` keeps its ghosts (`keepsX`). -/
theorem x_next (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A : Cut2}
    (hAc : A.rs.take 10 = baseRs) {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 Out' H A P g st) (hl : LocOk m0 (g 23)) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy dirtyB = true) {σ : List (Nat × Sym)} (hσ : keepsX σ = true)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data) :
    X (gOf σ (A.envAt k g st.data)) st'.data := by
  obtain ⟨h31, h33, hmsg⟩ := keepsX_none hσ
  exact hX _ _ _ _ hx (gOf_keep A σ h31) (gOf_keep A σ h33) (fun j hj => gOf_keep A σ (hmsg j hj))
    (stk_leaf hpre hS hAc hA hl hm hw)

/-- The task's tree's runs are sorted. -/
theorem sorted_tRuns (hpre : VFoldPre rt S inputs r eq dst i inp m0) : Sorted (vRuns inputs (task inputs i).1) :=
  (runs_facts hpre (task_facts hpre).2.2.2.2.2.2.1).2.2.2.2.1

/-- The group below `2 ^ 58`, at a cut with `Ph`. -/
theorem g31_lt (hpre : VFoldPre rt S inputs r eq dst i inp m0) {g : Nat → BitVec 64} {d : MachineData}
    (hP : Ph S inputs dst i m0 g d) : (g 31).toNat + 1 < 2 ^ 58 := by
  have := vNOut_lt hpre (task inputs i).1
  have := hP.lt
  have := hP.en
  have : (g 32).toNat ≤ vNOut inputs (task inputs i).1 := by rw [hP.en]; exact Nat.min_le_left _ _
  omega

/-- **The loop's head**: the runs' count 0 (to `n9`), 1 (to `f1`) or more (to `p1`). -/
theorem h_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) h
      (fun g d => Ph S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X p1 Pp1 st ∨
      AtCX k S inputs dst i m0 X f1 Pf1 st ∨ AtCX k S inputs dst i m0 X n9 Pn9 st) st := by
  have hB := hA.p.1
  have hx := hA.p.2
  let env := h.envAt k g st.data
  have ht3 : (task inputs i).1 < 3 := (task_facts hpre).2.2.2.2.2.2.1
  have hb13 : env.base 13 = off (envW m0 3) (24 * (task inputs i).1) := by
    rw [Env.base_eq (show env.regions[13]? = some (g 28, 24) from rfl), hB.runs, hB.t]
  obtain ⟨hp8, hl16⟩ := runs_hdr hpre (by omega) hB.mem rfl ht3 hb13
  have hlen := runs_len hpre (inputs := inputs) (by omega) ht3
  have h31 := g31_lt hpre hB
  have h21 := g21_of hA rfl rfl
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h30 : (g 30).toNat < 3 := by rw [hB.t]; exact ht3
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wH ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run: not covered
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 13 16 8) (env.load 13 16 8))
      (BitVec.ofNat 64 0) = true at c
    rw [ProverAsm.Bus.X64.ProductsInto.band, BitVec.and_self, hl16, ProverAsm.Bus.X64.ProductsInto.beq64,
      beq_iff_eq] at c
    have hl0 := ofNat_inj (by omega) (by decide) c
    have hM' := mem_dirty hpre hS rfl hA hB.toBase hm (by decide +kernel)
    refine .done _ (.inr (.inr ⟨_, hA.next (B := n9) (H' := Hv inputs dst i m0) (P' := fun G d => Pn9 S inputs dst i m0 G d ∧ X G d) hm hpc (σ := []) (p := 15) (lim := dirtyB)
      (by decide +kernel) (fresh2_none (by decide)) ?_
      (bounds_loop hpre (c := n9) (k := k) (G := gOf [] env) (d := st'.data) rfl rfl hB.loc h21
        (by rw [Env.base_eq (show (n9.envAt k (gOf [] env) st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hB.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hB.keep hM' ((hm.df).trans hB.df) (fun _ _ => rfl) rfl, ?_⟩, x_next hpre hS rfl hA hB.loc hm (by decide +kernel) (by decide) hX hx⟩⟩))
    · intro q hq
      simp only [n9, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret (k := k) (c := n9) rfl hB.ret st'.data
    · show Vertical.covered (vRuns inputs (task inputs i).1) _ _ = false
      rw [List.eq_nil_of_length_eq_zero hl0]
      rfl
  · -- one run: the last probe
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (env.load 13 16 8) (BitVec.ofNat 64 1) = true at c1
    rw [hl16, ProverAsm.Bus.X64.ProductsInto.beq64, beq_iff_eq] at c1
    have hl1 := ofNat_inj (by omega) (by decide) c1
    have hM' := mem_dirty hpre hS rfl hA hB.toBase hm (by decide +kernel)
    let G := gOf σH1 env
    have G38 : G 38 = BitVec.ofNat 64 (16 * (g 31).toNat) := by
      show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 4) = _
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl4v _ (by omega)]
    have G44 : G 44 = off (rbuf m0 (task inputs i).1) (16 * 0) := by
      show BinOp.apply .add .W64 (env.load 13 8 8) (BitVec.ofNat 64 0) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hp8]
    have hobj := (run_obj hpre ht3 (j := 0) (by omega)).1
    rw [← G44] at hobj
    have hinv := bs_init (l := vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (by omega)
    rw [hl1] at hinv
    refine .done _ (.inr (.inl ⟨_, hA.next (B := f1) (H' := Hv inputs dst i m0) (P' := fun G d => Pf1 S inputs dst i m0 G d ∧ X G d) hm hpc (σ := σH1) (p := 15) (lim := dirtyB)
      (by decide +kernel)
      (fresh_one hpre hS rfl rfl (by decide) rfl (by decide) (by decide) (hk hm) hB.loc hB.ret h17 h5 rfl
        (by decide) hobj)
      (alias_one rfl rfl hB.ret rfl rfl)
      (bounds_loop hpre (c := f1) (k := k) (G := G) (d := st'.data) rfl rfl hB.loc h21
        (by rw [Env.base_eq (show (f1.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hB.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hB.keep hM' ((hm.df).trans hB.df) (fun j hj => gOf_keep h σH1 (by interval_cases j <;> rfl)) rfl, hp8, G38,
        hinv, rfl, G44⟩, x_next hpre hS rfl hA hB.loc hm (by decide +kernel) (by decide) hX hx⟩⟩))
  · -- more runs: the first probe
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (env.load 13 16 8) (BitVec.ofNat 64 1) = false at c1
    have c2 := hc.2.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 13 16 8) (env.load 13 16 8))
      (BitVec.ofNat 64 0) = false at c2
    rw [hl16, ProverAsm.Bus.X64.ProductsInto.beq64, beq_eq_false_iff_ne] at c1
    rw [ProverAsm.Bus.X64.ProductsInto.band, BitVec.and_self, hl16, ProverAsm.Bus.X64.ProductsInto.beq64,
      beq_eq_false_iff_ne] at c2
    have hl2 : 1 < (vRuns inputs (task inputs i).1).length := by
      have a1 : (vRuns inputs (task inputs i).1).length ≠ 1 := fun e => c1 (by rw [e])
      have a0 : (vRuns inputs (task inputs i).1).length ≠ 0 := fun e => c2 (by rw [e])
      omega
    have hM' := mem_dirty hpre hS rfl hA hB.toBase hm (by decide +kernel)
    let G := gOf σH2 env
    have hh : hlfS.eval env = BitVec.ofNat 64 ((vRuns inputs (task inputs i).1).length / 2) := by
      show BinOp.apply .shr .W64 (env.load 13 16 8) (BitVec.ofNat 64 1) = _
      rw [ProverAsm.Bus.X64.ProductsInto.bshr _ (by decide), hl16, shr1 (by omega)]
    have h16 : BinOp.apply .shl .W64 (hlfS.eval env) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * ((vRuns inputs (task inputs i).1).length / 2)) := by
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), hh, shl4 (by omega)]
    have G38 : G 38 = BitVec.ofNat 64 (16 * (g 31).toNat) := by
      show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 4) = _
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl4v _ (by omega)]
    have e40 : (G 40).toNat = 0 := rfl
    have e41 : (G 41).toNat = (vRuns inputs (task inputs i).1).length := by
      show (env.load 13 16 8).toNat = _
      rw [hl16]; exact toNat_of (by omega)
    have G44 : G 44 = off (rbuf m0 (task inputs i).1) (16 * ((vRuns inputs (task inputs i).1).length / 2)) := by
      show BinOp.apply .add .W64 (env.load 13 8 8) (BinOp.apply .shl .W64 (hlfS.eval env) (BitVec.ofNat 64 4)) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hp8, h16]
    have hobj := (run_obj hpre ht3 (j := (vRuns inputs (task inputs i).1).length / 2) (by omega)).1
    rw [← G44] at hobj
    refine .done _ (.inl ⟨_, hA.next (B := p1) (H' := Hv inputs dst i m0) (P' := fun G d => Pp1 S inputs dst i m0 G d ∧ X G d) hm hpc (σ := σH2) (p := 15) (lim := dirtyB)
      (by decide +kernel)
      (fresh_one hpre hS rfl rfl (by decide) rfl (by decide) (by decide) (hk hm) hB.loc hB.ret h17 h5 rfl
        (by decide) hobj)
      (alias_one rfl rfl hB.ret rfl rfl)
      (bounds_loop hpre (c := p1) (k := k) (G := G) (d := st'.data) rfl rfl hB.loc h21
        (by rw [Env.base_eq (show (p1.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hB.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hB.keep hM' ((hm.df).trans hB.df) (fun j hj => gOf_keep h σH2 (by interval_cases j <;> rfl)) rfl, hp8, G38,
        by rw [e40, e41]; exact bs_init _ (by omega), by rw [e41]; exact hl2,
        by rw [e41]; exact hh, by rw [e40, e41, Nat.zero_add]; exact hh,
        by rw [e40, e41, Nat.zero_add]; exact h16, by rw [e40, e41, Nat.zero_add]; exact G44⟩,
        x_next hpre hS rfl hA hB.loc hm (by decide +kernel) (by decide) hX hx⟩⟩)

/-- The facts a walk from a loop's cut shares: the tree below 3, the runs' count, the group, the
label, the frame's and the result's bases. -/
theorem loop_facts (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) c P g st) (hc : c.rs.take 10 = baseRs)
    (hlab : c.S.labels.lookup ".LCPI400_1" = some 6) (hP : Ph S inputs dst i m0 g st.data) :
    (task inputs i).1 < 3 ∧ 16 * (vRuns inputs (task inputs i).1).length < 2 ^ 64 ∧ (g 31).toNat + 1 < 2 ^ 58 ∧
      g 21 = (Kraken.label! ".LCPI400_1").toBitVec ∧ g 17 = rspOf m0 - BitVec.ofNat 64 48 ∧
      g 5 = reg m0 .rdi ∧ (g 30).toNat < 3 := by
  have ht3 : (task inputs i).1 < 3 := (task_facts hpre).2.2.2.2.2.2.1
  exact ⟨ht3, runs_len hpre hS ht3, g31_lt hpre hP, g21_of hA hc hlab, hA.fixed.base_eq, hA.fixed.regs .rdi,
    by rw [hP.t]; exact ht3⟩

/-- **The probe**: the search halves its range, to the probe again or, one run left, to the last
probe. -/
theorem p1_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) p1
      (fun g d => Pp1 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCXlt k S inputs dst i m0 X p1 Pp1 (g 41).toNat st ∨
      AtCX k S inputs dst i m0 X f1 Pf1 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  let env := p1.envAt k g st.data
  obtain ⟨ht3, hlen, h31, h21, h17, h5, h30⟩ := loop_facts hpre (by omega) hA rfl rfl hP.toPh
  have hmid := hP.mid_lt
  have hb15 : env.base 15 = off (rbuf m0 (task inputs i).1) (16 * ((g 40).toNat + (g 41).toNat / 2)) := by
    rw [Env.base_eq (show env.regions[15]? = some (g 44, 16) from rfl), hP.run]
  obtain ⟨hagain, hlast⟩ := probe_step (A := p1) (k := k) (d := st.data) hP.toProbe (sorted_tRuns hpre) hlen
    (by omega) (run_obj hpre ht3 hmid).2.1.1 ((run_load hpre (by omega) hP.mem rfl ht3 hmid).1 hb15)
  have hM' : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → writesWithin Sy dirtyB = true →
      Mem S inputs dst i m0 st'.data := fun hm hw => mem_dirty hpre hS rfl hA hP.toBase hm hw
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wP1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the probe again
    have hQ := hagain hc.1
    let G := gOf σP1 env
    have hobj := (run_obj hpre ht3 hQ.mid_lt).1
    rw [← hQ.run] at hobj
    refine .done _ (.inl ⟨_, hA.next (B := p1) (H' := Hv inputs dst i m0) (P' := fun G d => Pp1 S inputs dst i m0 G d ∧ X G d)
      hm hpc (σ := σP1) (p := 15) (lim := dirtyB) (by decide +kernel)
      (fresh_one hpre hS rfl rfl (by decide) rfl (by decide) (by decide) (hk hm) hP.loc hP.ret h17 h5 rfl
        (by decide) hobj)
      (alias_one rfl rfl hP.ret rfl rfl)
      (bounds_loop hpre (c := p1) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
        (by rw [Env.base_eq (show (p1.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hP.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df) (fun j hj => gOf_keep p1 σP1 (by interval_cases j <;> rfl)) rfl,
        hQ⟩, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hx⟩, probe_drop hP.toProbe⟩)
  · -- one run left: the last probe
    have hQ := hlast hc.1
    let G := gOf σP2 env
    have hobj := (run_obj hpre ht3 hQ.lt).1
    rw [← hQ.run] at hobj
    refine .done _ (.inr ⟨_, hA.next (B := f1) (H' := Hv inputs dst i m0) (P' := fun G d => Pf1 S inputs dst i m0 G d ∧ X G d)
      hm hpc (σ := σP2) (p := 15) (lim := dirtyB) (by decide +kernel)
      (fresh_one hpre hS rfl rfl (by decide) rfl (by decide) (by decide) (hk hm) hP.loc hP.ret h17 h5 rfl
        (by decide) hobj)
      (alias_one rfl rfl hP.ret rfl rfl)
      (bounds_loop hpre (c := f1) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
        (by rw [Env.base_eq (show (f1.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hP.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df) (fun j hj => gOf_keep p1 σP2 (by interval_cases j <;> rfl)) rfl,
        hQ⟩, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hx⟩⟩)

/-- **The last probe**: the index 0 (not covered, to `n9`), else to the run's end. -/
theorem f1_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f1
      (fun g d => Pf1 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X n9 Pn9 st ∨
      AtCX k S inputs dst i m0 X e1 Pe1 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  let env := f1.envAt k g st.data
  obtain ⟨ht3, hlen, h31, h21, h17, h5, h30⟩ := loop_facts hpre (by omega) hA rfl rfl hP.toPh
  have hbl := hP.toLast.lt
  have hb15 : env.base 15 = off (rbuf m0 (task inputs i).1) (16 * (g 39).toNat) := by
    rw [Env.base_eq (show env.regions[15]? = some (g 44, 16) from rfl), hP.run]
  obtain ⟨hnone, hend⟩ := last_step (A := f1) (k := k) (d := st.data) hP.toLast (sorted_tRuns hpre) hlen
    (by omega) (run_obj hpre ht3 hbl).2.1.1 ((run_load hpre (by omega) hP.mem rfl ht3 hbl).1 hb15)
    (t38 := .bin .add .W64 (.lit 16) (.var 38)) (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 38) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hP.ps, ← BitVec.ofNat_add, Nat.add_comm])
  have hM' : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → writesWithin Sy dirtyB = true →
      Mem S inputs dst i m0 st'.data := fun hm hw => mem_dirty hpre hS rfl hA hP.toBase hm hw
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wF1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the index 0: not covered
    refine .done _ (.inl ⟨_, hA.next (B := n9) (H' := Hv inputs dst i m0) (P' := fun G d => Pn9 S inputs dst i m0 G d ∧ X G d)
      hm hpc (σ := []) (p := 15) (lim := dirtyB) (by decide +kernel) (fresh2_none (by decide)) ?_
      (bounds_loop hpre (c := n9) (k := k) (G := gOf [] env) (d := st'.data) rfl rfl hP.loc h21
        (by rw [Env.base_eq (show (n9.envAt k (gOf [] env) st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hP.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df) (fun _ _ => rfl) rfl, hnone hc.1⟩,
        x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hx⟩⟩)
    intro q hq
    simp only [n9, mk, List.mem_singleton] at hq
    subst hq
    exact alias_ret (k := k) (c := n9) rfl hP.ret st'.data
  · -- the index above 0: the run before it
    have hQ := hend hc.1
    let G := gOf σE env
    have hobj := obj_sub (run_obj hpre ht3 hQ.lt).1 (o := 8) (n' := 8) (by omega) (by decide)
    rw [off_off, ← hQ.run] at hobj
    refine .done _ (.inr ⟨_, hA.next (B := e1) (H' := Hv inputs dst i m0) (P' := fun G d => Pe1 S inputs dst i m0 G d ∧ X G d)
      hm hpc (σ := σE) (p := 15) (lim := dirtyB) (by decide +kernel)
      (fresh_one hpre hS rfl rfl (by decide) rfl (by decide) (by decide) (hk hm) hP.loc hP.ret h17 h5 rfl
        (by decide) hobj)
      (alias_one rfl rfl hP.ret rfl rfl)
      (bounds_loop hpre (c := e1) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
        (by rw [Env.base_eq (show (e1.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hP.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df) (fun j hj => gOf_keep f1 σE (by interval_cases j <;> rfl)) rfl,
        hQ⟩, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hx⟩⟩)

/-- **The run's end**: the group covered goes to the next group (`h`) or, the task's last, to the
exit (`x0`); not covered, to `n9`. -/
theorem e1_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) e1
      (fun g d => Pe1 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 (XAdv S inputs i m0 X) x0 Px0 st ∨
      AtCX k S inputs dst i m0 (XAdv S inputs i m0 X) h Ph st ∨ AtCX k S inputs dst i m0 X n9 Pn9 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  let env := e1.envAt k g st.data
  obtain ⟨ht3, hlen, h31, h21, h17, h5, h30⟩ := loop_facts hpre (by omega) hA rfl rfl hP.toPh
  have hj := hP.toEnd.lt
  have hb15 : env.base 15 = off (rbuf m0 (task inputs i).1)
      (16 * (pp (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) - 1) + 8) := by
    rw [Env.base_eq (show env.regions[15]? = some (g 44, 8) from rfl), hP.run]
  have hcov := end_test (A := e1) (k := k) (d := st.data) hP.toEnd (by omega) (run_obj hpre ht3 hj).2.2.1
    ((run_load hpre (by omega) hP.mem rfl ht3 hj).2 hb15)
  have hM' : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → writesWithin Sy dirtyB = true →
      Mem S inputs dst i m0 st'.data := fun hm hw => mem_dirty hpre hS rfl hA hP.toBase hm hw
  have G31 : (gOf σN env 31) = BitVec.ofNat 64 ((g 31).toNat + 1) := by
    show BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 1) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, ofNat_toNat64 (g 31), toNat_of (by omega), ← BitVec.ofNat_add]
  have e31 : (gOf σN env 31).toNat = (g 31).toNat + 1 := by rw [G31]; exact toNat_of (by omega)
  have hlt := hP.toPh.lt
  have hstep : (gOf σN env 31 == g 32) = decide ((g 31).toNat + 1 = (g 32).toNat) := by
    rw [G31, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro e; rw [← e, toNat_of (by omega)]
    · intro e; rw [e]; exact (ofNat_toNat64 _).symm
  have keepPl : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → writesWithin Sy dirtyB = true →
      Pl S inputs dst i m0 (gOf σN env) st'.data := fun hm hw =>
    hP.toPl.keep (hM' hm hw) ((hm.df).trans hP.df)
      (fun j hj h1 h2 h3 => by interval_cases j <;> first | rfl | contradiction) rfl
  have hadv : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data → writesWithin Sy dirtyB = true →
      Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = true →
      XAdv S inputs i m0 X (gOf σN env) st'.data := fun hm hw hc =>
    ⟨g, st.data, hx, e31, hc, gOf_keep e1 σN rfl, fun j hj => gOf_keep e1 σN (keepsM_none (by decide) j hj),
      stk_leaf hpre hS rfl hA hP.loc hm hw⟩
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wE1 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- covered, the task's last group: the exit
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (gOf σN env 31) (g 32) = true at c1
    rw [ProverAsm.Bus.X64.ProductsInto.beq64, hstep, decide_eq_true_eq] at c1
    have c2 := hc.2.1
    change (!(CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38))) = true at c2
    rw [hcov, Bool.not_not] at c2
    refine .done _ (.inl ⟨_, hA.next (B := x0) (H' := Hv inputs dst i m0) (P' := fun G d => Px0 S inputs dst i m0 G d ∧ XAdv S inputs i m0 X G d)
      hm hpc (σ := σN) (p := 11) (lim := dirtyB) (by decide +kernel) (fresh2_none (by decide)) ?_
      (alignB_ok hpre (c := x0) (k := k) rfl (keepPl hm (by decide +kernel)).loc h21 st'.data)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨keepPl hm (by decide +kernel), by rw [e31]; exact c1⟩, hadv hm (by decide +kernel) c2⟩⟩)
    intro q hq
    simp only [x0, mkX, List.mem_singleton] at hq
    subst hq
    exact alias_ret (k := k) (c := x0) rfl (keepPl hm (by decide +kernel)).ret st'.data
  · -- covered: the next group
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (gOf σN env 31) (g 32) = false at c1
    rw [ProverAsm.Bus.X64.ProductsInto.beq64, hstep, decide_eq_false_iff_not] at c1
    have c2 := hc.2.1
    change (!(CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38))) = true at c2
    rw [hcov, Bool.not_not] at c2
    have hPl := keepPl hm (by decide +kernel)
    refine .done _ (.inr (.inl ⟨_, hA.next (B := h) (H' := Hv inputs dst i m0) (P' := fun G d => Ph S inputs dst i m0 G d ∧ XAdv S inputs i m0 X G d)
      hm hpc (σ := σN) (p := 15) (lim := dirtyB) (by decide +kernel) (fresh2_none (by decide)) ?_
      (bounds_loop hpre (c := h) (k := k) (G := gOf σN env) (d := st'.data) rfl rfl hPl.loc h21
        (by rw [Env.base_eq (show (h.envAt k (gOf σN env) st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hP.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hPl, by rw [e31]; have := hP.first; omega, by rw [e31]; exact Nat.lt_of_le_of_ne hlt c1, ?_, ?_⟩,
        hadv hm (by decide +kernel) c2⟩⟩))
    · intro q hq
      simp only [h, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret (k := k) (c := h) rfl hPl.ret st'.data
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 3072) (g 34) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hP.r34, e31, ← BitVec.ofNat_add,
        show 3072 + (3072 * (g 31).toNat + 1360) = 3072 * ((g 31).toNat + 1) + 1360 by ring]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 3072) (g 35) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hP.r35, e31, ← BitVec.ofNat_add,
        show 3072 + (3072 * (g 31).toNat + 2896) = 3072 * ((g 31).toNat + 1) + 2896 by ring]
  · -- not covered
    have c := hc.1
    change (!(CmpOp.apply .ult .W64 (env.load 15 0 8) (g 38))) = false at c
    rw [hcov, Bool.not_not] at c
    refine .done _ (.inr (.inr ⟨_, hA.next (B := n9) (H' := Hv inputs dst i m0) (P' := fun G d => Pn9 S inputs dst i m0 G d ∧ X G d)
      hm hpc (σ := []) (p := 15) (lim := dirtyB) (by decide +kernel) (fresh2_none (by decide)) ?_
      (bounds_loop hpre (c := n9) (k := k) (G := gOf [] env) (d := st'.data) rfl rfl hP.loc h21
        (by rw [Env.base_eq (show (n9.envAt k (gOf [] env) st'.data).regions[11]? = some (g 26, 192) from rfl)];
            exact hP.chal) h30)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df) (fun _ _ => rfl) rfl, ?_⟩,
        x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hx⟩⟩))
    · intro q hq
      simp only [n9, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret (k := k) (c := n9) rfl hP.ret st'.data
    · exact c

end

end

end ProverAsm.Bus.X64.VFold
