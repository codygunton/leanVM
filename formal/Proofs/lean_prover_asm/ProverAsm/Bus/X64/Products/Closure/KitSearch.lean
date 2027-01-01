module

public import ProverAsm.Bus.X64.Products.Closure.KitCovered
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Bus.X64.Products.Closure.KitFacts

/-!
# The closures' kit: the binary search's words

The 64-bit words of the inlined `partition_point` (`KitCovered`): indices and sizes as `BitVec.ofNat`
of their values, `16 i` by `shl 4`, the half by `shr 1`, the code's tests (`cmova`'s `above`,
`setbe`'s `below or equal`, `jae`'s `not below`) as the model's comparisons, and the end of the run
before an index (`16 j - 8`, as the code adds it).

The search at a cut, the runs at the buffer ghost `bf`, the run it reads region `r` (`Probe`, `Last`,
`End`; ghosts `38` the start `s`, `39` the middle or the base, `40` the base, `41` the size, `42` the
half, `43` `16` times the run's index, `44` the run's address); `probe_step`, `last_step` and
`end_test`, the edges' new ghosts (`σP1`, `σP2`, `σE`) from the code's tests.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.ProductsInto (badd bsub bshl bshr bult beq64)

public section

theorem toNat_of {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_of ha, toNat_of hb] at this

theorem ofNat_toNat64 (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `shl 4` of a word: `16` times it. -/
theorem shl4v (x : BitVec 64) (h : 16 * x.toNat < 2 ^ 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  rw [bshl _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show x.toNat * 2 ^ 4 = 16 * x.toNat by omega,
    Nat.mod_eq_of_lt h]

theorem shl4n {n : Nat} (h : 16 * n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  rw [shl4v _ (by rw [toNat_of (by omega)]; exact h), toNat_of (by omega)]

/-- `shr 1` of a word: its half. -/
theorem shr1n {n : Nat} (h : n < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n / 2) := by
  rw [bshr _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem addn (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [badd, ← BitVec.ofNat_add]

theorem subn {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  rw [bsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_of ha, toNat_of (by omega)]; exact hb),
    toNat_of ha, toNat_of (by omega), toNat_of (by omega)]

/-- `cmova`'s test, `above`: `st > s`. -/
theorem above_eval {st s : Nat} (hst : st < 2 ^ 64) (hs : s < 2 ^ 64) :
    (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s))) = decide (s < st) := by
  rw [bult, beq64, toNat_of hst, toNat_of hs]
  by_cases h : s < st
  · have hne : (BitVec.ofNat 64 st == BitVec.ofNat 64 s) = false := by
      rw [beq_eq_false_iff_ne]; intro e; have := ofNat_inj hst hs e; omega
    simp [hne, h, show ¬ st < s by omega]
  · by_cases h2 : st < s
    · simp [h, h2]
    · have : st = s := by omega
      subst this; simp

/-- `setbe`'s test, `below or equal`: `st ≤ s`. -/
theorem be_eval {st s : Nat} (hst : st < 2 ^ 64) (hs : s < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s)) = decide (st ≤ s) := by
  have := above_eval hst hs
  revert this
  cases CmpOp.apply .ult .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s) <;>
    cases CmpOp.apply .eq .W64 (BitVec.ofNat 64 st) (BitVec.ofNat 64 s) <;> by_cases h : s < st <;>
    simp [h] <;> omega

theorem merge01 (b : Bool) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if b = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (if b = true then 1 else 0) := by
  cases b <;> decide

/-- `16 j - 8` as the code adds it: the end of run `j - 1`. -/
theorem end_off (a : BitVec 64) {j : Nat} (hj : 0 < j) :
    a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 18446744073709551608 =
      a + BitVec.ofNat 64 (16 * (j - 1) + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * j + 18446744073709551608 = (16 * (j - 1) + 8) + 2 ^ 64 by omega, BitVec.ofNat_add,
    show BitVec.ofNat 64 (2 ^ 64) = 0#64 by decide, BitVec.add_zero]


end

/-! ## The search at a cut -/

@[expose] public section

/-- The probe's new base: `base` if the run at the middle starts after `s`, else the middle. -/
def nbS (r : Nat) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.load r 0 8) (.var 38))) (.not (.cmp .eq .W64 (.load r 0 8) (.var 38))))
    (.var 40) (.var 39)

/-- The new size, its half, the new middle. -/
def szS : Sym := .bin .sub .W64 (.var 41) (.var 42)
def hfS : Sym := .bin .shr .W64 szS (.lit 1)
def mdS (r : Nat) : Sym := .bin .add .W64 hfS (nbS r)

/-- The edge from a probe to itself. -/
def σP1 (r bf : Nat) : List (Nat × Sym) :=
  [(39, mdS r), (40, nbS r), (41, szS), (42, hfS), (43, .bin .shl .W64 (mdS r) (.lit 4)),
    (44, .bin .add .W64 (.var bf) (.bin .shl .W64 (mdS r) (.lit 4)))]

/-- The edge from a probe to the last probe. -/
def σP2 (r bf : Nat) : List (Nat × Sym) :=
  [(39, nbS r), (43, .bin .shl .W64 (nbS r) (.lit 4)),
    (44, .bin .add .W64 (.var bf) (.bin .shl .W64 (nbS r) (.lit 4)))]

/-- The search's index: `base` and whether its run starts at or before `s`. -/
def idxS (r : Nat) : Sym :=
  .bin .add .W64 (.var 39) (.bin .merge .W8 (.lit 0)
    (.ite (.or (.cmp .ult .W64 (.load r 0 8) (.var 38)) (.cmp .eq .W64 (.load r 0 8) (.var 38))) (.lit 1) (.lit 0)))

/-- The edge from the last probe to the run's end. -/
def σE (r bf : Nat) : List (Nat × Sym) :=
  [(38, .bin .add .W64 (.lit 16) (.var 38)), (43, .bin .shl .W64 (idxS r) (.lit 4)),
    (44, .bin .add .W64 (.bin .add .W64 (.var bf) (.bin .shl .W64 (idxS r) (.lit 4))) (.lit 18446744073709551608))]

/-- A search at a probe: the runs' buffer `buf` (ghost `bf`), the start `s`, `base` and `size` (above
1) keeping `BsInv`, the half, the middle, `16 mid` and the run there. -/
structure Probe (bf : Nat) (l : List (Nat × Nat)) (buf : BitVec 64) (s : Nat) (g : Nat → BitVec 64) : Prop where
  pb : g bf = buf
  ps : g 38 = BitVec.ofNat 64 s
  inv : BsInv l s (g 40).toNat (g 41).toNat
  big : 1 < (g 41).toNat
  half : g 42 = BitVec.ofNat 64 ((g 41).toNat / 2)
  mid : g 39 = BitVec.ofNat 64 ((g 40).toNat + (g 41).toNat / 2)
  mid16 : g 43 = BitVec.ofNat 64 (16 * ((g 40).toNat + (g 41).toNat / 2))
  run : g 44 = buf + BitVec.ofNat 64 (16 * ((g 40).toNat + (g 41).toNat / 2))

/-- A search at its last probe: `base` (39) with one run left, `16 base`, the run there. -/
structure Last (bf : Nat) (l : List (Nat × Nat)) (buf : BitVec 64) (s : Nat) (g : Nat → BitVec 64) : Prop where
  pb : g bf = buf
  ps : g 38 = BitVec.ofNat 64 s
  inv : BsInv l s (g 39).toNat 1
  base16 : g 43 = BitVec.ofNat 64 (16 * (g 39).toNat)
  run : g 44 = buf + BitVec.ofNat 64 (16 * (g 39).toNat)

/-- A search at its index `pp l s`, above 0: `s + 16`, `16 pp`, the end of the run before it. -/
structure End (bf : Nat) (l : List (Nat × Nat)) (buf : BitVec 64) (s : Nat) (g : Nat → BitVec 64) : Prop where
  pb : g bf = buf
  ps : g 38 = BitVec.ofNat 64 (s + 16)
  pos : 0 < pp l s
  idx : g 43 = BitVec.ofNat 64 (16 * pp l s)
  run : g 44 = buf + BitVec.ofNat 64 (16 * (pp l s - 1) + 8)

end

public section

section
variable [Host] {A : Cut2} {k r bf : Nat} {g : Nat → BitVec 64} {d : MachineData}
  {l : List (Nat × Nat)} {buf : BitVec 64} {s : Nat}

omit [Host] in
theorem Probe.mid_lt (hP : Probe bf l buf s g) : (g 40).toNat + (g 41).toNat / 2 < l.length := by
  have := hP.inv.2.1; have := hP.big; omega

omit [Host] in
theorem Last.lt (hL : Last bf l buf s g) : (g 39).toNat < l.length := by
  have := hL.inv.2.1; omega

omit [Host] in
theorem End.lt (hE : End bf l buf s g) : pp l s - 1 < l.length := by
  have := pp_le l s; have := hE.pos; omega

/-- **A probe's step** (`bs_step`): the new base and size, to a probe again (`size > 1`) or to the
last probe. -/
theorem probe_step (hbf : bf < 38) (hP : Probe bf l buf s g) (hs : Sorted l) (hlen : 16 * l.length < 2 ^ 64) (hs64 : s < 2 ^ 64)
    (hst64 : (l.getD ((g 40).toNat + (g 41).toNat / 2) (0, 0)).1 < 2 ^ 64)
    (hv : (A.envAt k g d).vars = g)
    (hst : (A.envAt k g d).load r 0 8 =
      BitVec.ofNat 64 (l.getD ((g 40).toNat + (g 41).toNat / 2) (0, 0)).1) :
    ((!(CmpOp.apply .ult .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1)) &&
        !(CmpOp.apply .eq .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1))) = true →
      Probe bf l buf s (gOf (σP1 r bf) (A.envAt k g d))) ∧
    ((!(CmpOp.apply .ult .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1)) &&
        !(CmpOp.apply .eq .W64 (szS.eval (A.envAt k g d)) (BitVec.ofNat 64 1))) = false →
      Last bf l buf s (gOf (σP2 r bf) (A.envAt k g d))) := by
  let env := A.envAt k g d
  have ev : ∀ j, (Sym.var j).eval env = g j := fun j => by show env.vars j = g j; rw [hv]
  have hbs := bs_step hs hP.inv hP.big
  have hsz := hP.inv.2.1
  set base := (g 40).toNat
  set size := (g 41).toNat
  set st0 := (l.getD (base + size / 2) (0, 0)).1
  set base' := if s < st0 then base else base + size / 2
  set size' := size - size / 2
  have hinv' : BsInv l s base' size' := hbs.2
  have hb' : base' + size' ≤ l.length := hinv'.2.1
  have nbE : (nbS r).eval env = BitVec.ofNat 64 base' := by
    show (if (!(CmpOp.apply .ult .W64 (env.load r 0 8) ((Sym.var 38).eval env)) &&
        !(CmpOp.apply .eq .W64 (env.load r 0 8) ((Sym.var 38).eval env))) = true
      then (Sym.var 40).eval env else (Sym.var 39).eval env) = _
    rw [ev, ev, ev, hst, hP.ps, above_eval hst64 hs64]
    by_cases h : s < st0
    · simp only [h, decide_true, ↓reduceIte, base']; exact ofNat_toNat64 _
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, base']; exact hP.mid
  have szE : szS.eval env = BitVec.ofNat 64 size' := by
    show BinOp.apply .sub .W64 ((Sym.var 41).eval env) ((Sym.var 42).eval env) = _
    rw [ev, ev, hP.half, ofNat_toNat64 (g 41), toNat_of (by omega)]
    exact subn (by omega) (by omega)
  have hfE : hfS.eval env = BitVec.ofNat 64 (size' / 2) := by
    show BinOp.apply .shr .W64 (szS.eval env) (BitVec.ofNat 64 1) = _
    rw [szE, shr1n (by omega)]
  have mdE : (mdS r).eval env = BitVec.ofNat 64 (base' + size' / 2) := by
    show BinOp.apply .add .W64 (hfS.eval env) ((nbS r).eval env) = _
    rw [hfE, nbE, addn, Nat.add_comm]
  have e40 : ((nbS r).eval env).toNat = base' := by rw [nbE]; exact toNat_of (by omega)
  have e41 : (szS.eval env).toNat = size' := by rw [szE]; exact toNat_of (by omega)
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [szE, above_eval (by omega) (by decide), decide_eq_true_eq] at c
    have G43 : BinOp.apply .shl .W64 ((mdS r).eval env) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * (base' + size' / 2)) := by
      rw [mdE, shl4n (by omega)]
    refine ⟨(by rw [gOf_none (by simp [σP1]; omega)]; exact (ev bf).trans hP.pb),
      (by rw [gOf_none (by simp [σP1])]; exact (ev 38).trans hP.ps), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show BsInv l s ((nbS r).eval env).toNat (szS.eval env).toNat; rw [e40, e41]; exact hinv'
    · show 1 < (szS.eval env).toNat; rw [e41]; exact c
    · show hfS.eval env = BitVec.ofNat 64 ((szS.eval env).toNat / 2); rw [hfE, e41]
    · show (mdS r).eval env = BitVec.ofNat 64 (((nbS r).eval env).toNat + (szS.eval env).toNat / 2)
      rw [mdE, e40, e41]
    · show BinOp.apply .shl .W64 ((mdS r).eval env) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * (((nbS r).eval env).toNat + (szS.eval env).toNat / 2))
      rw [G43, e40, e41]
    · show BinOp.apply .add .W64 ((Sym.var bf).eval env) (BinOp.apply .shl .W64 ((mdS r).eval env) (BitVec.ofNat 64 4)) =
        buf + BitVec.ofNat 64 (16 * (((nbS r).eval env).toNat + (szS.eval env).toNat / 2))
      rw [badd, G43, ev, hP.pb, e40, e41]
  · rw [szE, above_eval (by omega) (by decide), decide_eq_false_iff_not] at c
    have h1 : size' = 1 := by have := hinv'.1; omega
    have G43 : BinOp.apply .shl .W64 ((nbS r).eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * base') := by
      rw [nbE, shl4n (by omega)]
    refine ⟨(by rw [gOf_none (by simp [σP2]; omega)]; exact (ev bf).trans hP.pb),
      (by rw [gOf_none (by simp [σP2])]; exact (ev 38).trans hP.ps), ?_, ?_, ?_⟩
    · show BsInv l s ((nbS r).eval env).toNat 1; rw [e40, ← h1]; exact hinv'
    · show BinOp.apply .shl .W64 ((nbS r).eval env) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * ((nbS r).eval env).toNat)
      rw [G43, e40]
    · show BinOp.apply .add .W64 ((Sym.var bf).eval env) (BinOp.apply .shl .W64 ((nbS r).eval env) (BitVec.ofNat 64 4)) =
        buf + BitVec.ofNat 64 (16 * ((nbS r).eval env).toNat)
      rw [badd, G43, ev, hP.pb, e40]

/-- **The last probe's test** (`bs_final`): the index `pp l s`, 0 (not covered) or the search's
end. -/
theorem last_step (hbf : bf < 38) (hL : Last bf l buf s g) (hs : Sorted l) (hlen : 16 * l.length < 2 ^ 64) (hs64 : s + 16 < 2 ^ 64)
    (hst64 : (l.getD (g 39).toNat (0, 0)).1 < 2 ^ 64) (hv : (A.envAt k g d).vars = g)
    (hst : (A.envAt k g d).load r 0 8 = BitVec.ofNat 64 (l.getD (g 39).toNat (0, 0)).1) :
    (CmpOp.apply .eq .W64 ((idxS r).eval (A.envAt k g d)) (BitVec.ofNat 64 0) = true →
      Vertical.covered l s (s + 16) = false) ∧
    (CmpOp.apply .eq .W64 ((idxS r).eval (A.envAt k g d)) (BitVec.ofNat 64 0) = false →
      End bf l buf s (gOf (σE r bf) (A.envAt k g d))) := by
  let env := A.envAt k g d
  have ev : ∀ j, (Sym.var j).eval env = g j := fun j => by show env.vars j = g j; rw [hv]
  have hbl := hL.lt
  have hpp : pp l s = (g 39).toNat + if (l.getD (g 39).toNat (0, 0)).1 ≤ s then 1 else 0 := bs_final hs hL.inv
  have hppl : pp l s ≤ l.length := pp_le l s
  have idE : (idxS r).eval env = BitVec.ofNat 64 (pp l s) := by
    show BinOp.apply .add .W64 ((Sym.var 39).eval env) (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if (CmpOp.apply .ult .W64 (env.load r 0 8) ((Sym.var 38).eval env) ||
          CmpOp.apply .eq .W64 (env.load r 0 8) ((Sym.var 38).eval env)) = true
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
    rw [ev, ev, hst, hL.ps, be_eval hst64 (by omega), merge01, ofNat_toNat64 (g 39), addn, hpp,
      toNat_of (g 39).isLt]
    simp only [decide_eq_true_eq]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [idE, beq64, beq_iff_eq] at c
    rw [covered_eq, ofNat_inj (by omega) (by decide) c]
    rfl
  · rw [idE, beq64, beq_eq_false_iff_ne] at c
    have hpos : 0 < pp l s := Nat.pos_of_ne_zero fun e => c (by rw [e])
    have G43 : BinOp.apply .shl .W64 ((idxS r).eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * pp l s) := by
      rw [idE, shl4n (by omega)]
    refine ⟨(by rw [gOf_none (by simp [σE]; omega)]; exact (ev bf).trans hL.pb), ?_, hpos, G43, ?_⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) ((Sym.var 38).eval env) = _
      rw [ev, hL.ps, addn, Nat.add_comm]
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 ((Sym.var bf).eval env) (BinOp.apply .shl .W64 ((idxS r).eval env)
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 18446744073709551608) = _
      rw [badd, badd, G43, ev, hL.pb]
      exact end_off _ hpos

/-- **The search's end**: whether the run before the index ends before `s + 16`. -/
theorem end_test (hE : End bf l buf s g) (hs16 : s + 16 < 2 ^ 64)
    (hen64 : (l.getD (pp l s - 1) (0, 0)).2 < 2 ^ 64)
    (hen : (A.envAt k g d).load r 0 8 = BitVec.ofNat 64 (l.getD (pp l s - 1) (0, 0)).2) :
    CmpOp.apply .ult .W64 ((A.envAt k g d).load r 0 8) (g 38) = !Vertical.covered l s (s + 16) := by
  rw [covered_eq, decide_eq_true hE.pos, Bool.true_and, hen, hE.ps, bult, toNat_of hen64, toNat_of hs16]
  by_cases h : s + 16 ≤ (l.getD (pp l s - 1) (0, 0)).2
  · rw [decide_eq_true h, Bool.not_true]; exact decide_eq_false (by omega)
  · rw [decide_eq_false h, Bool.not_false]; exact decide_eq_true (by omega)

end

end

end ProverAsm.Bus.X64.Products.Closure
