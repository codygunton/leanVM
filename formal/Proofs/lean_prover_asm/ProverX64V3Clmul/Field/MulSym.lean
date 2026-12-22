module

public import ProverX64V3Clmul.Field.XorCanon

/-!
# `F192`'s inlined kernels as symbolic values (x86-64)

The symbolic values of `F192`'s product as `gf2_64x3.rs`'s x86 kernels compute it, over the limbs
of the operands as symbolic values, in the form `XorCanon.canon` compares (`xor`, `clmul`,
`clmulhi`, shifts by a literal, the `G_SPILL` lookup as the executor writes `vpshufb`):

- `unredS a b op`: `x86_64::mul_unreduced`'s coefficients' qwords (`op = .clmul` the low ones,
  `.clmulhi` the high ones), Karatsuba's six products folded (`FieldE.karatsuba`);
- `redS lo hi`: `x86_64::reduce_lanes128`'s qword on the qwords `lo`, `hi`, its lookup a byte
  shuffle of `G_SPILL_256`'s 16 bytes by `hi >>> 60` (`shufLaneSym`);
- `mulS`, `addS`, `interpS`: the product, the sum, `multilinear::interp`.

A site's symbolic value is checked against these by `XorCanon.xeq`.
-/

namespace ProverX64V3Clmul.MulSym

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- An `F192` as three symbolic limbs. -/
structure F3 where
  s0 : Sym
  s1 : Sym
  s2 : Sym

def xr (a b : Sym) : Sym := .bin .xor .W64 a b
def shlS (a : Sym) (k : Nat) : Sym := .bin .shl .W64 a (.lit k)
def shrS (a : Sym) (k : Nat) : Sym := .bin .shr .W64 a (.lit k)

/-- The sum: the limbs' `xor`. -/
def addS (a b : F3) : F3 := ⟨xr a.s0 b.s0, xr a.s1 b.s1, xr a.s2 b.s2⟩

/-- `mul_unreduced`'s three coefficients' qwords, the low (`op = .clmul`) or the high
(`.clmulhi`) ones. -/
def unredS (op : BinOp) (a b : F3) : F3 :=
  let cl (x y : Sym) : Sym := .bin op .W64 x y
  let p0 := cl a.s0 b.s0
  let p1 := cl a.s1 b.s1
  let p2 := cl a.s2 b.s2
  let p01 := cl (xr a.s0 a.s1) (xr b.s0 b.s1)
  let p02 := cl (xr a.s0 a.s2) (xr b.s0 b.s2)
  let p12 := cl (xr a.s1 a.s2) (xr b.s1 b.s2)
  let q := xr p0 p12
  ⟨xr (xr q p1) p2, xr q p01, xr (xr p0 p1) p02⟩

/-- `G_SPILL_256`'s low 16 bytes, two qwords. -/
def gSpillLo : Nat := 0x6c77415a362d1b00
def gSpillHi : Nat := 0xc3d8eef59982b4af
def tbl : List Sym := [.lit gSpillLo, .lit gSpillHi]

/-- `z = y ^ y << 1`. -/
def zS (y : Sym) : Sym := xr (shlS y 1) y

/-- `reduce_lanes128`'s qword: `lo ^ g(hi) ^ spill`, `g(y) = z ^ z << 3`. -/
def redS (lo hi spill : Sym) : Sym := xr (xr lo (xr (zS hi) (shlS (zS hi) 3))) spill

/-- The lookup of lane `j` of the index lanes `idx`. -/
def spillS (idx : List Sym) (j : Nat) : Sym := shufLaneSym tbl idx j

/-- **The product**: `mul_unreduced`, then `reduce`. -/
def mulS (a b : F3) : F3 :=
  let lo := unredS .clmul a b
  let hi := unredS .clmulhi a b
  let i01 := [shrS hi.s0 60, shrS hi.s1 60]
  let i2 := [shrS hi.s2 60, shrS hi.s2 60]
  ⟨redS lo.s0 hi.s0 (spillS i01 0), redS lo.s1 hi.s1 (spillS i01 1), redS lo.s2 hi.s2 (spillS i2 0)⟩

/-- `multilinear::interp`: `lo + t·(lo + hi)`. -/
def interpS (lo hi t : F3) : F3 := addS lo (mulS t (addS lo hi))

end

end ProverX64V3Clmul.MulSym
