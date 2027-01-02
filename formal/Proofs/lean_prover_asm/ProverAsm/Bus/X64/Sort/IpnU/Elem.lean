module

public import ProverAsm.Bus.X64.Sort.IpnU.Cuts
public import ProverAsm.Bus.X64.Sort.IpnKey.Key
public import ProverAsm.Bus.X64.Sort.RevSwap
public import ProverAsm.Contract.Sort.Pcs

/-!
# `ipnsort<usize>`'s compare and the reverse's ghosts

The scan compares the elements themselves, a key word at `0` (`key`); its cuts are `IpnKey`'s in `shape`, the element
`i` at `RDI + 8 RDX` (`elem`, whose scan facts know `RDX`). The reverse's cuts are `rv` and `tl` (`IpnU.Cuts`), its
ghosts, each walk in its own module (`WScan`, `WFin`, `WRv`, `WTl`):
- `σ2`, from `fin` to `rv`: `n / 2`, the blocks' end `8 ⌊n / 16⌋` and its negation, `v + 32`, `v + 8n - 32`;
- `σ3`, a block's step: `8` elements on, `R10` down `8`;
- `σ4`, from `rv` to `tl`: `-(n / 2)`, `v + 64 ⌊n / 16⌋`, `-8 ⌊n / 16⌋`, `v + 8n - 8`;
- `σ5`, a single element's step.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

/-- The elements: `usize`s, each its own key. -/
def key : KeyElem Nat 8 0 where
  dflt := 0
  At := UsizeAt
  key x := x
  moves := usizeAt_moves
  keyAt _ _ _ h := by simp only [off, BitVec.add_zero]; exact h
  mapped := usizeAt_mapped
  hko := by decide

/-- The scan's ghosts at `i`: the keys' (`KeyElem.scan`), and element `i`'s address `RDI + 8 RDX`. -/
def G (g : Nat → BitVec 64) (xs : List Nat) (i : Nat) : Prop :=
  key.scan.G g xs i ∧ g 22 = BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (g 20) (BitVec.ofNat 64 8))

theorem ev_add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_mul64 (a b : BitVec 64) : BinOp.apply .mul .W64 a b = a * b := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **The scan's compare**: `usize`s by value, element `i` at `RDI + 8 RDX`. -/
def elem : ScanElem Nat 8 :=
  { key.scan with
    H := shape
    G := G
    c0_ok := fun E xs hn hr hv => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := key_c0 (K := key) hn hr hv
      refine ⟨h1, ⟨h2, h5.trans ?_⟩, h3, h4, h5⟩
      show _ = BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .mul .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 8))
      rw [ev_add64, ev_mul64]
      rfl
    scan_ok := fun E xs v i hi2 hi hG h22 hr hv => by
      obtain ⟨h1, h2⟩ := key_scan (K := key) hi2 hi hG.1 h22 hr hv
      refine ⟨h1, h2, ?_⟩
      show BinOp.apply .add .W64 (E.base 1) (BitVec.ofInt 64 8) = BinOp.apply .add .W64 (E.vars 5)
        (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8))
      rw [Env.base_eq hr, hG.2]
      simp only [ev_add64, ev_mul64, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]
      rfl
    al_ok := fun E xs i hG hr q hq => by
      simp only [shape, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .mul .W64 (E.vars 20) (BitVec.ofNat 64 8)) = _
      rw [← hG.2, Env.base_eq hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    fin_G := fun _ _ _ h => ⟨h.1.1, h.1.2.1⟩ }

/-! ## The reverse's ghosts -/

/-- `v + 8n`, as the code computes it. -/
def endS : Sym := idx8 5 4

/-- `n / 2`. -/
def halfS : Sym := .bin .shr .W64 (.var 4) (.lit 1)

/-- `n / 16`. -/
def q16 : Sym := .bin .shr .W64 (.var 4) (.lit 4)

/-- From `fin` to the reverse's first block. -/
def σ2 : List (Nat × Sym) :=
  [(25, halfS), (28, .bin .and .W64 (.lit 576460752303423480) halfS),
    (30, .un .neg .W64 (.bin .and .W64 halfS (.lit 18446744073709551608))), (29, .bin .add .W64 (.var 5) (.lit 32)),
    (23, .bin .add .W64 (.lit 18446744073709551584) endS), (24, .lit 0), (26, .var 5),
    (27, .bin .add .W64 (.lit 18446744073709551552) endS)]

/-- The next block. -/
def σ3 : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.lit 18446744073709551608) (.var 24)), (29, .bin .add .W64 (.lit 64) (.var 29)),
    (26, .bin .add .W64 (.lit 64) (.var 26)), (27, .bin .add .W64 (.lit 18446744073709551552) (.var 27))]

/-- `v + 64 ⌊n / 16⌋`. -/
def tl1 : Sym := .bin .add .W64 (.var 5) (.bin .shl .W64 q16 (.lit 6))

/-- `-8 ⌊n / 16⌋`. -/
def tlI : Sym := .un .neg .W64 (.bin .mul .W64 q16 (.lit 8))

/-- `v + 8n - 8`. -/
def tlE : Sym := .bin .add .W64 (.lit 18446744073709551608) endS

/-- From the last block to the single elements. -/
def σ4 : List (Nat × Sym) :=
  [(31, .un .neg .W64 (.var 25)), (29, tl1), (24, tlI), (23, tlE), (26, tl1),
    (27, .bin .add .W64 tlE (.bin .mul .W64 tlI (.lit 8)))]

/-- The next single element. -/
def σ5 : List (Nat × Sym) :=
  [(24, .bin .sub .W64 (.var 24) (.lit 1)), (29, .bin .add .W64 (.lit 8) (.var 29)),
    (26, .bin .add .W64 (.lit 8) (.var 26)), (27, .bin .add .W64 (.lit 18446744073709551608) (.var 27))]

/-- The blocks' end test. -/
def eqB : SBool := .cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 18446744073709551608) (.var 24))

/-- The test that the blocks reversed the whole slice, `n / 2 = 8 ⌊n / 16⌋`. -/
def eqH : SBool := .cmp .eq .W64 (.var 25) (.var 28)

/-- The single elements' end test. -/
def eqT : SBool := .cmp .eq .W64 (.var 31) (.bin .sub .W64 (.var 24) (.lit 1))

end

end ProverAsm.Bus.X64.Sort.IpnU
