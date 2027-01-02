module

public import ProverX64V3Clmul.Whir.Project.Body.Jumps
public import ProverX64V3Clmul.Whir.Project.Body.PjKit
public import ProverAsm.Witness.X64.BitNF
public meta import ProverX64V3Clmul.Whir.Project.Body.Jumps
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of the bit transpose

`one`: a walk with one leaf, as a check that the kernel computes for each turn. `bits3644`: turn `i` of `c3644` transposes the eight words from `8 i` on, and goes to turn `i + 1`, or to the `memset`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0
open ProverAsm.Witness.X64 (bitsOf mk)

set_option Elab.async false

@[expose] public section

/-- A cut's state with the bounds `bs` besides. -/
def withB (c : Cut2) (bs : List (Sym × Nat)) : SState := { c.S with bounds := bs ++ c.S.bounds }

/-- **The walk from `c` has one leaf**, at `n`, and its state passes `P`. -/
def one (c : Cut2) (bs : List (Sym × Nat)) (n : Nat) (P : SState → Bool) : Bool := match run code jl cutsY c.i (withB c bs) with
  | some [⟨[], S, .at m⟩] => Nat.beq m n && P S
  | _ => false

/-- A walk wrote a word at byte `o` of region `r`, and its bit `p` is the bit `f p` of a word. -/
def wbits (S : SState) (r o : Nat) (f : Nat → Sym × Nat) : Bool := wok S r o && bitsOf (wat S r o) == mk fun p ↦ [f p]

/-- A swap of the bits under `m` with those `n` above them, as the code computes it. -/
def dsw (n m : Nat) (a : Sym) : Sym := xo (.bin .or .W64 (.bin .shl .W64 (dm n m a) (.lit n)) (dm n m a)) a
where dm (n m : Nat) (a : Sym) : Sym := .bin .and .W64 (.bin .xor .W64 (.bin .shr .W64 a (.lit n)) a) (.lit m)

/-- **The transpose of `8` by `8` bits.** -/
def tt (a : Sym) : Sym := dsw 28 4042322160 (dsw 14 225176545447116 (dsw 7 47851476196393130 a))

/-- Byte `r` of the words `f 0` to `f 7`, put together, in the two orders of the code. -/
def pk (f : Nat → Sym) (r : Nat) (b : Bool) : Sym := if b then .bin .or .W64 (.bin .or .W64 (two 0) (two 2)) (.bin .or .W64 (two 4) (two 6)) else
  .bin .or .W64 (.bin .or .W64 (two 2) (two 0)) (.bin .or .W64 (two 6) (two 4))
where two (q : Nat) : Sym := .bin .or .W64 (.bin .shl .W64 (.un (.bytes r 1) .W64 (f q)) (.lit (8 * q))) (.bin .shl .W64 (.un (.bytes r 1) .W64 (f (q + 1))) (.lit (8 * (q + 1))))

/-- **What turn `i` writes**: word `r` is the transpose of byte `r` of the eight words from `8 i` on. -/
def turnW (i r : Nat) (S : SState) : Bool := wok S 0 (3744 + 64 * i + 8 * r) &&
  (fun w ↦ w == tt (pk (fun q ↦ .load 33 (64 * i + 8 * q) 8) r true) || w == tt (pk (fun q ↦ .load 33 (64 * i + 8 * q) 8) r false)) (wat S 0 (3744 + 64 * i + 8 * r))
def turn (i : Nat) (S : SState) : Bool := wal S 0 && (List.range 8).all fun r ↦ turnW i r S

end

public section

theorem one_spec {c : Cut2} {bs : List (Sym × Nat)} {n : Nat} {P : SState → Bool} (h : one c bs n P = true) : ∃ S, run code jl cutsY c.i (withB c bs) = some [⟨[], S, .at n⟩] ∧ P S = true := by
  unfold one at h
  split at h
  · rename_i S m he
    rw [Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1]
    exact ⟨S, he, h.2⟩
  · cases h

theorem bits3644 : ∀ i < 127, one (c3644 i) [] 3644 (fun S ↦ edgeC 11984 [] (c3644 i) (c3644 (i + 1)) S && turn i S && writesWithin S [(0, 3744 + 64 * i, 3744 + 64 * i + 64)]) = true := by heavy_decide

/-- The bits of the transpose. -/
theorem tt_bits : (bitsOf (tt (.var 0)) == mk fun p ↦ [(.var 0, 8 * (p % 8) + p / 8)]) = true := by decide +kernel

theorem pk_bits : ∀ r < 8, ∀ b : Bool, (bitsOf (pk .var r b) == mk fun p ↦ [(.var (p / 8), 8 * r + p % 8)]) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
