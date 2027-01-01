module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Contract
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import ProverAsm.FieldE.X8
public import ProverAsm.Model.Whir.Recursive.Fold
public import ProverAsm.Runtime.LibcWitness.Common
public import Bridge.ProverAsm.Statement.Whir.Layout
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirAdjacentDots
import ProverAsm.Heavy

/-!
# `whir::adjacent_dots`: its contract (x86-64)

`adjacent_dots(f, b)` (`pcs/src/whir.rs`) gives the two sums of a round's message over the pairs of neighbours, `Σ f[2i]·b[2i]` and
`Σ (f[2i] + f[2i + 1])·(b[2i] + b[2i + 1])`, unreduced: two `Acc8`, which are one `F192Unreduced` each on this tier, `96` bytes. An odd last element is not used.

- `dots F G p`: the two sums over the first `p` pairs, to the bit: the sum of unreduced products is an exclusive or, so its order does not matter.
- `DotsPre`, `DotsPost`: what the function finds and leaves. The lengths of `f` and `b` are the same number `n`, as in every call. The code panics nowhere.
- `DotsRun`: **the contract**, under any step relation that takes the steps within the bytes that the function may read (`dotsRd`) and write (`dotsWr`): a
  claim's confined step, or the plain step (`DotsRun.spec`), for a call outside a dispatch.
- `toE_dots`, `dots_model`: reduced, the sums are the model's `adjacentDots`.
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums unredZero sumsByte F192sAt)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)

@[expose] public section

/-- The sum of two pairs of sums. -/
def sxor (s t : Sums) : Sums := (s.1.xor t.1, s.2.xor t.2)

def szero : Sums := (unredZero, unredZero)

/-- One pair of neighbours' products. -/
def pairU (f0 f1 b0 b1 : F192) : Sums := (mulUnreduced f0 b0, mulUnreduced (f0.add f1) (b0.add b1))

/-- **The two sums over the first `p` pairs**, unreduced. -/
def dots (F G : ℕ → F192) : ℕ → Sums
  | 0 => szero
  | p + 1 => sxor (dots F G p) (pairU (F (2 * p)) (F (2 * p + 1)) (G (2 * p)) (G (2 * p + 1)))

/-- The stack that the function uses below its return address: `792` bytes of frame and the `128` bytes below RSP. -/
abbrev dotsStack : Nat := 920

/-- The constant one that the vector code adds to the block's number. -/
def dotsOne : Label := ".LCPI721_0"

/-- The function's arguments: where `f` and `b` are, their length, and where the sums go. -/
structure DotsAt where
  fp : BitVec 64
  bp : BitVec 64
  n : Nat
  out : BitVec 64

/-- The bytes that it only reads. -/
def DotsAt.R [Kraken.Labels] (A : DotsAt) (q : BitVec 64) : Prop :=
  InRange A.fp (24 * A.n) q ∨ InRange A.bp (24 * A.n) q ∨ InRange (addrOf dotsOne) 8 q

def dotsRd [Kraken.Labels] (A : DotsAt) (m : MachineData) (q : BitVec 64) : Prop := A.R q ∨ InRange A.out 96 q ∨ scratchRet m dotsStack q

def dotsWr (A : DotsAt) (m : MachineData) (q : BitVec 64) : Prop := InRange A.out 96 q ∨ scratchRet m dotsStack q

/-- **What the function finds**: its arguments, `f` and `b`, which may overlap, the constant, the place of the sums, apart from what it reads, and the calling rule. -/
structure DotsPre [Kraken.Labels] (A : DotsAt) (F G : ℕ → F192) (m : MachineData) : Prop where
  rdi : reg m .rdi = A.out
  rsi : reg m .rsi = A.fp
  rdx : reg m .rdx = BitVec.ofNat 64 A.n
  rcx : reg m .rcx = A.bp
  r8 : reg m .r8 = BitVec.ofNat 64 A.n
  stack : StackOk m dotsStack
  rule : CallRule m
  f : F192sAt m.dmem A.fp A.n F
  b : F192sAt m.dmem A.bp A.n G
  fEnd : NoWrap A.fp (24 * A.n)
  bEnd : NoWrap A.bp (24 * A.n)
  one : WordAt m.dmem (addrOf dotsOne) 8 1 ∧ NoWrap (addrOf dotsOne) 8
  out : Mapped m.dmem A.out 96 ∧ NoWrap A.out 96
  outApart : ∀ q, InRange A.out 96 q → ¬ A.R q ∧ ¬ scratchRet m dotsStack q
  readApart : ∀ q, A.R q → ¬ scratchRet m dotsStack q

/-- **What it leaves**: the sums at `out`; the rest of memory but its stack, and the callee-saved registers, as they were. -/
structure DotsPost (A : DotsAt) (F G : ℕ → F192) (m m' : MachineData) : Prop where
  sums : ∀ i < 96, m'.dmem.get? (A.out + BitVec.ofNat 64 i) = some (sumsByte (dots F G (A.n / 2)) i)
  same : SameOutside m.dmem m'.dmem fun q ↦ InRange A.out 96 q ∨ scratch m dotsStack q
  saved : Saved m m'
  df : m'.df = false

/-- **The contract of `adjacent_dots`.** -/
def DotsRun [Host] : Prop :=
  ∀ k, Placed WhirAdjacentDots.code k → ∀ (tr : MachineState → (MachineState → Prop) → Prop) (A : DotsAt) (F G : ℕ → F192) (m : MachineData), DotsPre A F G m →
    Lift tr (dotsRd A m) (dotsWr A m) →
      Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotsPost A F G m st.data) ⟨m, Host.addrOf k⟩

end

public section

/-- **Outside a dispatch**: the plain steps. -/
theorem DotsRun.spec [Host] (h : DotsRun) {k : Nat} (hp : Placed WhirAdjacentDots.code k) (A : DotsAt) (F G : ℕ → F192) :
    Spec (Host.addrOf k) (DotsPre A F G) (DotsPost A F G) := fun m hm ↦ h k hp _ A F G m hm Lift.plain

/-! ## The sums -/

theorem xor_assoc (u v w : F192Unreduced) : (u.xor v).xor w = u.xor (v.xor w) := by
  simp only [F192Unreduced.xor, BitVec.xor_assoc]

theorem xor_comm (u v : F192Unreduced) : u.xor v = v.xor u := by
  simp only [F192Unreduced.xor, BitVec.xor_comm]

theorem xor_zero (u : F192Unreduced) : u.xor unredZero = u := by
  obtain ⟨a, b, c⟩ := u
  simp [F192Unreduced.xor, unredZero]

theorem sxor_assoc (s t u : Sums) : sxor (sxor s t) u = sxor s (sxor t u) := by simp only [sxor, xor_assoc]
theorem sxor_comm (s t : Sums) : sxor s t = sxor t s := by simp only [sxor, xor_comm]
theorem sxor_zero (s : Sums) : sxor s szero = s := by simp only [sxor, szero, xor_zero]

/-- The pairs after the first `o`. -/
theorem dots_add (F G : ℕ → F192) (o : ℕ) : ∀ p, sxor (dots F G o) (dots (fun i ↦ F (2 * o + i)) (fun i ↦ G (2 * o + i)) p) = dots F G (o + p)
  | 0 => sxor_zero _
  | p + 1 => by
    show sxor _ (sxor _ _) = sxor (dots F G (o + p)) _
    rw [← sxor_assoc, dots_add F G o p, show 2 * o.add p = 2 * o + 2 * p from Nat.mul_add 2 o p]
    rfl

theorem dots_congr {F G F' G' : ℕ → F192} : ∀ {p : ℕ}, (∀ i < 2 * p, F i = F' i) → (∀ i < 2 * p, G i = G' i) → dots F G p = dots F' G' p
  | 0, _, _ => rfl
  | p + 1, hF, hG => by
    show sxor _ _ = sxor _ _
    rw [dots_congr (fun i hi ↦ hF i (by omega)) fun i hi ↦ hG i (by omega), hF _ (by omega), hF _ (by omega), hG _ (by omega), hG _ (by omega)]

/-- **Reduced, the sums are those of the field.** -/
theorem toE_dots (F G : ℕ → F192) : ∀ p, ((dots F G p).1.reduce.toE, (dots F G p).2.reduce.toE) =
    ∑ i ∈ Finset.range p, ((F (2 * i)).toE * (G (2 * i)).toE, ((F (2 * i)).toE + (F (2 * i + 1)).toE) * ((G (2 * i)).toE + (G (2 * i + 1)).toE))
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty]
    exact Prod.ext toE_reduce_zero toE_reduce_zero
  | p + 1 => by
    rw [Finset.sum_range_succ, ← toE_dots F G p]
    show (((dots F G p).1.xor _).reduce.toE, ((dots F G p).2.xor _).reduce.toE) = _
    rw [toE_reduce_xor, toE_reduce_xor]
    refine Prod.ext ?_ ?_
    · exact congrArg (_ + ·) (toE_mul _ _)
    · refine congrArg (_ + ·) ((toE_mul _ _).trans ?_)
      rw [toE_add, toE_add]

/-- **The model's `adjacentDots`** of the slices of `len` elements from `off`. -/
theorem dots_model (f b : Array E) (off len : ℕ) {F G : ℕ → F192} (hF : ∀ i < len, (F i).toE = f.getD (off + i) 0) (hG : ∀ i < len, (G i).toE = b.getD (off + i) 0) :
    ((dots F G (len / 2)).1.reduce.toE, (dots F G (len / 2)).2.reduce.toE) = ProverAsm.Model.Whir.Recursive.adjacentDots f b off len := by
  rw [toE_dots, ProverAsm.Model.Whir.Recursive.adjacentDots_eq]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.mp hi
  rw [hF _ (by omega), hF _ (by omega), hG _ (by omega), hG _ (by omega)]
  rfl

end

end ProverX64V3Clmul.Whir.AdjacentDots
