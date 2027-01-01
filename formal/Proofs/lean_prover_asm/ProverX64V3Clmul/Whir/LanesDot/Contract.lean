module

public import ProverX64V3Clmul.Whir.AdjacentDots.Contract
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesDot
import ProverAsm.Heavy

/-!
# `whir_lanes::dot`: its contract (x86-64)

`dot(a, p)` (`pcs/src/whir_lanes.rs`) gives `Σ a[t]·p[t]`, unreduced: an `Acc8`, which is one `F192Unreduced` on this tier, `48` bytes. The rounds of level `0` take
their messages from it, on rows of one length.

- `dotU F G n`: the sum over the first `n` elements, to the bit: the sum of unreduced products is an exclusive or, so its order does not matter.
- `DotPre`, `DotPost`: what the function finds and leaves. `a` and `p` have the same length, as in both calls. The code panics nowhere, and reads no constant.
- `DotRun`: **the contract**, under any step relation that takes the steps within the bytes that the function may read (`dotRd`) and write (`dotWr`).
  `DotRun.spec`: with the plain step, as the prover calls it.
- `toE_dotU`: reduced, the sum is the field's. `dotU_message`: it is the sum that the model of a round's message takes.
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.KeccakGkr.RowsSums (unredZero unredByte F192sAt)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)

@[expose] public section

/-- **The sum of the first `n` products**, unreduced. -/
def dotU (F G : ℕ → F192) : ℕ → F192Unreduced
  | 0 => unredZero
  | n + 1 => (dotU F G n).xor (mulUnreduced (F n) (G n))

/-- The stack that the function uses below its return address: two pushes and the `88` bytes below RSP. -/
abbrev dotStack : Nat := 104

/-- The function's arguments: where `a` and `p` are, their length, and where the sum goes. -/
structure DotAt where
  ap : BitVec 64
  pp : BitVec 64
  n : Nat
  out : BitVec 64

/-- The bytes that it only reads. -/
def DotAt.R (A : DotAt) (q : BitVec 64) : Prop := InRange A.ap (24 * A.n) q ∨ InRange A.pp (24 * A.n) q

def dotRd (A : DotAt) (m : MachineData) (q : BitVec 64) : Prop := A.R q ∨ InRange A.out 48 q ∨ scratchRet m dotStack q

def dotWr (A : DotAt) (m : MachineData) (q : BitVec 64) : Prop := InRange A.out 48 q ∨ scratchRet m dotStack q

/-- **What the function finds**: its arguments, `a` and `p`, which may overlap, the place of the sum, apart from what it reads, and the calling rule. -/
structure DotPre (A : DotAt) (F G : ℕ → F192) (m : MachineData) : Prop where
  rdi : reg m .rdi = A.out
  rsi : reg m .rsi = A.ap
  rdx : reg m .rdx = BitVec.ofNat 64 A.n
  rcx : reg m .rcx = A.pp
  r8 : reg m .r8 = BitVec.ofNat 64 A.n
  stack : StackOk m dotStack
  rule : CallRule m
  a : F192sAt m.dmem A.ap A.n F
  p : F192sAt m.dmem A.pp A.n G
  aEnd : NoWrap A.ap (24 * A.n)
  pEnd : NoWrap A.pp (24 * A.n)
  /-- A slice's bytes are less than `2 ^ 63`; the code drops the length's top bits. -/
  size : 24 * A.n < 2 ^ 63
  out : Mapped m.dmem A.out 48 ∧ NoWrap A.out 48
  outApart : ∀ q, InRange A.out 48 q → ¬ A.R q ∧ ¬ scratchRet m dotStack q
  readApart : ∀ q, A.R q → ¬ scratchRet m dotStack q

/-- **What it leaves**: the sum at `out`; the rest of memory but its stack, and the callee-saved registers, as they were. -/
structure DotPost (A : DotAt) (F G : ℕ → F192) (m m' : MachineData) : Prop where
  sum : ∀ i < 48, m'.dmem.get? (A.out + BitVec.ofNat 64 i) = some (unredByte (dotU F G A.n) i)
  same : SameOutside m.dmem m'.dmem fun q ↦ InRange A.out 48 q ∨ scratch m dotStack q
  saved : Saved m m'
  df : m'.df = false

/-- **The contract of `dot`.** -/
def DotRun [Host] : Prop :=
  ∀ k, Placed WhirLanesDot.code k → ∀ (tr : MachineState → (MachineState → Prop) → Prop) (A : DotAt) (F G : ℕ → F192) (m : MachineData), DotPre A F G m →
    Lift tr (dotRd A m) (dotWr A m) →
      Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotPost A F G m st.data) ⟨m, Host.addrOf k⟩

end

public section

/-- **As the prover calls it**: the plain steps. -/
theorem DotRun.spec [Host] (h : DotRun) {k : Nat} (hp : Placed WhirLanesDot.code k) (A : DotAt) (F G : ℕ → F192) :
    Spec (Host.addrOf k) (DotPre A F G) (DotPost A F G) := fun m hm ↦ h k hp _ A F G m hm Lift.plain

/-! ## The sum -/

/-- The elements after the first `o`. -/
theorem dotU_add (F G : ℕ → F192) (o : ℕ) : ∀ n, (dotU F G o).xor (dotU (fun i ↦ F (o + i)) (fun i ↦ G (o + i)) n) = dotU F G (o + n)
  | 0 => AdjacentDots.xor_zero _
  | n + 1 => by
    show F192Unreduced.xor _ (F192Unreduced.xor _ _) = F192Unreduced.xor (dotU F G (o + n)) _
    rw [← AdjacentDots.xor_assoc, dotU_add F G o n]
    rfl

theorem dotU_congr {F G F' G' : ℕ → F192} : ∀ {n : ℕ}, (∀ i < n, F i = F' i) → (∀ i < n, G i = G' i) → dotU F G n = dotU F' G' n
  | 0, _, _ => rfl
  | n + 1, hF, hG => by
    show F192Unreduced.xor _ _ = F192Unreduced.xor _ _
    rw [dotU_congr (fun i hi ↦ hF i (by omega)) fun i hi ↦ hG i (by omega), hF n (by omega), hG n (by omega)]

/-- **Reduced, the sum is the field's.** -/
theorem toE_dotU (F G : ℕ → F192) : ∀ n, (dotU F G n).reduce.toE = ∑ t ∈ Finset.range n, (F t).toE * (G t).toE
  | 0 => toE_reduce_zero
  | n + 1 => by
    rw [Finset.sum_range_succ, ← toE_dotU F G n]
    show ((dotU F G n).xor _).reduce.toE = _
    rw [toE_reduce_xor]
    exact congrArg (_ + ·) (toE_mul _ _)

/-- **The sum that the model of a round's message takes** (`LaneRounds.message`), a running sum from zero. -/
theorem dotU_message (F G : ℕ → F192) (n : ℕ) : (dotU F G n).reduce.toE = (List.range n).foldl (fun s t ↦ s + (F t).toE * (G t).toE) 0 := by
  rw [toE_dotU]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, ih]; rfl

end

end ProverX64V3Clmul.Whir.LanesDot
