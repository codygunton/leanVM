module

public import ProverAsm.Contract.Sort.Pcs

/-!
# The unstable sorts of `pcs` without a stop: their contracts (x86-64)

`IpnsortUsizeSpec` and `IpnsortUsizeESpec` (`ProverAsm.Contract.Sort.Pcs`) let a run end at any stop entry. The one panic of a sort is that of an order that is no order, and `≤` on
the numbers is one. So no run stops: the same entries and returns, with `Spec`.
-/

namespace ProverX64V3Clmul.Whir.Sorts

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Sort

@[expose] public section

/-- **`ipnsort<usize>`**: `21` or more numbers, sorted. -/
def UsizeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, Spec (Kraken.label! ipnsortUsizeLabel) (SortPre rt S σ UsizeAt 8 21 xs) (SortPost rt S σ UsizeAt 8 (List.Pairwise (· ≤ ·)) xs)

/-- **`ipnsort<(usize, F192)>`**: `21` or more pairs, sorted by the number. -/
def UsizeESpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, Spec (Kraken.label! ipnsortUsizeELabel) (SortPre rt S σ UsizeEAt 32 21 xs) (SortPost rt S σ UsizeEAt 32 (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs)

end

end ProverX64V3Clmul.Whir.Sorts
