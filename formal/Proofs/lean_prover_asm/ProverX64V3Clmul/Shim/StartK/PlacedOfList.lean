module

public import ProverX64V3Clmul.Shim.StartK.Placed
public import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Heavy

/-!
# The code of `start`'s callees, from the list of the ingested functions

`startPlaced_of_list`: `ListPlaced` gives `StartPlaced`. The second list (`MorePlaced`) is not needed. Each function is
found by its two places in the list, so the kernel compares no names. `ListPlaced` comes with the proofs on `layout_of`,
so this module is not a part of `Shim/StartK/Placed.lean`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlacedBut)

set_option Elab.async false

public section

variable [Host]

/-- The function at place `b` of the directory at place `a`. -/
private theorem placed_at (h : ListPlacedBut) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String}
    {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) (h1 : (a, b) ≠ (8, 10)) (h2 : (a, b) ≠ (9, 1)) : ∃ k, Placed F k :=
  h.at_ ha hb h1 h2

private theorem fieldAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : fieldFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 3 rfl hb (by simp) (by simp)

private theorem isaAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : isaFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 4 rfl hb (by simp) (by simp)

private theorem proveAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : proveFns[b]? = some (l, F)) (hn : b ≠ 1 := by decide) :
    ∃ k, Placed F k := placed_at h 9 rfl hb (by simp) (by simpa using hn)

private theorem runtimeAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : runtimeFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 10 rfl hb (by simp) (by simp)

private theorem verifierAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : verifierFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 13 rfl hb (by simp) (by simp)

/-- **The code of `start`'s callees** from the list. -/
theorem startPlaced_of_list (h : ListPlacedBut) : StartPlaced where
  finishGrow := isaAt h 39 rfl
  finishGrowB7 := isaAt h 37 rfl
  vecOp := proveAt h 3 rfl
  vecRHint := proveAt h 4 rfl
  vecF192 := proveAt h 11 rfl
  vecU32 := proveAt h 12 rfl
  decodeOp := proveAt h 7 rfl
  fromUtf8 := isaAt h 2 rfl
  rehash := isaAt h 17 rfl
  insert := isaAt h 20 rfl
  decodeHint := proveAt h 6 rfl
  stringOf := proveAt h 9 rfl
  extend := proveAt h 2 rfl
  pushRHint := isaAt h 22 rfl
  pushCol := fieldAt h 15 rfl
  pushElem := fieldAt h 16 rfl
  rhintDrop := isaAt h 23 rfl
  optRHintVecDrop := isaAt h 21 rfl
  rhintVecDrop := isaAt h 24 rfl
  f192VecVecDrop := fieldAt h 17 rfl
  witnessVecDrop := fieldAt h 20 rfl
  hintsDrop := isaAt h 19 rfl
  programNew := isaAt h 30 rfl
  gPow := isaAt h 29 rfl
  clmul := verifierAt h 3 rfl
  growOne2 := isaAt h 35 rfl
  finishGrow2 := isaAt h 38 rfl
  driftsort := isaAt h 11 rfl
  median3 := isaAt h 5 rfl
  driftSort := isaAt h 6 rfl
  quicksort := isaAt h 7 rfl
  rustAlloc := isaAt h 42 rfl
  onceShim := isaAt h 4 rfl
  onceClosure := isaAt h 8 rfl
  fromIter := isaAt h 9 rfl
  reserveIsa := runtimeAt h 49 rfl
  finishGrowIsa := runtimeAt h 15 rfl
  compiledDrop := isaAt h 15 rfl
  keccakHash := isaAt h 12 rfl
  keccakF := verifierAt h 16 rfl

end

#guard_axioms startPlaced_of_list

end ProverX64V3Clmul.Shim.StartK
