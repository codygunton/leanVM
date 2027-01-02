module

public import ProverAsm.Bus.X64.Table.Prove.CutState
public import ProverAsm.Bus.X64.BodyKit.Stage
import ProverAsm.Heavy

/-!
# Vector registers of which a cut says the low two lanes

`Mm` says nothing of the lanes above. `eight`: such a register in a template, with ghosts for these lanes; `vec_two`, `lanes_at`: into a walk, and out of it.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit

@[expose] public section

/-- All lanes of a register that holds two words: their symbols, and the ghosts from `n` for what is above, which the code does not use. -/
abbrev eight (a b : Sym) (n : Nat) : List Sym := [a, b, .var n, .var (n + 1), .var (n + 2), .var (n + 3), .var (n + 4), .var (n + 5)]

/-- The low lanes of a vector register are `x` and `y`. -/
def lanes (S : SState) (q : RegMm) (x y : Sym) : Bool := match vlookup q S.vregs with
  | some (a :: b :: _) => decide (a = x) && decide (b = y)
  | _ => false

/-- The lanes of a vector register above the low two. -/
def uppers (m : MachineData) (q : RegMm) : List (BitVec 64) := (List.range 6).map fun j ↦ Sym.lane64 (m.zmms.get512 q) (j + 2)

end

public section

variable [Kraken.Labels] {m : MachineData}

/-- A register that holds two words, all its lanes. -/
theorem vec_two {env : Env} {a b : Sym} {n : Nat} {q : RegMm} (h : Mm m q (a.eval env) (b.eval env)) (hu : (List.range 6).map (fun j ↦ (Sym.var (n + j)).eval env) = uppers m q) :
    VecOk env (eight a b n) (m.zmms.get512 q) := fun j hj ↦ by
  have hu := fun j (hj : j < 6) ↦ congrArg (fun l : List (BitVec 64) ↦ l.getD j 0) hu
  have hj : j < 8 := by have : 64 * j < 512 := hj; omega
  match j, hj with
  | 0, _ => exact h.1
  | 1, _ => exact h.2
  | 2, _ => exact (hu 0 (by decide)).symm
  | 3, _ => exact (hu 1 (by decide)).symm
  | 4, _ => exact (hu 2 (by decide)).symm
  | 5, _ => exact (hu 3 (by decide)).symm
  | 6, _ => exact (hu 4 (by decide)).symm
  | 7, _ => exact (hu 5 (by decide)).symm

/-- The low lanes at a leaf. -/
theorem lanes_at {env : Env} {S : SState} (hM : Match env S m) {q : RegMm} {a b : Sym} (h : lanes S q a b = true) : Mm m q (a.eval env) (b.eval env) := by
  unfold lanes at h
  split at h
  · rename_i a' b' l e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := hM.vregs q _ e
    exact ⟨this 0 (by decide), this 1 (by decide)⟩
  · cases h

end

end ProverAsm.Bus.X64.Table.Prove.Msg
