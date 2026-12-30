module

public import ProverAsm.Model.Segments.SegRoom
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler: what each part of the step adds to the segment's lists

`Uses k j s t` for each machine at which the handler goes on: after `i` reads (`st_uses`), after the looks at the prior words (`getRun_uses`),
after `j` writes (`wrun_uses`) and between a write's `put` and its `bump` (`wput_uses`). In all: three events (the looks at two or three cells)
and at most 30 counts (17 reads, 13 writes); no link.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Runtime
open ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)

public section

variable (s : SegMem GPow)

/-- **After `i` reads.** -/
theorem st_uses {cells : List Nat} (hc : ∀ c ∈ cells, c < maxCells) : ∀ {i : Nat}, i ≤ cells.length → Uses 0 i s (Reads.st cells s i)
  | 0, _ => .refl s
  | i + 1, hi => by
    have e : cells.getD i 0 = cells[i] := by simp [List.getD_eq_getElem?_getD, show i < cells.length from hi]
    rw [Reads.st_succ]
    exact (st_uses hc (Nat.le_of_succ_le hi)).trans (.read _ (by rw [e]; exact hc _ (List.getElem_mem hi)))

/-- **After the looks at the cells `l`.** -/
theorem getRun_uses : ∀ (l : List Nat) (s : SegMem GPow), Uses l.length 0 s (Placed.getRun l s).2
  | [], s => .refl s
  | a :: l, s => by
    rw [List.length_cons, Nat.add_comm]
    exact (Uses.observe s a).trans (getRun_uses l _)

variable {base : Nat} (v : Nat → E)

/-- **After `j` writes** to the cells from `base`. -/
theorem wrun_uses : ∀ {j : Nat}, base + j ≤ maxCells → Uses 0 j s (Unplaced.wrun base v s j)
  | 0, _ => .refl s
  | _ + 1, h => ((wrun_uses (Nat.le_of_succ_le h)).trans (.put _ h _)).trans (.bump _ h)

/-- **Between a write's `put` and its `bump`.** -/
theorem wput_uses {j : Nat} (h : base + j < maxCells) (x : E) : Uses 0 j s ((Unplaced.wrun base v s j).put (base + j) x) :=
  (wrun_uses s v (Nat.le_of_lt h)).trans (.put _ h x)

/-- **Room after a run of looks** at up to three cells. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Room.looks [Kraken.Labels] {ρ : RunCfg} {s : SegMem GPow} (h : Room ρ s 4 1) {l : List Nat} (hl : l.length ≤ 3) :
    Room ρ (Placed.getRun l s).2 1 1 :=
  h.uses (n := 1) (k := 3) (r := 1) (j := 0) ((getRun_uses l s).mono hl le_rfl)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.st_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.getRun_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.wrun_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.wput_uses
